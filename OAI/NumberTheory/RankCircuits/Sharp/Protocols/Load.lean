-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Cut
public import OAI.NumberTheory.RankCircuits.Sharp.Target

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

/-- Height per unit tagged mass. -/
def load (K : Type) [Field K] [NumberField K] (D ℓ : ℝ) (m : ℕ) (w g : ℝ) :=
  w + m * (discFactor m * (rdLog K / 2) + D * log (2 / ℓ)) + D * g^6 / ℓ

set_option maxHeartbeats 4000000 in
theorem load_slack {D C ℓ w g : ℝ} {m : ℕ} (c : D ≤ C) (l : 0 < ℓ) (r : ℓ ≤ 1) (h : 1 ≤ g) :
    load K D ℓ m w g + (C-D) ≤ load K C ℓ m w g := by
  let z := m * log (2 / ℓ) + g^6 / ℓ
  have i : 1 ≤ z := by
    have a : 0 ≤ log (2/ℓ) := by (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                  let q4 := Cash.Proof.pre (log ℓ) 1 Cash.Proof.eps
                                  have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                                  have q8 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q3 ℓ) (@Cash.Proof.normAtom ℝ q3 (log ℓ))
                                  have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  let q10 := Cash.Proof.pre ℓ 1 Cash.Proof.eps
                                  have q11 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
                                  have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                  have q13 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
                                  have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ℓ) q12 q13
                                  have q15 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 l
                                  have q16 := @Cash.L.topD ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                  have q17 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q18 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q19 := Cash.Proof.both _ _ _ _ _ _ _ q17 q18 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                  have q20 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 ℓ) q20
                                  have q22 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
                                  have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q21 q22
                                  have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 r
                                  have q26 := fun (q6 : Cash.L.D q7 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q8 (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q9 q11) (@Cash.Proof.azr ℝ q3 q7) 1 _ 6 _
                                    (Cash.L.packD _ _ q15) q16 (Cash.L.negD _ _ 5 q19 (Cash.L.packD _ _ q24)) q6 rfl
                                  have q27 := @Cash.L.unpackD ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q5 (Cash.L.refute _ _ q26))
                                  have q28 := @Cash.Proof.hpos ℝ q3 (⟨100000000, 0, 69314718⟩) rfl
                                  have q29 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                  have q30 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q31 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                  have q32 := Cash.L.log2Upper _ _ q29 (Cash.Proof.left1 _ _ _ _ _ q30 q31)
                                  have q33 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                  have q34 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                  have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q34 rfl
                                  have q36 := Cash.Proof.mulL _ _ _ _ _ _ q33 q35 (@Cash.Proof.aj ℝ _ _ _)
                                  have q37 := Cash.L.posScaleD _ _ _ 1 q28 q36 (Cash.L.packD _ _ q32)
                                  have q38 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                    ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q37
                                  have q39 := @Cash.Proof.hpos ℝ q3 (⟨2402265100367121, 0, 49999999⟩) rfl
                                  have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨2402265100367121, 0, 49999999⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                  have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨0, 69314718, 0⟩) q34 rfl
                                  have q42 := Cash.Proof.mulL _ _ _ _ _ _ q40 q41 (@Cash.Proof.aj ℝ _ _ _)
                                  have q43 := @Cash.Proof.hpos ℝ q3 (⟨50000000, 0, 34657358⟩) rfl
                                  have q44 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                  have q45 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                  have q46 := Cash.L.log2Lower _ _ q29 (Cash.Proof.left0 _ _ _ _ _ q44 q45)
                                  have q47 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q48 := Cash.Proof.both _ _ _ _ _ _ _ q44 q47 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                  have q49 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                  have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q34 rfl
                                  have q51 := Cash.Proof.mulL _ _ _ _ _ _ q49 q50 (@Cash.Proof.aj ℝ _ _ _)
                                  have q52 := Cash.L.posScaleD _ _ _ 2 q43 q51 (Cash.L.negD _ _ 1 q48 (Cash.L.packD _ _ q46))
                                  have q53 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                  have q54 := Cash.Proof.both _ _ _ _ _ _ _ q17 q53 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                  have q55 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                    ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q54 q52)
                                  have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨0, 2402265100367121, 49999999⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                  have q57 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨69314719, 0, 0⟩) q34 rfl
                                  have q58 := Cash.Proof.mulL _ _ _ _ _ _ q56 q57 (@Cash.Proof.aj ℝ _ _ _)
                                  have q59 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q38 q39 q42) (Cash.Proof.hmul _ _ _ _ _ q55 q39 q58) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                    (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl) q45)
                                  let q60 := Cash.Proof.pre (log (2 / ℓ)) 1 Cash.Proof.eps
                                  have q61 := @Cash.Proof.cLeaf ℝ q3 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q62 := @Cash.Proof.cLeaf ℝ q3 q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  let q65 := Cash.Proof.leaf ⟨0, 1, 0⟩ q60
                                  let q67 := Cash.Proof.pre (log ℓ⁻¹) 1 Cash.Proof.eps
                                  let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q67
                                  let q69 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q65 q68)
                                  have q70 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ℓ) (@Cash.Proof.normAtom ℝ q3 ℓ) (@Cash.Proof.normAtom ℝ q3 (ℓ⁻¹))
                                  have q71 := Cash.L.linkGiven _ _ _ q70 (@Cash.Proof.normAtom ℝ q3 (log ℓ⁻¹))
                                  have q72 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre ℓ⁻¹ 1 Cash.Proof.eps)
                                  have q73 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q72 rfl
                                  have q74 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 (ℓ⁻¹)) q73
                                  have q75 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 2 ℓ) q74) (@Cash.Proof.normAtom ℝ q3 (log (2 / ℓ)))
                                  have q76 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q68
                                  have q77 := @Cash.Proof.cLeaf ℝ q3 q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  let q78 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
                                  have q79 := Cash.Proof.left1 _ _ _ _ _ q77 (@Cash.Proof.azr ℝ q3 q78)
                                  have q80 := Cash.Proof.both _ _ _ _ _ _ _ q30 q79 (@Cash.Proof.azl ℝ q3 q78)
                                  have q81 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q29 q71 q75 q73 q76 q80
                                  have q82 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre ℓ⁻¹ 1 Cash.Proof.eps)
                                  have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q82 rfl
                                  let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ℓ⁻¹ 1 Cash.Proof.eps)
                                  have q86 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 ℓ))
                                  have q88 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                  have q89 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (ℓ⁻¹)) q88 (@Cash.Proof.azr ℝ q3 q85)
                                  have q94 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
                                  have q95 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q21 q94
                                  have q98 := fun (q93 : ℓ ≤ 0) => have q96 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q95 q93 :); have q97 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q96) (Cash.L.negD _ _ 1 q20
                                    (Cash.L.packD _ _ q15)) :); (Cash.L.botD _ q97 :)
                                  have q99 := fun (q84 : Cash.L.D q85 6) => have q92 := (fun (q87 : 0 < ℓ⁻¹) => have q90 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q89 q87 :); have q91 := (Cash.L.intersect _ 1 _
                                    (Cash.L.packD _ _ q90) q84 :); (Cash.L.botD _ q91 :) :); (Or.elim (And.left q86) q92 q98 :)
                                  have q100 := @Cash.L.weaken ℝ _ q85 1 3 rfl (Cash.L.refute _ _ q99)
                                  have q101 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q83 q100
                                  have q102 := @Cash.Proof.cLeaf ℝ q3 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q103 := Cash.Proof.both _ _ _ _ _ _ _ q62 q102 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                  have q104 := Cash.Proof.both _ _ _ _ _ _ _ q47 q103 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                  have q106 := fun (q66 : Cash.L.D q69 3) => Cash.L.orClash _ _ _ _ q81 q101 (Cash.L.negD _ _ _ q104 q66)
                                  have q107 := @Cash.L.unpackD ℝ q3 q69 Cash.Proof.Kind.eq (Cash.L.refute _ _ q106)
                                  have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q34 rfl
                                  have q109 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q60) rfl
                                  have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q67) rfl
                                  have q111 := Cash.Proof.mulL _ _ _ _ _ _ q109 q110 (@Cash.Proof.aj ℝ _ q78 _)
                                  have q112 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q78 (Cash.Proof.leaf ⟨0, 1, 0⟩ q67))
                                  have q113 := Cash.Proof.heqMul _ _ _ q107 (Cash.Proof.mulL _ _ _ _ _ _ q108 q111 q112)
                                  have q114 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ _ q7 _ (@Cash.Proof.normAtom ℝ q3 (log ℓ)) q5) (@Cash.Proof.normNeg ℝ _ _ q68 _
                                    (@Cash.Proof.normAtom ℝ q3 (log ℓ⁻¹)) q102) (@Cash.Proof.ajs ℝ _ _ _)) (And.right (And.right (Cash.L.Rules.inv ℓ)))
                                  have q115 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ q68 q7 _ _ _ q77 (@Cash.Proof.cLeaf ℝ _ q4 _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (Cash.L.packD _ _ q114)
                                  have q116 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q68 q7) Cash.Proof.Kind.eq q115
                                  have q117 := Cash.Proof.right0 _ _ _ _ _ q77 (@Cash.Proof.azl ℝ q3 q7)
                                  have q118 := Cash.Proof.left1 _ _ _ _ _ q117 (@Cash.Proof.aj ℝ q3 q78 q7)
                                  have q119 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q78 q7)
                                  have q120 := Cash.Proof.hadd _ _ _ _ _ q113 q116 (Cash.Proof.left1 _ _ _ _ _ q118 q119)
                                  have q123 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q125 := fun (q1 : ¬0 ≤ log (2 / ℓ)) => have q63 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.normNeg ℝ _ _ _ _
                                    (@Cash.Proof.normAtom ℝ _ _) q61) (@Cash.Proof.azl ℝ _ _)) (Cash.Proof.negLE _ _ _ q1) :); have q64 := (Cash.L.negD _ _ 2 q61 (Cash.L.negD _ _ 1 q62 (Cash.L.packD _ _ q63)) :);
                                    have q121 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (@Cash.L.unpackD ℝ q3 q65 Cash.Proof.Kind.gt q64) q120 (@Cash.Proof.right1 ℝ _ _ _ q65 q7 _ (@Cash.Proof.right0 ℝ _ q78 q7 q65 _ q7 q62
                                    (@Cash.Proof.azl ℝ q3 q7)) (@Cash.Proof.aj ℝ _ _ q7)) :); have q122 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q59 q121 (@Cash.Proof.right0 ℝ _ _ q7 _ _ q7 q47
                                    (@Cash.Proof.azl ℝ q3 q7)) :); have q124 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q27 q122 q123 :); (Cash.Proof.hfalse q124 :)
                                  exact Classical.byContradiction q125)
    have b : 1 ≤ g^6/ℓ := by (set_option backward.isDefEq.respectTransparency false in
                              let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                              let q3 := Cash.Proof.pre (log ℓ) 1 Cash.Proof.eps
                              have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ q3
                              have q7 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q2 ℓ) (@Cash.Proof.normAtom ℝ q2 (log ℓ))
                              have q8 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              let q9 := Cash.Proof.pre ℓ 1 Cash.Proof.eps
                              have q10 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
                              have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                              have q12 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
                              have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ℓ) q11 q12
                              have q14 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 l
                              have q15 := @Cash.L.topD ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                              have q16 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q17 := @Cash.Proof.cLeaf ℝ q2 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q18 := Cash.Proof.both _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                              have q19 := @Cash.Proof.cLeaf ℝ q2 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 ℓ) q19
                              have q21 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                              have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q20 q21
                              have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 r
                              have q25 := fun (q5 : Cash.L.D q6 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q7 (@Cash.L.linkOne ℝ q2 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q8 q10) (@Cash.Proof.azr ℝ q2 q6) 1 _ 6 _
                                (Cash.L.packD _ _ q14) q15 (Cash.L.negD _ _ 5 q18 (Cash.L.packD _ _ q23)) q5 rfl
                              have q26 := @Cash.L.unpackD ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q4 (Cash.L.refute _ _ q25))
                              let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 6 Cash.Proof.eps)
                              let q29 := Cash.Proof.pre (Cash.L.Lg q28) 1 Cash.Proof.eps
                              let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
                              let q31 := Cash.Proof.pre ℓ⁻¹ 1 Cash.Proof.eps
                              let q32 := Cash.Proof.pre g 6 q31
                              let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ q32
                              let q34 := Cash.Proof.pre (Cash.L.Lg q33) 1 Cash.Proof.eps
                              let q35 := Cash.Proof.leaf ⟨0, 1, 0⟩ q34
                              let q36 := Cash.Proof.pre (log ℓ⁻¹) 1 Cash.Proof.eps
                              let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
                              let q38 := Cash.Proof.node q30 (Cash.Proof.node q35 q37)
                              have q39 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ℓ) (@Cash.Proof.normAtom ℝ q2 ℓ) (@Cash.Proof.normAtom ℝ q2 (ℓ⁻¹))
                              have q40 := Cash.L.linkGiven _ _ _ q39 (@Cash.Proof.normAtom ℝ q2 (log ℓ⁻¹))
                              have q41 := Cash.Proof.preL g _ _ _ 6 (@Cash.Proof.epsL ℝ q2 q31)
                              have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
                              have q43 := @Cash.Proof.cLeaf ℝ q2 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q44 := @Cash.Proof.cLeaf ℝ q2 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
                              have q46 := Cash.Proof.left1 _ _ _ _ _ q44 (@Cash.Proof.azr ℝ q2 q45)
                              have q47 := Cash.Proof.both _ _ _ _ _ _ _ q43 q46 (@Cash.Proof.azl ℝ q2 q45)
                              have q48 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q28) q40 (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q33) q42 (@Cash.Proof.aj ℝ q2 q30 q37) q47
                              have q51 := Cash.Proof.preB g _ _ _ 3 3 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                              have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
                              let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 3 Cash.Proof.eps)
                              have q55 := Cash.Proof.preB g _ _ _ 2 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                              have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q55 rfl
                              let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 2 Cash.Proof.eps)
                              have q59 := Cash.Proof.preB g _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                              have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
                              let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps)
                              have q63 := Cash.Proof.left0 _ _ _ _ _ q8 (@Cash.Proof.azl ℝ q2 q62)
                              have q64 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl)
                              have q65 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q66 := Cash.Proof.both _ _ _ _ _ _ _ q16 q65 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                              have q67 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q68 := Cash.Proof.both _ _ _ _ _ _ _ q8 q67 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                              have q69 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ g _ q62 _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q16)
                                (@Cash.Proof.ajs ℝ _ q62 _)) h
                              have q70 := Cash.L.negD _ _ 6 q66 (Cash.L.negD _ _ 5 q68 (Cash.L.packD _ _ q69))
                              have q72 := fun (q61 : Cash.L.D q62 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q62) (@Cash.L.linkOne ℝ q2 Cash.L.Rules.realLaw) q63
                                (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q61 q64 q70 (@Cash.L.topD ℝ _ _) rfl
                              have q74 := fun (q57 : Cash.L.D q58 6) => Cash.L.Product.conflict _ _ _ q60 _ _ _ (Cash.L.refute _ _ q72) (Cash.L.refute _ _ q72) q57 rfl
                              have q76 := fun (q53 : Cash.L.D q54 6) => Cash.L.Product.conflict _ _ _ q56 _ _ _ (Cash.L.refute _ _ q74) (Cash.L.refute _ _ q72) q53 rfl
                              have q78 := fun (q50 : Cash.L.D q28 6) => Cash.L.Product.conflict _ _ _ q52 _ _ _ (Cash.L.refute _ _ q76) (Cash.L.refute _ _ q76) q50 rfl
                              have q80 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 ℓ))
                              have q82 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                              have q83 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31)
                              have q84 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (ℓ⁻¹)) q82 q83
                              have q89 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                              have q90 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q20 q89
                              have q93 := fun (q88 : ℓ ≤ 0) => have q91 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q90 q88 :); have q92 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q91) (Cash.L.negD _ _ 1 q19
                                (Cash.L.packD _ _ q14)) :); (Cash.L.botD _ q92 :)
                              have q94 := fun (q79 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) 6) => have q87 := (fun (q81 : 0 < ℓ⁻¹) => have q85 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q84 q81 :); have q86 := (Cash.L.intersect _ 1 _
                                (Cash.L.packD _ _ q85) q79 :); (Cash.L.botD _ q86 :) :); (Or.elim (And.left q80) q87 q93 :)
                              have q96 := fun (q49 : Cash.L.D q33 6) => Cash.L.Product.conflict _ _ _ q42 _ _ _ (Cash.L.refute _ _ q78) (Cash.L.refute _ _ q94) q49 rfl
                              have q97 := @Cash.L.weaken ℝ _ q33 1 3 rfl (Cash.L.refute _ _ q96)
                              have q98 := @Cash.Proof.cLeaf ℝ q2 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q99 := @Cash.Proof.cLeaf ℝ q2 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q100 := @Cash.Proof.cLeaf ℝ q2 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q101 := Cash.Proof.both _ _ _ _ _ _ _ q99 q100 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                              have q102 := Cash.Proof.both _ _ _ _ _ _ _ q98 q101 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                              have q104 := fun (q27 : Cash.L.D q38 3) => Cash.L.orClash _ _ _ _ q48 q97 (Cash.L.negD _ _ _ q102 q27)
                              have q105 := @Cash.L.unpackD ℝ q2 q38 Cash.Proof.Kind.eq (Cash.L.refute _ _ q104)
                              have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q29) (@Eq.refl Bool true)
                              have q107 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q34) rfl
                              have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q36) rfl
                              have q109 := Cash.Proof.mulL _ _ _ _ _ _ q107 q108 (@Cash.Proof.aj ℝ _ q45 _)
                              have q110 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) (Cash.Proof.node q45 (Cash.Proof.leaf ⟨0, 1, 0⟩ q36))
                              have q111 := Cash.Proof.heqMul _ _ _ q105 (Cash.Proof.mulL _ _ _ _ _ _ q106 q109 q110)
                              have q112 := @Cash.Proof.cLeaf ℝ q2 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q114 := Cash.Proof.left0 _ _ _ _ _ q8 (@Cash.Proof.azl ℝ q2 q33)
                              have q115 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q2 g)
                              have q116 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q115 q60) (@Cash.Proof.normAtom ℝ q2 g) q56
                              have q117 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q116 q52) (@Cash.Proof.normAtom ℝ q2 (ℓ⁻¹)) q42
                              have q118 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (g ^ 6 :) ℓ) q117
                              have q119 := @Cash.Proof.cLeaf ℝ q2 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q120 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q118 q119) (@Cash.Proof.aj ℝ _ _ _)
                              have q122 := @Cash.Proof.cLeaf ℝ q2 q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q123 := Cash.Proof.both _ _ _ _ _ _ _ q16 q122 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                              let q127 := Cash.Proof.pre (Cash.L.Lg q62) 1 Cash.Proof.eps
                              have q128 := @Cash.Proof.aLeaf ℝ q2 q127 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                              have q129 := @Cash.Proof.cLeaf ℝ q2 q127 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                              let q130 := Cash.Proof.pre (Cash.L.Lg q58) 1 Cash.Proof.eps
                              let q131 := Cash.Proof.leaf ⟨1, 0, 0⟩ q130
                              have q132 := Cash.Proof.left1 _ _ _ _ _ q129 (@Cash.Proof.azr ℝ q2 q131)
                              have q133 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q62) (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q58) q60 q128 q132
                              have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q130) (@Eq.refl Bool true)
                              have q135 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q2 q127) (@Eq.refl Bool true)
                              have q136 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ q130) (Cash.Proof.leaf ⟨0, 4, 0⟩ q127)
                              have q137 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q133)) (Cash.Proof.mulL _ _ _ _ _ _ q134 q135 q136)
                              let q138 := Cash.Proof.pre (Cash.L.Lg q54) 1 Cash.Proof.eps
                              have q139 := @Cash.Proof.aLeaf ℝ q2 q138 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                              have q140 := @Cash.Proof.cLeaf ℝ q2 q138 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                              let q141 := Cash.Proof.leaf ⟨2, 0, 0⟩ q138
                              have q142 := @Cash.Proof.left1 ℝ _ q30 (Cash.Proof.leaf ⟨0, 2, 0⟩ q138) q141 Cash.Proof.z q30 q140 (@Cash.Proof.azr ℝ q2 q30)
                              have q143 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q54) (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q28) q52 q139 q142
                              have q144 := Cash.Proof.hadd _ _ _ _ _ q137 (Cash.L.unpackD _ _ (Cash.L.packD _ _ q143)) (@Cash.Proof.right1 ℝ _ q30 _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                (@Cash.Proof.aj ℝ _ q30 _))
                              let q147 := Cash.Proof.leaf ⟨1, 0, 0⟩ q127
                              let q148 := Cash.Proof.node (Cash.Proof.node q131 (Cash.Proof.leaf ⟨0, 1, 0⟩ q138)) q147
                              have q149 := @Cash.Proof.cLeaf ℝ q2 q127 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q150 := @Cash.Proof.cLeaf ℝ q2 q130 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              let q151 := Cash.Proof.leaf ⟨1, 0, 0⟩ q138
                              have q152 := Cash.Proof.left0 _ _ _ _ _ q150 (@Cash.Proof.azl ℝ q2 q151)
                              have q153 := Cash.Proof.both _ _ _ _ _ _ _ q152 q149 (@Cash.Proof.azr ℝ q2 q151)
                              have q154 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q58) (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q62) (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q54) q56
                                (@Cash.Proof.aj ℝ q2 q131 q147) q153
                              have q155 := @Cash.L.weaken ℝ _ q54 1 3 rfl (Cash.L.refute _ _ q76)
                              have q156 := @Cash.Proof.cLeaf ℝ q2 q127 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q157 := @Cash.Proof.cLeaf ℝ q2 q130 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q158 := @Cash.Proof.cLeaf ℝ q2 q138 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q159 := @Cash.Proof.both ℝ _ q131 (Cash.Proof.leaf ⟨0, 1, 0⟩ q138) (Cash.Proof.leaf ⟨0, 1, 0⟩ q130) q151 Cash.Proof.z Cash.Proof.z Cash.Proof.z q157 q158 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                              have q160 := Cash.Proof.both _ _ _ _ _ _ _ q159 q156 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                              have q162 := fun (q146 : Cash.L.D q148 3) => Cash.L.orClash _ _ _ _ q154 q155 (Cash.L.negD _ _ _ q160 q146)
                              have q163 := @Cash.L.unpackD ℝ q2 q148 Cash.Proof.Kind.eq (Cash.L.refute _ _ q162)
                              have q164 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q127) rfl
                              have q165 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q130) rfl
                              have q166 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q138) (@Eq.refl Bool true)
                              let q167 := Cash.Proof.leaf ⟨0, 2, 0⟩ q130
                              have q168 := Cash.Proof.mulL _ _ _ _ _ _ q165 q166 (@Cash.Proof.aj ℝ q2 q167 q141)
                              let q169 := Cash.Proof.node q167 q141
                              have q170 := @Cash.Proof.aj ℝ q2 q169 (Cash.Proof.leaf ⟨0, 2, 0⟩ q127)
                              have q171 := Cash.Proof.heqMul _ _ _ q163 (Cash.Proof.mulL _ _ _ _ _ _ q168 q164 q170)
                              have q174 := fun (q172 : Cash.L.D q147 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q62) (@Cash.L.linkOne ℝ q2 Cash.L.Rules.realLaw) q63
                                (@Cash.Proof.azr ℝ q2 q147) _ 1 5 _ (@Cash.L.topD ℝ q2 q62) q64 q70 q172 rfl
                              have q175 := @Cash.L.unpackD ℝ q2 q147 Cash.Proof.Kind.ge (Cash.L.refute _ _ q174)
                              have q176 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q127) rfl
                              have q177 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.ge Cash.Proof.Kind.gt q147 (Cash.Proof.leaf ⟨6, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨6, 0, 0⟩ q127) q175 (@Cash.Proof.hpos ℝ q2 (⟨6, 0, 0⟩) rfl) q176
                              have q178 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ _ q6 _ (@Cash.Proof.normAtom ℝ q2 (log ℓ)) q4) (@Cash.Proof.normNeg ℝ _ _ q37 _
                                (@Cash.Proof.normAtom ℝ q2 (log ℓ⁻¹)) q100) (@Cash.Proof.ajs ℝ _ _ _)) (And.right (And.right (Cash.L.Rules.inv ℓ)))
                              have q179 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q180 := Cash.Proof.both _ _ _ _ _ _ _ q44 q179 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                              let q181 := Cash.Proof.node q37 q6
                              have q182 := @Cash.L.unpackD ℝ q2 q181 Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q180 (Cash.L.packD _ _ q178))
                              have q183 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q177 q182 (@Cash.Proof.aj ℝ _ _ q181)
                              have q184 := @Cash.Proof.aLeaf ℝ q2 q127 (⟨0, 2, 0⟩) (⟨6, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                              let q185 := Cash.Proof.leaf ⟨4, 0, 0⟩ q127
                              have q186 := Cash.Proof.right0 _ _ _ _ _ q184 (@Cash.Proof.aj ℝ q2 q185 q181)
                              have q187 := @Cash.Proof.aj ℝ q2 q169 (Cash.Proof.node q185 q181)
                              have q188 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q171 q183 (Cash.Proof.left1 _ _ _ _ _ q186 q187)
                              have q189 := @Cash.Proof.cLeaf ℝ q2 q130 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                              have q190 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ q130) (Cash.Proof.leaf ⟨0, 2, 0⟩ q138) q167 q141 Cash.Proof.z Cash.Proof.z Cash.Proof.z q189 q140 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                              have q191 := Cash.Proof.left1 _ _ _ _ _ q190 (@Cash.Proof.azr ℝ q2 q35)
                              have q192 := @Cash.Proof.cLeaf ℝ q2 q127 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                              have q193 := @Cash.Proof.right0 ℝ _ q185 q181 (Cash.Proof.leaf ⟨0, 4, 0⟩ q127) Cash.Proof.z q181 q192 (@Cash.Proof.azl ℝ q2 q181)
                              have q194 := Cash.Proof.both _ _ _ _ _ _ _ q191 q193 (@Cash.Proof.aj ℝ q2 q35 q181)
                              have q195 := @Cash.Proof.aj ℝ q2 q30 (Cash.Proof.node q35 q181)
                              have q197 := Cash.Proof.both _ _ _ _ _ _ _ q43 (@Cash.Proof.both ℝ _ q45 _ q35 q181 _ q6 q6 q112 (@Cash.Proof.right0 ℝ _ q37 q6 _ _ q6 q44 (@Cash.Proof.azl ℝ _ q6)) (@Cash.Proof.azl ℝ _ q6))
                                (@Cash.Proof.azl ℝ q2 q6)
                              have q200 := fun (q1 : (¬1 ≤ g ^ 6 / ℓ :)) => have q121 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q120 (Cash.Proof.negLE _ _ _ q1) :); have q125 := (fun (q113 : Cash.L.D q45 5) =>
                                Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q33) (@Cash.L.linkOne ℝ q2 Cash.L.Rules.realLaw) q114 (@Cash.Proof.azr ℝ q2 q45) _ _ 2 _ (Cash.L.refute _ _ q96) q15
                                (Cash.L.negD _ _ 1 q123 (Cash.L.packD _ _ q121)) q113 rfl :); have q126 := (@Cash.L.unpackD ℝ q2 q35 Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q112 (Cash.L.refute _ _ q125)) :);
                                have q145 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q126 q144 (@Cash.Proof.right1 ℝ _ q30 _ q35 _ _ (@Cash.Proof.right0 ℝ _ _ _ q35 _ _ (@Cash.Proof.aj ℝ _ q35 _) (@Cash.Proof.aj ℝ _ _ _))
                                (@Cash.Proof.aj ℝ _ q30 _)) :); have q196 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q145 q188 (Cash.Proof.left1 _ _ _ _ _ q194 q195) :);
                                have q198 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q111 q196 q197 :); have q199 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q26 q198 q179 :); (Cash.Proof.hfalse q199 :)
                              exact Classical.byContradiction q200)
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Cash.Rules.natNonneg ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) m
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q7 := fun (q1 : ¬1 ≤ z) => have q3 : (0 : ℝ) ≤ (Nat.cast m) := (q2 :); have q5 : ((Nat.cast m * log (2 / ℓ) + g ^ 6 / ℓ :) : ℝ) < 1 := ((not_le.mp q1) :);
       (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr q3) (sub_nonneg.mpr a)) + q5 + b : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q7)
  have n : C-D ≤ (C-D)*z := by (set_option backward.isDefEq.respectTransparency false in
                                have q5 := fun (q1 : ¬C - D ≤ (C - D) * z) => have q2 : (((C - D) * z) : ℝ) < (C - D) := ((not_le.mp q1) :); have q3 : (((C - D) * z) : ℝ) < (C - D) := ((not_le.mp q1) :);
                                  (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr c) (le_of_lt (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (sub_nonneg.mpr i))))
                                                     (sub_pos.mpr q2))) (sub_nonneg.mpr i)) + q3 : (0 : ℝ) < 0) :)
                                exact Classical.byContradiction q5)
  unfold load
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := discFactor m * (rdLog K / 2)
   have q7 := fun (q1 : (¬w + Nat.cast m * (q3 + D * log (2 / ℓ)) + D * g ^ 6 / ℓ + (C - D) ≤ w + Nat.cast m * (q3 + C * log (2 / ℓ)) + C * g ^ 6 / ℓ :)) =>
     have q4 : ((C - D) : ℝ) ≤ ((C - D) * (Nat.cast m * log (2 / ℓ) + g ^ 6 / ℓ) :) := (n :);
     have q5 : ((w + Nat.cast m * (q3 + C * log (2 / ℓ)) + C * g ^ 6 / ℓ :) : ℝ) < (w + Nat.cast m * (q3 + D * log (2 / ℓ)) + D * g ^ 6 / ℓ + (C - D) :) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q4 + q5 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q7)

theorem disc (m) : 1 ≤ discFactor m ∧ discFactor m ≤ 4 := by
  unfold discFactor; split <;> norm_num

theorem dyad (m : ℕ) (h : 0 < m) :
    ∃ L : ℕ, (∃ k : ℕ, L = 2^k) ∧ m ≤ L ∧ L ≤ 2*m ∧
      (L:ℝ)^2 ≤ (m:ℝ)^2 * discFactor m := by
  by_cases p : ∃ k : ℕ, m = 2^k
  · exact ⟨m,p,le_rfl,by omega,by simp [discFactor,p]⟩
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near (show 1 ≤ m from h) (by decide : 1 < 2)
  have l : 2^(n+1) ≤ 2*m := by rw [pow_succ']; exact Nat.mul_le_mul_left _ lo
  refine ⟨_,⟨_,rfl⟩,hi.le,l,?_⟩
  rw [discFactor,if_neg p]
  (set_option backward.isDefEq.respectTransparency false in
   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q4 : ℝ := Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps
   let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
   let q6 := Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps
   let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
   let q8 := Cash.Proof.pre (log (Nat.cast 2 ^ n)) 1 Cash.Proof.eps
   let q9 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
   let q10 := Cash.Proof.node q7 q9
   let q12 : ℝ := Nat.cast 2 ^ n
   let q13 := Cash.Proof.pre q12 1 Cash.Proof.eps
   have q14 := And.right (@Cash.Rules.powFacts ℝ q3 (Nat.cast 2) n)
   have q20 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q20
   have q22 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
   have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q21 q22
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q26 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q27 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
   have q28 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q25 (Cash.L.negD _ _ 1 q26 q27)
   have q30 := fun (q19 : @LE.le ℝ _ (Nat.cast 2) 0) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 q19 :); have q29 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ q24) q28 :); (Cash.L.botD _ q29 :)
   have q31 := fun (q11 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) 6) => have q18 := (fun (q15 : OfNat.ofNat (nat_lit 0) < q12) => have q16 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q12 _ _ _ _
     (@Cash.Proof.normAtom ℝ _ q12) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q15 :); have q17 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q16) q11 :);
     (Cash.L.botD _ q17 :) :); (Or.elim (And.left q14) q18 q30 :)
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q4) rfl
   have q33 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 (Nat.cast m)) q32
   have q34 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q3 2)
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q13) rfl
   have q36 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q12) q34 q35
   have q37 := Eq.trans (@Cash.Rules.powAdd ℝ q3 (Nat.cast 2) n 1) q36
   have q38 := Eq.trans (@Cash.Rules.castNatPow ℝ q3 2 (n + 1)) q37
   have q39 := @Cash.Proof.cLeaf ℝ q3 q13 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q40 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.castNatMul ℝ q3 2 m) q33) (Cash.Proof.normNeg _ _ _ q38 q39) (@Cash.Proof.ajs ℝ _ _ _)
   have q41 := @Cash.Proof.sendCmp ℝ q3 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge (2 ^ (n + 1) :) (2 * m) l
   have q42 := Cash.L.packD _ _ (Cash.Proof.certify _ _ _ _ q40 q41)
   have q43 := @Cash.Proof.cLeaf ℝ q3 q13 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q44 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q45 := Cash.Proof.both _ _ _ _ _ _ _ q43 q44 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q46 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q13) rfl
   have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
   have q48 := Cash.Proof.mulL _ _ _ _ _ _ q46 q47 (@Cash.Proof.aj ℝ _ _ _)
   have q49 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q48 (Cash.L.negD _ _ 5 q45 q42)
   have q50 := @Cash.Proof.cLeaf ℝ q3 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q51 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q52 := Cash.Proof.both _ _ _ _ _ _ _ q50 q51 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q54 := fun (q2 : Cash.L.D q10 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q5) (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _))
     (@Cash.Proof.left0 ℝ _ _ q5 _ _ q5 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ q5)) (@Cash.Proof.left1 ℝ _ q7 q9 _ _ q7 (@Cash.Proof.cLeaf ℝ _ q8 _ _ rfl) (@Cash.Proof.azr ℝ _ q7)) _ _ 5 _ (@Cash.L.topD ℝ q3 q5)
     (Cash.L.refute _ _ q31) (Cash.L.negD _ _ _ q52 q49) q2 rfl
   have q55 := @Cash.L.unpackD ℝ q3 q10 Cash.Proof.Kind.ge (Cash.L.refute _ _ q54)
   let q57 := Cash.Proof.leaf ⟨2, 0, 0⟩ q13
   let q58 := Cash.Proof.pre (Cash.L.Lg q57) 1 Cash.Proof.eps
   let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
   let q60 := Cash.Proof.node q59 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let q61 := Cash.Proof.node q60 q9
   have q62 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q63 := @Cash.Proof.normAtom ℝ q3 (log (Nat.cast 2 ^ n) :)
   have q64 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q3 q12) q63
   let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
   have q66 := @Cash.Proof.ajs ℝ q3 q65 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q67 := @Cash.Proof.cLeaf ℝ q3 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q68 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q69 := Cash.Proof.left1 _ _ _ _ _ q68 (@Cash.Proof.azr ℝ q3 q59)
   have q70 := Cash.Proof.both _ _ _ _ _ _ _ q69 q67 (@Cash.Proof.azr ℝ q3 q59)
   have q71 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q64 q62 (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q57) q35 q66 q70
   have q73 := fun (q56 : Cash.L.D q61 3) => Cash.L.orClash _ _ _ _ q71 (@Cash.L.posScaleD ℝ _ _ q57 _ 3 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q35 (@Cash.L.weaken ℝ _ _ 1 3 rfl (Cash.L.refute _ _ q31))) q56
   have q74 := @Cash.L.unpackD ℝ q3 q61 Cash.Proof.Kind.eq (Cash.L.refute _ _ q73)
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q8) (@Eq.refl Bool true)
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q58) (@Eq.refl Bool true)
   have q77 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q77 rfl
   let q79 := Cash.Proof.leaf ⟨0, 1, 0⟩ q58
   have q80 := @Cash.Proof.aj ℝ q3 q79 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q81 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q79 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q65
   have q82 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q76 q78 q80) q75 q81
   have q83 := Cash.Proof.preB q12 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q84 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q83 rfl
   have q85 := @Cash.Proof.aLeaf ℝ q3 q58 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q86 := Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre q12 2 Cash.Proof.eps)
   have q87 := @Cash.Proof.cLeaf ℝ q3 q58 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q88 := Cash.Proof.pre (Cash.L.Lg q86) 1 Cash.Proof.eps
   let q89 := Cash.Proof.leaf ⟨1, 0, 0⟩ q88
   have q90 := Cash.Proof.left0 _ _ _ _ _ q87 (@Cash.Proof.azl ℝ q3 q89)
   have q91 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q57) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q86) q84 q85 q90
   have q92 := @Cash.Proof.cLeaf ℝ q3 q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q93 := Cash.Proof.both _ _ _ _ _ _ _ q87 q92 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q94 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q58) rfl
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q88) rfl
   let q96 := Cash.Proof.leaf ⟨0, 1, 1⟩ q88
   have q97 := Cash.Proof.mulL _ _ _ _ _ _ q94 q95 (@Cash.Proof.aj ℝ q3 q59 q96)
   have q98 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q97 (Cash.L.negD _ _ 4 q93 (Cash.L.packD _ _ q91))
   have q99 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q59 q96) Cash.Proof.Kind.eq q98
   let q101 : ℝ := Cash.Proof.pre (Nat.cast m) 2 Cash.Proof.eps
   let q102 := Cash.Proof.leaf ⟨1, 0, 0⟩ q101
   let q103 := Cash.Proof.pre (Cash.L.Lg q102) 1 Cash.Proof.eps
   let q104 := Cash.Proof.leaf ⟨1, 0, 1⟩ q103
   let q105 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ q101)) 1 Cash.Proof.eps
   let q106 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q104 (Cash.Proof.leaf ⟨0, 1, 1⟩ q105))
   have q107 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨4, 0, 0⟩ q101)
   have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q101) rfl
   have q109 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q110 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q111 := Cash.L.assemble _ _ _ _ _ _ q62 q62 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q109 q110
   let q112 := Cash.Proof.leaf ⟨1, 0, 0⟩ q103
   have q113 := @Cash.Proof.ajs ℝ q3 q112 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q114 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q115 := @Cash.Proof.cLeaf ℝ q3 q103 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q116 := Cash.Proof.leaf ⟨1, 0, 0⟩ q105
   have q117 := Cash.Proof.left0 _ _ _ _ _ q115 (@Cash.Proof.azl ℝ q3 q116)
   have q118 := Cash.Proof.both _ _ _ _ _ _ _ q114 q117 (@Cash.Proof.azl ℝ q3 q116)
   have q119 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q102) q111 q107 q108 q113 q118
   have q121 := Cash.Proof.preB (Nat.cast m) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q122 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q121 rfl
   have q124 := @Cash.Proof.left1 ℝ _ q7 q9 q65 Cash.Proof.z q7 q67 (@Cash.Proof.azr ℝ q3 q7)
   have q125 := @Cash.Proof.cLeaf ℝ q3 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q126 := Cash.Proof.left0 _ _ _ _ _ q125 (@Cash.Proof.azl ℝ q3 q5)
   have q128 := fun (q123 : Cash.L.D q5 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q5) q64 q126 q124 _ _ 5 _ q123 (Cash.L.refute _ _ q31) (Cash.L.negD _ _ _ q52 q49) (@Cash.L.topD ℝ q3 q10)
     (@Eq.refl Bool true)
   have q130 := fun (q120 : Cash.L.D q102 6) => Cash.L.Product.conflict _ _ _ q122 _ _ _ (Cash.L.refute _ _ q128) (Cash.L.refute _ _ q128) q120 rfl
   have q131 := @Cash.L.weaken ℝ _ q102 1 3 rfl (Cash.L.refute _ _ q130)
   have q132 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl) q108 q131
   have q133 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q77 rfl
   have q134 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q103) (@Eq.refl Bool true)
   have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q105) rfl
   let q136 := Cash.Proof.leaf ⟨0, 1, 0⟩ q103
   have q137 := Cash.Proof.mulL _ _ _ _ _ _ q134 q135 (@Cash.Proof.aj ℝ q3 q136 q116)
   have q138 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q136 q116)
   have q139 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q140 := @Cash.Proof.cLeaf ℝ q3 q103 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q141 := @Cash.Proof.cLeaf ℝ q3 q105 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   let q142 := Cash.Proof.leaf ⟨0, 1, 1⟩ q103
   let q143 := Cash.Proof.leaf ⟨1, 0, 1⟩ q105
   have q144 := @Cash.Proof.both ℝ _ q104 (Cash.Proof.leaf ⟨0, 1, 1⟩ q105) q142 q143 Cash.Proof.z Cash.Proof.z Cash.Proof.z q140 q141 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q145 := Cash.Proof.both _ _ _ _ _ _ _ q139 q144 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q147 := fun (q100 : Cash.L.D q106 3) => have q146 := (Cash.L.posScaleD _ _ _ 3 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q133 q137 q138) (Cash.L.negD _ _ _ q145 q100) :);
     (Cash.L.orClash _ _ _ _ q119 q132 q146 :)
   have q148 := @Cash.L.unpackD ℝ q3 q106 Cash.Proof.Kind.eq (Cash.L.refute _ _ q147)
   have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q77 rfl
   have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q103) rfl
   have q151 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q105) rfl
   have q152 := @Cash.Proof.mulL ℝ _ q104 (Cash.Proof.leaf ⟨0, 1, 1⟩ q105) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q142 q143 (Cash.Proof.node q142 q143) q150 q151 (@Cash.Proof.aj ℝ q3 q142 q143)
   have q153 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q142 q143)
   have q154 := Cash.Proof.heqMul _ _ _ q148 (Cash.Proof.mulL _ _ _ _ _ _ q149 q152 q153)
   have q155 := Cash.Proof.hadd _ _ _ _ _ q99 q154 (@Cash.Proof.both ℝ _ q59 q96 _ _ q60 _ _ (@Cash.Proof.aj ℝ _ q59 _) (@Cash.Proof.aj ℝ _ q96 _) (@Cash.Proof.aj ℝ _ q60 _))
   have q156 := @Cash.Proof.aLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q157 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q158 := @Cash.Proof.left1 ℝ _ q112 (Cash.Proof.leaf ⟨0, 2, 0⟩ q6) (Cash.Proof.leaf ⟨2, 0, 0⟩ q6) Cash.Proof.z q112 q157 (@Cash.Proof.azr ℝ q3 q112)
   have q159 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q5) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q102) q122 q156 q158
   have q160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q103) rfl
   have q161 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) (@Eq.refl Bool true)
   let q162 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
   have q163 := Cash.Proof.mulL _ _ _ _ _ _ q160 q161 (@Cash.Proof.aj ℝ q3 q104 q162)
   have q164 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q159)) q163
   let q166 := Cash.Proof.node q89 (Cash.Proof.leaf ⟨0, 1, 0⟩ q105)
   have q167 := @Cash.Proof.cLeaf ℝ q3 q101 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q168 := @Cash.Proof.left1 ℝ _ q86 (Cash.Proof.leaf ⟨0, 4, 0⟩ q101) (Cash.Proof.leaf ⟨4, 0, 0⟩ q101) Cash.Proof.z q86 q167 (@Cash.Proof.azr ℝ q3 q86)
   have q169 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl) q108 (Cash.L.refute _ _ q130)
   have q170 := Eq.trans (@Cash.Rules.castNatPow ℝ q3 2 (n + 1)) q37
   have q171 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q170) q84
   have q172 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast m))
   have q173 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q172 q122) (@Cash.Proof.normNat ℝ q3 4) q108
   have q174 := @Cash.Proof.cLeaf ℝ q3 q101 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q175 := @Cash.Proof.aj ℝ q3 q86 (Cash.Proof.leaf ⟨0, 4, 0⟩ q101)
   have q176 := Cash.Proof.normSub _ _ _ _ _ q171 (Cash.Proof.normNeg _ _ _ q173 q174) q175
   have q178 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre q12 2 Cash.Proof.eps)
   have q179 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) q178 rfl
   have q180 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q101) rfl
   have q181 := Cash.Proof.mulL _ _ _ _ _ _ q179 q180 (@Cash.Proof.aj ℝ _ _ _)
   have q183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q178 rfl
   have q184 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q3 q101) rfl
   have q186 := @Cash.Proof.cLeaf ℝ q3 q105 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q187 := @Cash.Proof.left1 ℝ _ q89 (Cash.Proof.leaf ⟨0, 1, 0⟩ q105) q116 Cash.Proof.z q89 q186 (@Cash.Proof.azr ℝ q3 q89)
   have q188 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl) q183 (@Cash.L.topD ℝ _ _)
   have q192 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q88) rfl
   have q193 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q105) rfl
   have q194 := Cash.Proof.mulL _ _ _ _ _ _ q192 q193 (@Cash.Proof.aj ℝ _ _ _)
   have q197 := @Cash.Proof.cLeaf ℝ q3 q88 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q198 := @Cash.Proof.cLeaf ℝ q3 q103 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q199 := @Cash.Proof.cLeaf ℝ q3 q105 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q200 := @Cash.Proof.both ℝ _ q142 q143 q104 (Cash.Proof.leaf ⟨0, 1, 1⟩ q105) Cash.Proof.z Cash.Proof.z Cash.Proof.z q198 q199 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q201 := Cash.Proof.both _ _ _ _ _ _ _ q197 q200 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q202 := Cash.Proof.right0 _ _ _ _ _ q201 (@Cash.Proof.azl ℝ q3 q162)
   have q203 := @Cash.Proof.left1 ℝ _ q60 (Cash.Proof.node q96 (Cash.Proof.node q142 q143)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q88) (Cash.Proof.node q104 (Cash.Proof.leaf ⟨0, 1, 1⟩ q105))) q162) q162
     (Cash.Proof.node q60 q162) q202 (@Cash.Proof.aj ℝ q3 q60 q162)
   have q206 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q207 := Cash.Proof.both _ _ _ _ _ _ _ q206 q67 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q209 := fun (q1 : (¬HPow.hPow (α := ℝ) (Nat.cast (OfNat.ofNat (nat_lit 2) ^ (n + OfNat.ofNat (nat_lit 1)))) (OfNat.ofNat (nat_lit 2)) ≤ HPow.hPow (α := ℝ) (Nat.cast m) (OfNat.ofNat (nat_lit 2)) * OfNat.ofNat (nat_lit 4) :)) =>
     have q177 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q176 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q182 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 3⟩) rfl) q181 (Cash.L.packD _ _ q177) :);
     have q185 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q183 q184 q175) q182 :); have q190 := (fun (q165 : Cash.L.D q166 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
     (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q86) q107 q168 q187 _ _ _ _ q188 q169 q185 q165 (@Eq.refl Bool true) :); have q191 := (@Cash.L.unpackD ℝ q3 q166 Cash.Proof.Kind.gt (Cash.L.refute _ _ q190) :);
     have q195 := (Cash.Proof.hmul _ _ _ _ _ q191 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q194 :); have q196 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q164 q195 (@Cash.Proof.left0 ℝ _ q104 q162 _ _ _
     (@Cash.Proof.right1 ℝ _ _ _ q104 _ _ (@Cash.Proof.aj ℝ _ q104 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q162)) :); have q204 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q155 q196 q203 :);
     have q205 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q74 q82) q204 (@Cash.Proof.both ℝ _ _ q65 q60 q162 _ _ _ (@Cash.Proof.both ℝ _ q79 _ q59 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q58 _ _
     (@Eq.refl Bool true)) q139 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.ajs ℝ _ q65 q162) (@Cash.Proof.azl ℝ _ _)) :); have q208 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q55 q205 q207 :); (Cash.Proof.hfalse q208 :)
   exact Classical.byContradiction q209)

def paint (D : ℝ) := 100000000 * D

namespace Wing

variable (t : Wing) (x : Batch P K)

set_option maxHeartbeats 4000000 in
theorem height_cost :
    x.h = t.m * t.high.mu * (t.L * t.e x + (t.L/t.q)*t.cost x) := by
  rw [cost,h,show t.m * t.high.mu = t.q/t.a by rw [←payment]; (set_option backward.isDefEq.respectTransparency false in
                                                               let q2 : ℝ := Nat.cast t.m
                                                               let q3 := Band.mu (high t)
                                                               let q4 := q2 * q3
                                                               let q5 := t.a * q4 / t.a
                                                               let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                               let q8 := Cash.Proof.pre q2 1 (Cash.Proof.pre q3 1 Cash.Proof.eps)
                                                               let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                                               let q10 := Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps
                                                               let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                                               let q12 := Cash.Proof.pre t.a 1 Cash.Proof.eps
                                                               let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q3 1 q12))
                                                               let q14 := Cash.Proof.pre (Cash.L.Lg q13) 1 Cash.Proof.eps
                                                               let q15 := Cash.Proof.pre (log t.a) 1 Cash.Proof.eps
                                                               let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
                                                               let q17 := Cash.Proof.node (Cash.Proof.node q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)) q16
                                                               have q18 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 t.a) (@Cash.Proof.normAtom ℝ q7 (log t.a))
                                                               have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ q2 q12 _ _ 1 (@Cash.Proof.preR ℝ _ q3 q12 _ q12 1 (@Cash.Proof.epsR ℝ _ q12))) rfl
                                                               have q20 := @Cash.Proof.cLeaf ℝ q7 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q21 := @Cash.Proof.cLeaf ℝ q7 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                                                               have q23 := Cash.Proof.left0 _ _ _ _ _ q21 (@Cash.Proof.azl ℝ q7 q22)
                                                               have q24 := Cash.Proof.both _ _ _ _ _ _ _ q23 q20 (@Cash.Proof.azr ℝ q7 q22)
                                                               have q25 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q18 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q9) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q13) q19
                                                                 (@Cash.Proof.ajs ℝ q7 q16 q11) q24
                                                               have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                               have q28 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)
                                                               have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 t.a) q27 q28
                                                               have q30 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q29 (And.left (span t))
                                                               have q32 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre q3 1 Cash.Proof.eps)
                                                               have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q32) rfl
                                                               let q35 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                               have q36 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl)
                                                               have q37 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q7) q37
                                                               have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q38 (@Cash.Proof.ajs ℝ _ _ _)
                                                               have q40 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q39 (And.left (mL t))
                                                               have q41 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q42 := @Cash.Proof.cLeaf ℝ q7 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q43 := Cash.Proof.both _ _ _ _ _ _ _ q41 q42 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                               have q44 := @Cash.Proof.cLeaf ℝ q7 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q45 := Cash.Proof.both _ _ _ _ _ _ _ q37 q44 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                               have q46 := Cash.L.negD _ _ 6 q45 (Cash.L.negD _ _ 5 q43 (Cash.L.packD _ _ q40))
                                                               have q48 := fun (q34 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw)
                                                                 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q34 q36 q46 (@Cash.L.topD ℝ _ _) rfl
                                                               have q49 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) q27 (@Cash.Proof.azr ℝ _ _)) (Band.mu_pos (high t))
                                                               have q51 := fun (q31 : Cash.L.D q9 6) => Cash.L.Product.conflict _ _ _ q33 _ 1 _ (Cash.L.refute _ _ q48) (Cash.L.packD _ _ q49) q31 rfl
                                                               have q53 := fun (q26 : Cash.L.D q13 6) => Cash.L.Product.conflict _ _ _ q19 1 _ _ (Cash.L.packD _ _ q30) (Cash.L.refute _ _ q51) q26 rfl
                                                               have q54 := @Cash.L.weaken ℝ _ q13 1 3 rfl (Cash.L.refute _ _ q53)
                                                               have q55 := @Cash.Proof.cLeaf ℝ q7 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q56 := @Cash.Proof.cLeaf ℝ q7 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q57 := @Cash.Proof.cLeaf ℝ q7 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q58 := @Cash.Proof.both ℝ _ q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q14) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) q22 Cash.Proof.z Cash.Proof.z Cash.Proof.z q56 q57
                                                                 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                               have q59 := Cash.Proof.both _ _ _ _ _ _ _ q58 q55 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                               have q61 := fun (q6 : Cash.L.D q17 3) => Cash.L.orClash _ _ _ _ q25 q54 (Cash.L.negD _ _ _ q59 q6)
                                                               have q62 := @Cash.L.unpackD ℝ q7 q17 Cash.Proof.Kind.eq (Cash.L.refute _ _ q61)
                                                               have q63 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (log t.a)) q55
                                                               let q64 := Cash.Proof.pre (log t.a⁻¹) 1 Cash.Proof.eps
                                                               have q65 := @Cash.Proof.cLeaf ℝ q7 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q66 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (log t.a⁻¹)) q65
                                                               let q67 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
                                                               have q68 := @Cash.Proof.ajs ℝ q7 q67 (Cash.Proof.leaf ⟨0, 1, 0⟩ q64)
                                                               have q69 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q63 q66 q68) (And.right (And.right (Cash.L.Rules.inv t.a)))
                                                               have q70 := @Cash.Proof.cLeaf ℝ q7 q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q71 := Cash.Proof.both _ _ _ _ _ _ _ q70 q20 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                               let q72 := Cash.Proof.leaf ⟨1, 0, 0⟩ q64
                                                               have q73 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q72 q16) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q71 (Cash.L.packD _ _ q69))
                                                               have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q64) rfl
                                                               have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q15) rfl
                                                               have q76 := Cash.Proof.mulL _ _ _ _ _ _ q74 q75 (@Cash.Proof.aj ℝ _ _ q67)
                                                               let q78 := Cash.Proof.pre t.a⁻¹ 1 Cash.Proof.eps
                                                               let q79 := Cash.Proof.pre q2 1 (Cash.Proof.pre q3 1 (Cash.Proof.pre t.a 1 q78))
                                                               let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q79
                                                               let q81 := Cash.Proof.pre (Cash.L.Lg q80) 1 Cash.Proof.eps
                                                               let q82 := Cash.Proof.leaf ⟨0, 1, 0⟩ q81
                                                               let q83 := Cash.Proof.node q22 (Cash.Proof.node q72 q82)
                                                               have q84 := Cash.Proof.preL t.a _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q78)
                                                               have q85 := Cash.Proof.preL q2 _ _ _ 1 (Cash.Proof.preL q3 _ _ _ 1 q84)
                                                               have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 rfl
                                                               have q87 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q13) (@Cash.L.linkGiven ℝ _ _ _ _ q72 (@Cash.Proof.invOther ℝ _ _ _ _ _
                                                                 (@Cash.Proof.normAtom ℝ q7 t.a) (@Cash.Proof.normAtom ℝ q7 t.a) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normAtom ℝ q7 (log t.a⁻¹)))
                                                                 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q80) q86 (@Cash.Proof.aj ℝ q7 q22 q72) (@Cash.Proof.both ℝ _ _ _ q22 q72 _ _ _ q57 (@Cash.Proof.left0 ℝ _ _ _ q72 _ _ q70
                                                                 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _))
                                                               have q90 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 t.a))
                                                               have q96 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q97 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 t.a) q96
                                                               have q98 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
                                                               have q99 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q97 q98
                                                               have q102 := fun (q95 : t.a ≤ 0) => have q100 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q99 q95 :); have q101 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q100)
                                                                 (Cash.L.negD _ _ 1 q96 (Cash.L.packD _ _ q30)) :); (Cash.L.botD _ q101 :)
                                                               have q103 := fun (q89 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q78) 6) => have q94 := (fun (q91 : 0 < t.a⁻¹) => have q92 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                                                 (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z))
                                                                 (@Cash.Proof.azr ℝ _ _)) q91 :); have q93 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q92) q89 :); (Cash.L.botD _ q93 :) :); (Or.elim (And.left q90) q94 q102 :)
                                                               have q105 := fun (q88 : Cash.L.D q80 6) => Cash.L.Product.conflict _ _ _ q86 _ _ _ (Cash.L.refute _ _ q53) (Cash.L.refute _ _ q103) q88 rfl
                                                               have q106 := @Cash.L.weaken ℝ _ q80 1 3 rfl (Cash.L.refute _ _ q105)
                                                               have q107 := @Cash.Proof.cLeaf ℝ q7 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q108 := @Cash.Proof.cLeaf ℝ q7 q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q109 := @Cash.Proof.both ℝ _ q72 q82 (Cash.Proof.leaf ⟨0, 1, 0⟩ q64) (Cash.Proof.leaf ⟨1, 0, 0⟩ q81) Cash.Proof.z Cash.Proof.z Cash.Proof.z q65 q108
                                                                 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                               have q110 := Cash.Proof.both _ _ _ _ _ _ _ q107 q109 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                               have q112 := fun (q77 : Cash.L.D q83 3) => Cash.L.orClash _ _ _ _ q87 q106 (Cash.L.negD _ _ _ q110 q77)
                                                               have q113 := @Cash.L.unpackD ℝ q7 q83 Cash.Proof.Kind.eq (Cash.L.refute _ _ q112)
                                                               have q114 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q64) q67 q72 Cash.Proof.z q67 q70 (@Cash.Proof.azl ℝ q7 q67)
                                                               have q115 := Cash.Proof.right0 _ _ _ _ _ q114 (@Cash.Proof.aj ℝ q7 q67 q82)
                                                               have q116 := @Cash.Proof.aj ℝ q7 q22 (Cash.Proof.node q67 q82)
                                                               have q117 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q73 q76) q113 (Cash.Proof.right1 _ _ _ _ _ q115 q116)
                                                               have q118 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q62 q117 (@Cash.Proof.both ℝ _ _ q16 q22 _ q11 q82 _ (@Cash.Proof.left1 ℝ _ q11 _ q22 _ q11 q57
                                                                 (@Cash.Proof.azr ℝ _ q11)) (@Cash.Proof.right0 ℝ _ q67 q82 q16 _ q82 q55 (@Cash.Proof.azl ℝ _ q82)) (@Cash.Proof.aj ℝ _ q11 q82))
                                                               let q121 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                                               have q123 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 t.a) (@Cash.Proof.normMul ℝ _ q2 q3 _ _ q9 (@Cash.Proof.normAtom ℝ q7 q2)
                                                                 (@Cash.Proof.normAtom ℝ _ q3) q33) q19
                                                               have q124 := Cash.Proof.normMul _ _ _ _ _ q123 (@Cash.Proof.normAtom ℝ q7 (t.a⁻¹)) q86
                                                               have q125 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q126 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ q2 q3 _ _ q9 (@Cash.Proof.normAtom ℝ q7 q2) (@Cash.Proof.normAtom ℝ _ q3) q33) q125
                                                               have q127 := @Cash.Proof.normSub ℝ _ q5 q4 q80 q121 (Cash.Proof.node q80 q121) (Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) q124) q126 (@Cash.Proof.aj ℝ q7 q80 q121)
                                                               have q128 := fun (q122 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q5) => Cash.Proof.certify _ _ _ _ q127 q122
                                                               have q130 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) (@Cash.Proof.normAtom ℝ q7 q3) q33
                                                               have q131 := @Cash.Proof.cLeaf ℝ q7 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q132 := @Cash.Proof.normNeg ℝ _ q5 q80 (Cash.Proof.leaf ⟨0, 1, 0⟩ q79) (Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) q124) q131
                                                               have q133 := @Cash.Proof.ajs ℝ q7 q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q79)
                                                               have q135 := fun (q129 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q4) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q130 q132 q133) q129
                                                               have q141 := fun (q1 : ¬q4 = q5) => have q137 := (fun (q120 : Cash.L.D (Cash.Proof.node q80 q121) 4) => Cash.L.orClash _ _ _ _ (Or.imp q128 q135 (Cash.Proof.neCases _ _ _ q1))
                                                                 (@Cash.L.weaken ℝ _ _ 4 6 rfl q120) (@Cash.L.negD ℝ _ _ _ 5 (@Cash.Proof.both ℝ _ q80 q121 _ q9 _ _ _ q131 (@Cash.Proof.cLeaf ℝ _ q8 _ _ rfl)
                                                                 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.L.weaken ℝ _ _ 4 5 rfl q120)) :); have q139 := (fun (q119 : Cash.L.D (Cash.Proof.node q11 q82) 4) =>
                                                                 Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q80) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q9) (@Cash.Proof.left1 ℝ _ q80 _ q9 _ q80
                                                                 (@Cash.Proof.cLeaf ℝ _ q8 _ _ rfl) (@Cash.Proof.azr ℝ _ q80)) (@Cash.Proof.left0 ℝ _ _ _ q11 _ _ q21 (@Cash.Proof.azl ℝ _ _)) _ _ _ 4 (Cash.L.refute _ _ q105)
                                                                 (Cash.L.refute _ _ q51) (Cash.L.refute _ _ q137) (@Cash.L.negD ℝ _ _ _ 4 (@Cash.Proof.both ℝ _ q11 q82 _ _ _ _ _ q56 q108 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) q119) rfl :);
                                                                 have q140 := (Cash.L.intersect _ 4 _ (Cash.L.packD _ Cash.Proof.Kind.eq q118) (Cash.L.refute _ _ q139) :); (Cash.L.botD _ q140 :)
                                                               exact Classical.byContradiction q141)]
  have a : 0 < t.a := by (set_option backward.isDefEq.respectTransparency false in
                          let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                          have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          let q4 := Cash.Proof.pre t.a 1 Cash.Proof.eps
                          have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                          have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t.a) q3 q5
                          have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (And.left (span t))
                          have q8 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q9 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 t.a) q9
                          have q11 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                          have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q10 q11
                          have q15 := fun (q1 : ¬0 < t.a) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (Cash.Proof.negLT _ _ _ q1) :); have q14 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q7) (Cash.L.negD _ _ 5 q8
                            (Cash.L.packD _ _ q13)) :); (Cash.L.botD _ q14 :)
                          exact Classical.byContradiction q15)
  have q : 0 < t.q := by (set_option backward.isDefEq.respectTransparency false in
                          let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                          have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          let q4 := Cash.Proof.pre (q t) 1 Cash.Proof.eps
                          have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                          have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (q t)) q3 q5
                          have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (And.left (rate t))
                          have q8 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q9 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (q t)) q9
                          have q11 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                          have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q10 q11
                          have q15 := fun (q1 : ¬0 < q t) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (Cash.Proof.negLT _ _ _ q1) :); have q14 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q7) (Cash.L.negD _ _ 5 q8
                            (Cash.L.packD _ _ q13)) :); (Cash.L.botD _ q14 :)
                          exact Classical.byContradiction q15)
  have l : 0 < (t.L:ℝ) := by (set_option backward.isDefEq.respectTransparency false in
                              let qq3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                              let qq4 : ℝ := Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps
                              let qq5 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq4
                              have qq6 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have qq7 := Cash.Proof.left0 _ _ _ _ _ qq6 (@Cash.Proof.azl ℝ qq3 qq5)
                              have qq8 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl)
                              have qq9 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have qq10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq3) qq9
                              have qq11 := @Cash.Proof.ajs ℝ qq3 qq5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                              have qq12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Nat.cast t.m)) qq10 qq11
                              have qq13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq12 (And.left (mL t))
                              have qq14 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have qq15 := Cash.Proof.both _ _ _ _ _ _ _ qq6 qq14 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                              have qq16 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have qq17 := Cash.Proof.both _ _ _ _ _ _ _ qq9 qq16 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                              have qq18 := Cash.L.negD _ _ 6 qq17 (Cash.L.negD _ _ 5 qq15 (Cash.L.packD _ _ qq13))
                              have qq20 := fun (qq2 : Cash.L.D qq5 (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq5) (@Cash.L.linkOne ℝ qq3 Cash.L.Rules.realLaw) qq7
                                (@Cash.Proof.azr ℝ _ _) _ 1 5 _ qq2 qq8 qq18 (@Cash.L.topD ℝ _ _) rfl
                              have qq21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ qq3 t.L)
                              let qq22 : ℝ := Cash.Proof.pre (Nat.cast t.L) 1 Cash.Proof.eps
                              have qq23 := @Cash.Proof.cLeaf ℝ qq3 qq22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have qq24 := @Cash.Proof.cLeaf ℝ qq3 qq22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have qq25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Nat.cast t.L)) qq24
                              have qq26 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq22)
                              have qq27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq3) qq25 qq26
                              have qq30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Nat.cast t.L)) (@Cash.Proof.normNeg ℝ _ _ qq5 _ (@Cash.Proof.normAtom ℝ qq3
                                (Nat.cast t.m)) qq14) (@Cash.Proof.ajs ℝ _ _ _)) (Lm t)
                              have qq31 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ qq5 _ _ _ _ qq16 qq24 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) (Cash.L.packD _ _ qq30)
                              let qq32 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq22
                              have qq33 := @Cash.Proof.left1 ℝ _ qq5 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq22) qq32 Cash.Proof.z qq5 qq23 (@Cash.Proof.azr ℝ qq3 qq5)
                              let qq34 := Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps
                              have qq35 := @Cash.Proof.cLeaf ℝ qq3 qq34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              let qq36 := Cash.Proof.pre (Cash.L.Lg qq5) 1 Cash.Proof.eps
                              let qq37 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq36
                              have qq38 := Cash.Proof.left0 _ _ _ _ _ qq35 (@Cash.Proof.azl ℝ qq3 qq37)
                              have qq39 := @Cash.Proof.cLeaf ℝ qq3 qq34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have qq40 := @Cash.Proof.cLeaf ℝ qq3 qq36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              let qq41 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq34
                              let qq42 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq36
                              have qq43 := @Cash.Proof.both ℝ _ qq41 qq42 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq34) qq37 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq39 qq40 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                              have qq44 := Cash.L.negD _ _ _ qq43 (@Cash.L.topD ℝ qq3 (Cash.Proof.node qq41 qq42))
                              have qq46 := fun (qq1 : @Not (@LT.lt ℝ _ 0 (Nat.cast t.L))) => have qq28 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq27 (Cash.Proof.negLT _ _ _ qq1) :); have qq29 := (Cash.L.intersect _ 5 6
                                (Cash.L.packD _ _ qq21) (Cash.L.negD _ _ 5 qq23 (Cash.L.packD _ _ qq28)) :);
                                (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq5) (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq32) qq33 qq38 _ _ 6 7 (Cash.L.refute _ _ qq20) qq29 qq31 qq44
                                   (@Eq.refl Bool true) :)
                              exact Classical.byContradiction qq46)
  field_simp; ring

set_option maxHeartbeats 4000000 in
theorem pricing :
    (t.L/t.q) * t.p = t.L^2 / (t.m:ℝ) := by
  rw [q_eq]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast t.L
   let q3 : ℝ := Nat.cast t.m
   let q4 := q3 / q2 * p t
   let q5 := q2 / q4 * p t
   let q6 := q2 ^ 2 / q3
   let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q9 := q2⁻¹
   let q10 := Cash.Proof.pre q9 1 Cash.Proof.eps
   let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 q10)
   let q12 := Cash.Proof.pre (Cash.L.Lg q11) 1 Cash.Proof.eps
   let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   let q14 := Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps
   let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   let q16 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
   let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
   let q18 := Cash.Proof.node q13 (Cash.Proof.node q15 q17)
   have q19 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q3) (@Cash.Proof.normAtom ℝ q8 (log q3))
   have q20 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q2 q2 _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ _ q9)) (@Cash.Proof.normAtom ℝ q8 (log q2⁻¹))
   have q21 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q10)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
   let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
   let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   have q25 := @Cash.Proof.cLeaf ℝ q8 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q26 := @Cash.Proof.cLeaf ℝ q8 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q27 := Cash.Proof.both _ _ _ _ _ _ _ q25 q26 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q28 := @Cash.Proof.left1 ℝ _ q13 (Cash.Proof.node q15 q17) (Cash.Proof.node q24 q23) Cash.Proof.z q13 q27 (@Cash.Proof.azr ℝ q8 q13)
   have q29 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q19 q20 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q11) q22 (@Cash.Proof.ajs ℝ q8 q23 q24) q28
   let q32 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q33 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 0⟩) rfl)
   have q34 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q35 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q8) q34
   have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q3) q35 (@Cash.Proof.ajs ℝ _ _ _)
   have q37 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q36 (And.left (mL t))
   have q38 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q39 := @Cash.Proof.cLeaf ℝ q8 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q40 := Cash.Proof.both _ _ _ _ _ _ _ q38 q39 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q41 := @Cash.Proof.cLeaf ℝ q8 q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q42 := Cash.Proof.both _ _ _ _ _ _ _ q34 q41 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q43 := Cash.L.negD _ _ 6 q42 (Cash.L.negD _ _ 5 q40 (Cash.L.packD _ _ q37))
   have q45 := fun (q31 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q32) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q19 (@Cash.L.linkOne ℝ q8 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ q8 q23) _ 1 5 _ q31 q33 q43 (@Cash.L.topD ℝ q8 q23) rfl
   have q47 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 q2))
   let q53 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q54 := @Cash.Proof.cLeaf ℝ q8 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q55 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) q54
   have q56 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q53)
   have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q55 q56
   have q60 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 q3 _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) (@Cash.Proof.normNeg ℝ _ q3 _ _ (@Cash.Proof.normAtom ℝ q8 q3) q39) (@Cash.Proof.ajs ℝ _ _ _)) (Lm t)
   have q61 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q41 q54 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (Cash.L.packD _ _ q60)
   have q62 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) (@Cash.Proof.normAtom ℝ q8 (log q2))
   have q63 := @Cash.Proof.cLeaf ℝ q8 q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q64 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q32)
   let q65 := Cash.Proof.pre (log q2) 1 Cash.Proof.eps
   have q66 := @Cash.Proof.cLeaf ℝ q8 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q65
   have q68 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q65) q23 q67 Cash.Proof.z q23 q66 (@Cash.Proof.azl ℝ q8 q23)
   have q69 := @Cash.Proof.cLeaf ℝ q8 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q70 := Cash.Proof.both _ _ _ _ _ _ _ q69 q26 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q71 := Cash.L.negD _ _ _ q70 (@Cash.L.topD ℝ q8 (Cash.Proof.node q67 q17))
   have q73 := fun (q59 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q53) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q19 q62 (Cash.Proof.left1 _ _ _ _ _ q63 q64) q68 _ _ 6 7 (Cash.L.refute _ _ q45) q59 q61 q71 (@Eq.refl Bool true)
   have q75 := fun (q52 : q2 ≤ 0) => have q58 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q57 q52 :); have q74 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q58) (Cash.L.negD _ _ _ q54 (Cash.L.refute _ _ q73)) :); (Cash.L.botD _ q74 :)
   have q76 := fun (q46 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) 6) => have q51 := (fun (q48 : 0 < q9) => have q49 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q9 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q9)
     (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q48 :); have q50 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q49) q46 :); (Cash.L.botD _ q50 :) :);
     (Or.elim (And.left q47) q51 q75 :)
   have q78 := fun (q30 : Cash.L.D q11 6) => Cash.L.Product.conflict _ _ _ q22 _ _ _ (Cash.L.refute _ _ q45) (Cash.L.refute _ _ q76) q30 rfl
   have q79 := @Cash.L.weaken ℝ _ q11 1 3 rfl (Cash.L.refute _ _ q78)
   have q80 := fun (q7 : Cash.L.D q18 3) => Cash.L.orClash _ _ _ _ q29 q79 q7
   have q81 := @Cash.L.unpackD ℝ q8 q18 Cash.Proof.Kind.eq (Cash.L.refute _ _ q80)
   let q83 := q3⁻¹
   let q84 := Cash.Proof.pre q83 1 Cash.Proof.eps
   let q85 := Cash.Proof.pre q2 2 q84
   let q86 := Cash.Proof.leaf ⟨1, 0, 0⟩ q85
   let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q86) 1 Cash.Proof.eps)
   let q88 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 2 Cash.Proof.eps)
   let q89 := Cash.Proof.pre (Cash.L.Lg q88) 1 Cash.Proof.eps
   let q90 := Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps
   let q91 := Cash.Proof.leaf ⟨0, 1, 0⟩ q90
   let q92 := Cash.Proof.node q87 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q89) q91)
   have q93 := Cash.Proof.preL q2 _ _ _ 2 (@Cash.Proof.epsL ℝ q8 q84)
   have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q93 rfl
   have q95 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q3 q3 _ _ (@Cash.Proof.normAtom ℝ q8 q3) (@Cash.Proof.normAtom ℝ q8 q3) (@Cash.Proof.normAtom ℝ _ q83)) (@Cash.Proof.normAtom ℝ q8 (log q3⁻¹))
   let q96 := Cash.Proof.leaf ⟨1, 0, 0⟩ q89
   let q97 := Cash.Proof.leaf ⟨1, 0, 0⟩ q90
   have q98 := @Cash.Proof.cLeaf ℝ q8 q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q99 := @Cash.Proof.cLeaf ℝ q8 q90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q100 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q89) q91 q96 q97 Cash.Proof.z Cash.Proof.z Cash.Proof.z q98 q99 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q101 := Cash.Proof.left1 _ _ _ _ _ q100 (@Cash.Proof.azr ℝ q8 q87)
   have q102 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q88) q95 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q86) q94 (@Cash.Proof.aj ℝ q8 q96 q97) q101
   have q105 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 rfl
   have q108 := fun (q104 : Cash.L.D q88 6) => Cash.L.Product.conflict _ _ _ q106 _ _ _ (Cash.L.refute _ _ q73) (Cash.L.refute _ _ q73) q104 rfl
   have q110 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 q3))
   have q118 := fun (q115 : q3 ≤ 0) => have q116 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q3 _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.normNeg ℝ _ q3 _ _ (@Cash.Proof.normAtom ℝ q8 q3) q39)
     (@Cash.Proof.azl ℝ _ _)) q115 :); have q117 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q116) (@Cash.L.negD ℝ _ _ _ 1 q39 (Cash.L.refute _ _ q45)) :); (Cash.L.botD _ q117 :)
   have q119 := fun (q109 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q84) 6) => have q114 := (fun (q111 : 0 < q83) => have q112 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q83 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q83)
     (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q111 :); have q113 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q112) q109 :); (Cash.L.botD _ q113 :) :);
     (Or.elim (And.left q110) q114 q118 :)
   have q121 := fun (q103 : Cash.L.D q86 6) => Cash.L.Product.conflict _ _ _ q94 _ _ _ (Cash.L.refute _ _ q108) (Cash.L.refute _ _ q119) q103 rfl
   have q122 := @Cash.L.weaken ℝ _ q86 1 3 rfl (Cash.L.refute _ _ q121)
   have q123 := fun (q82 : Cash.L.D q92 3) => Cash.L.orClash _ _ _ _ q102 q122 q82
   have q124 := @Cash.L.unpackD ℝ q8 q92 Cash.Proof.Kind.eq (Cash.L.refute _ _ q123)
   have q125 := Cash.Proof.hadd _ _ _ _ _ q81 q124 (@Cash.Proof.left0 ℝ _ q13 _ q92 _ _ (@Cash.Proof.right0 ℝ _ q87 _ q13 _ _ (@Cash.Proof.aj ℝ _ q13 q87) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   let q127 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (p t) 1 Cash.Proof.eps)
   let q128 := Cash.Proof.pre (Cash.L.Lg q127) 1 Cash.Proof.eps
   let q129 := Cash.Proof.leaf ⟨1, 0, 0⟩ q128
   let q130 := Cash.Proof.pre (log q4) 1 Cash.Proof.eps
   let q131 := Cash.Proof.leaf ⟨0, 1, 0⟩ q130
   let q132 := Cash.Proof.node (Cash.Proof.node q13 q129) q131
   have q133 := Eq.trans (@Cash.Rules.div_rule ℝ q8 q3 q2) (@Cash.Proof.normMul ℝ _ q3 q9 _ _ q11 (@Cash.Proof.normAtom ℝ q8 q3) (@Cash.Proof.normAtom ℝ _ q9) q22)
   have q134 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre (p t) 1 Cash.Proof.eps)
   have q135 := Cash.Proof.preL q3 _ _ _ 1 (Cash.Proof.preL q9 _ _ _ 1 q134)
   have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q135 (@Eq.refl Bool true)
   have q137 := Cash.Proof.normMul _ _ _ _ _ q133 (@Cash.Proof.normAtom ℝ q8 (p t)) q136
   have q138 := Cash.L.linkGiven _ _ _ q137 (@Cash.Proof.normAtom ℝ _ _)
   have q139 := @Cash.Proof.cLeaf ℝ q8 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q140 := @Cash.Proof.cLeaf ℝ q8 q128 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q141 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
   let q142 := Cash.Proof.leaf ⟨0, 1, 0⟩ q128
   have q143 := @Cash.Proof.both ℝ _ q141 q142 q13 q129 Cash.Proof.z Cash.Proof.z Cash.Proof.z q139 q140 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   let q144 := Cash.Proof.leaf ⟨1, 0, 0⟩ q130
   have q145 := Cash.Proof.left0 _ _ _ _ _ q143 (@Cash.Proof.azl ℝ q8 q144)
   have q146 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q11) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q127) q138 q136 (@Cash.Proof.aj ℝ q8 q13 q129) q145
   let q148 := Cash.Proof.pre q3 1 (Cash.Proof.pre q9 1 (Cash.Proof.pre (p t) 1 Cash.Proof.eps))
   let q149 := Cash.Proof.leaf ⟨1, 0, 0⟩ q148
   have q150 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q151 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (p t)) q150 (@Cash.Proof.azr ℝ q8 q127)
   have q152 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q151 (And.left (price t))
   have q154 := fun (q147 : Cash.L.D q149 6) => Cash.L.Product.conflict _ _ _ q136 _ 1 _ (Cash.L.refute _ _ q78) (Cash.L.packD _ _ q152) q147 rfl
   have q155 := @Cash.L.weaken ℝ _ q149 1 3 rfl (Cash.L.refute _ _ q154)
   have q156 := @Cash.Proof.cLeaf ℝ q8 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q157 := @Cash.Proof.cLeaf ℝ q8 q128 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q158 := @Cash.Proof.both ℝ _ q13 q129 q141 q142 Cash.Proof.z Cash.Proof.z Cash.Proof.z q156 q157 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q159 := @Cash.Proof.cLeaf ℝ q8 q130 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q160 := @Cash.Proof.both ℝ _ (Cash.Proof.node q13 q129) q131 (Cash.Proof.node q141 q142) q144 Cash.Proof.z Cash.Proof.z Cash.Proof.z q158 q159 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q162 := fun (q126 : Cash.L.D q132 3) => Cash.L.orClash _ _ _ _ q146 q155 (Cash.L.negD _ _ _ q160 q126)
   have q163 := @Cash.L.unpackD ℝ q8 q132 Cash.Proof.Kind.eq (Cash.L.refute _ _ q162)
   have q164 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q130) rfl
   have q165 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q12) (@Eq.refl Bool true)
   have q166 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q128) (@Eq.refl Bool true)
   have q167 := @Cash.Proof.mulL ℝ _ q13 q129 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q141 q142 (Cash.Proof.node q141 q142) q165 q166 (@Cash.Proof.aj ℝ q8 q141 q142)
   have q168 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q141 q142) q144
   have q169 := Cash.Proof.heqMul _ _ _ q163 (Cash.Proof.mulL _ _ _ _ _ _ q167 q164 q168)
   have q170 := @Cash.Proof.aLeaf ℝ q8 q65 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q171 := @Cash.Proof.cLeaf ℝ q8 q65 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q172 := @Cash.Proof.left1 ℝ _ q96 (Cash.Proof.leaf ⟨0, 2, 0⟩ q65) (Cash.Proof.leaf ⟨2, 0, 0⟩ q65) Cash.Proof.z q96 q171 (@Cash.Proof.azr ℝ q8 q96)
   have q173 := Cash.L.sqLinked _ _ _ _ _ _ q62 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q88) q106 q170 q172
   have q174 := Cash.Proof.both _ _ _ _ _ _ _ q99 q26 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q175 := @Cash.Proof.cLeaf ℝ q8 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q176 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log q3)) q175
   have q177 := @Cash.Proof.cLeaf ℝ q8 q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q178 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log q3⁻¹)) q177
   have q179 := @Cash.Proof.normSub ℝ _ (-log q3) (log q3⁻¹) q17 q91 (Cash.Proof.node q91 q17) q176 q178 (@Cash.Proof.ajs ℝ q8 q17 q91)
   have q180 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q179 (And.right (And.right (Cash.L.Rules.inv q3)))
   have q181 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q97 q23) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q174 (Cash.L.packD _ _ q180))
   have q182 := Cash.Proof.hadd _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q173)) q181 (@Cash.Proof.both ℝ _ q96 _ q97 q23 _ _ _ (@Cash.Proof.aj ℝ q8 q96 q97) (@Cash.Proof.aj ℝ _ _ q23) (@Cash.Proof.aj ℝ _ _ _))
   have q183 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q169 q182 (@Cash.Proof.both ℝ _ _ q144 _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q141 q142 _ _ _ (@Cash.Proof.aj ℝ _ q142 _) (@Cash.Proof.aj ℝ _ q141 _))
     (@Cash.Proof.right0 ℝ _ _ q23 q144 _ _ (@Cash.Proof.aj ℝ _ q144 _) (@Cash.Proof.aj ℝ _ _ q23)) (@Cash.Proof.aj ℝ _ _ _))
   have q184 := Cash.Proof.left0 _ _ _ _ _ q156 (@Cash.Proof.azl ℝ q8 q87)
   have q185 := @Cash.Proof.right1 ℝ _ q142 (Cash.Proof.node q96 q97) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q89) q91) Cash.Proof.z q142 q100 (@Cash.Proof.azr ℝ q8 q142)
   have q186 := Cash.Proof.both _ _ _ _ _ _ _ q184 q185 (@Cash.Proof.aj ℝ q8 q87 q142)
   have q187 := @Cash.Proof.left1 ℝ _ q15 q17 q23 Cash.Proof.z q15 q26 (@Cash.Proof.azr ℝ q8 q15)
   let q188 := Cash.Proof.node q144 (Cash.Proof.leaf ⟨0, 2, 0⟩ q65)
   have q189 := Cash.Proof.right1 _ _ _ _ _ q187 (@Cash.Proof.aj ℝ q8 q188 q15)
   have q190 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q87 q142) (Cash.Proof.node q188 q15)
   have q191 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q125 q183 (Cash.Proof.both _ _ _ _ _ _ _ q186 q189 q190)
   have q192 := @Cash.Proof.cLeaf ℝ q8 q130 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q193 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q192
   let q194 := log q4⁻¹
   let q195 := Cash.Proof.pre q194 1 Cash.Proof.eps
   have q196 := @Cash.Proof.cLeaf ℝ q8 q195 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q197 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q194) q196
   let q198 := Cash.Proof.leaf ⟨0, 1, 0⟩ q195
   have q199 := Cash.Proof.normSub _ _ _ _ _ q193 q197 (@Cash.Proof.ajs ℝ q8 q131 q198)
   have q200 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q199 (And.right (And.right (Cash.L.Rules.inv q4)))
   have q201 := @Cash.Proof.cLeaf ℝ q8 q195 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q202 := Cash.Proof.leaf ⟨1, 0, 0⟩ q195
   have q203 := @Cash.Proof.both ℝ _ q198 q131 q202 q144 Cash.Proof.z Cash.Proof.z Cash.Proof.z q201 q159 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q204 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q202 q144) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q203 (Cash.L.packD _ _ q200))
   have q205 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q195) (@Eq.refl Bool true)
   have q206 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q130) rfl
   have q207 := @Cash.Proof.mulL ℝ _ q202 q144 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q198 q131 (Cash.Proof.node q198 q131) q205 q206 (@Cash.Proof.aj ℝ q8 q198 q131)
   let q209 := q4⁻¹
   let q210 := Cash.Proof.pre q209 1 Cash.Proof.eps
   let q211 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q210)
   let q212 := Cash.Proof.pre (Cash.L.Lg q211) 1 Cash.Proof.eps
   let q213 := Cash.Proof.node q202 (Cash.Proof.node q67 (Cash.Proof.leaf ⟨0, 1, 0⟩ q212))
   have q214 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q62 (@Cash.L.linkGiven ℝ _ _ _ _ q202 (@Cash.Proof.invOther ℝ _ q4 q4 q149 _ q137 q137 (@Cash.Proof.normAtom ℝ _ q209)) (@Cash.Proof.normAtom ℝ q8 q194))
     (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q211) (@Cash.Proof.mLeaf ℝ _ q53 q210 _ _ _ _ (@Cash.Proof.preL ℝ _ q2 _ q210 q210 1 (@Cash.Proof.epsL ℝ _ q210)) (@Eq.refl Bool true)) (@Cash.Proof.ajs ℝ q8 q67 q202)
     (@Cash.Proof.both ℝ _ q198 _ q202 q67 _ _ _ q201 (@Cash.Proof.left0 ℝ _ _ _ q67 _ _ q66 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _))
   have q217 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 q4))
   have q223 := @Cash.Proof.cLeaf ℝ q8 q148 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q224 := @Cash.Proof.normNeg ℝ _ q4 q149 (Cash.Proof.leaf ⟨0, 1, 0⟩ q148) q137 q223
   have q225 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q148)
   have q226 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q224 q225
   have q229 := fun (q222 : q4 ≤ 0) => have q227 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q226 q222 :); have q228 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q227) (@Cash.L.negD ℝ _ q149 _ 1 q223 (Cash.L.refute _ _ q154)) :);
     (Cash.L.botD _ q228 :)
   have q230 := fun (q216 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q210) 6) => have q221 := (fun (q218 : 0 < q209) => have q219 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q209 _ _ _ _
     (@Cash.Proof.normAtom ℝ _ q209) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q218 :); have q220 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q219) q216 :);
     (Cash.L.botD _ q220 :) :); (Or.elim (And.left q217) q221 q229 :)
   have q231 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q210)
   have q232 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q231 rfl
   have q234 := fun (q215 : Cash.L.D q211 6) => Cash.L.Product.conflict _ _ _ q232 _ _ _ (Cash.L.refute _ _ q73) (Cash.L.refute _ _ q230) q215 (@Eq.refl Bool true)
   have q235 := @Cash.L.weaken ℝ _ q211 1 3 rfl (Cash.L.refute _ _ q234)
   have q236 := @Cash.Proof.cLeaf ℝ q8 q212 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q237 := Cash.Proof.both _ _ _ _ _ _ _ q69 q236 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q238 := Cash.Proof.both _ _ _ _ _ _ _ q196 q237 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q240 := fun (q208 : Cash.L.D q213 3) => Cash.L.orClash _ _ _ _ q214 q235 (Cash.L.negD _ _ _ q238 q208)
   have q241 := @Cash.L.unpackD ℝ q8 q213 Cash.Proof.Kind.eq (Cash.L.refute _ _ q240)
   let q243 := Cash.Proof.pre q2 1 (Cash.Proof.pre (p t) 1 q210)
   let q244 := Cash.Proof.leaf ⟨1, 0, 0⟩ q243
   let q245 := Cash.Proof.pre (Cash.L.Lg q244) 1 Cash.Proof.eps
   let q246 := Cash.Proof.leaf ⟨0, 1, 0⟩ q245
   let q247 := Cash.Proof.node q129 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q212) q246)
   have q248 := Cash.Proof.preR (p t) _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q210)
   have q249 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q248) (@Eq.refl Bool true)
   have q250 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q211) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q127) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q244) q249 (@Cash.Proof.ajs ℝ _ _ q129)
     (@Cash.Proof.both ℝ _ q142 _ q129 _ _ _ _ q140 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q236 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _))
   have q253 := fun (q251 : Cash.L.D q244 6) => Cash.L.Product.conflict _ _ _ q249 _ 1 _ (Cash.L.refute _ _ q234) (Cash.L.packD _ _ q152) q251 rfl
   have q254 := @Cash.L.weaken ℝ _ q244 1 3 rfl (Cash.L.refute _ _ q253)
   have q255 := @Cash.Proof.cLeaf ℝ q8 q212 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q256 := @Cash.Proof.cLeaf ℝ q8 q245 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q257 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q212) q246 (Cash.Proof.leaf ⟨0, 1, 0⟩ q212) (Cash.Proof.leaf ⟨1, 0, 0⟩ q245) Cash.Proof.z Cash.Proof.z Cash.Proof.z q255 q256 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q258 := Cash.Proof.both _ _ _ _ _ _ _ q157 q257 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q260 := fun (q242 : Cash.L.D q247 3) => Cash.L.orClash _ _ _ _ q250 q254 (Cash.L.negD _ _ _ q258 q242)
   have q261 := @Cash.L.unpackD ℝ q8 q247 Cash.Proof.Kind.eq (Cash.L.refute _ _ q260)
   have q262 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q202 q129) (@Cash.Proof.left1 ℝ _ q67 _ _ q246 _ (@Cash.Proof.right0 ℝ _ _ q246 _ _ q246 q236 (@Cash.Proof.azl ℝ _ q246)) (@Cash.Proof.aj ℝ _ q67 q246))
     (@Cash.Proof.aj ℝ _ _ _)
   have q263 := @Cash.Proof.cLeaf ℝ q8 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q264 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log q2⁻¹)) q263
   have q265 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log q2)) q69
   have q266 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q65) q15
   have q267 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q265 q264 q266) (And.right (And.right (Cash.L.Rules.inv q2)))
   have q268 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ q15 q67 q24 _ _ _ q66 q25 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (Cash.L.packD _ _ q267)
   have q269 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q67 q24) Cash.Proof.Kind.eq q268
   have q270 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ (Cash.Proof.hadd _ _ _ _ _ q241 q261 q262) q269 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q67 q246 q67 q24 _ _ _ q170 (@Cash.Proof.aj ℝ _ q246 q24)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q271 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q204 q207) q270 (@Cash.Proof.both ℝ _ q198 q131 _ _ q129 _ _ (@Cash.Proof.right0 ℝ _ q202 q129 q198 _ q129 q201 (@Cash.Proof.azl ℝ _ q129))
     (@Cash.Proof.right0 ℝ _ _ _ q131 _ _ (@Cash.Proof.aj ℝ _ q131 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q129 _))
   have q272 := Cash.Proof.left1 _ _ _ _ _ q140 (@Cash.Proof.azr ℝ q8 q87)
   have q273 := Cash.Proof.both _ _ _ _ _ _ _ q272 (@Cash.Proof.both ℝ _ q188 q15 _ _ _ q246 q246 (@Cash.Proof.both ℝ _ q144 _ q131 _ _ _ _ q192 q171 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.right1 ℝ _ q246 q24 q15 _ q246 q25
     (@Cash.Proof.azr ℝ _ q246)) (@Cash.Proof.azl ℝ _ q246)) (@Cash.Proof.aj ℝ q8 q87 q246)
   have q274 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q191 q271 q273
   let q277 := Cash.Proof.node q86 (Cash.Proof.leaf ⟨0, 1, 0⟩ q243)
   have q279 := Eq.trans (@Cash.Rules.div_rule ℝ q8 (q2 ^ 2 :) q3) (@Cash.Proof.normMul ℝ _ _ q83 q88 _ q86 (@Cash.Proof.powDouble ℝ _ q2 1 _ q88 (@Cash.Proof.normPowOne ℝ _ q2 _ (@Cash.Proof.normAtom ℝ q8 q2)) q106)
     (@Cash.Proof.normAtom ℝ _ q83) q94)
   have q280 := Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ q211 (@Cash.Rules.div_rule ℝ _ q2 q4) (@Cash.Proof.normMul ℝ _ q2 q209 _ _ q211 (@Cash.Proof.normAtom ℝ q8 q2) (@Cash.Proof.normAtom ℝ _ q209) q232)) (@Cash.Proof.normAtom ℝ q8
     (p t)) q249
   have q281 := @Cash.Proof.cLeaf ℝ q8 q243 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q282 := Cash.Proof.normSub _ _ _ _ _ q279 (Cash.Proof.normNeg _ _ _ q280 q281) (@Cash.Proof.aj ℝ _ q86 _)
   have q283 := fun (q278 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q6) => Cash.Proof.certify _ _ _ _ q282 q278
   have q285 := @Cash.Proof.cLeaf ℝ q8 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q286 := @Cash.Proof.normNeg ℝ _ q6 q86 (Cash.Proof.leaf ⟨0, 1, 0⟩ q85) q279 q285
   have q287 := @Cash.Proof.ajs ℝ q8 q244 (Cash.Proof.leaf ⟨0, 1, 0⟩ q85)
   have q289 := fun (q284 : Cash.Proof.cmp Cash.Proof.Kind.gt q6 q5) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q280 q286 q287) q284
   have q290 := @Cash.Proof.cLeaf ℝ q8 q243 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q291 := Cash.Proof.both _ _ _ _ _ _ _ q285 q290 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q295 := Cash.Proof.left1 _ _ _ _ _ q290 (@Cash.Proof.azr ℝ q8 q86)
   have q296 := Cash.Proof.left1 _ _ _ _ _ q256 (@Cash.Proof.azr ℝ q8 q87)
   have q300 := fun (q1 : ¬q5 = q6) => have q294 := (fun (q276 : Cash.L.D q277 4) => have q292 := (Cash.L.negD _ _ _ q291 (@Cash.L.weaken ℝ _ q277 4 5 rfl q276) :); (Cash.L.orClash _ _ _ _ (Or.imp q283 q289 (Cash.Proof.neCases _ _ _ q1))
     (@Cash.L.weaken ℝ _ q277 4 6 rfl q276) q292 :) :); have q298 := (fun (q275 : Cash.L.D (Cash.Proof.node q87 q246) 4) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q86)
     (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q244) q295 q296 _ _ _ _ (Cash.L.refute _ _ q121) (Cash.L.refute _ _ q253) (Cash.L.refute _ _ q294) q275 (@Eq.refl Bool true) :); have q299 := (Cash.L.intersect _ 4 _
     (Cash.L.packD _ Cash.Proof.Kind.eq q274) (Cash.L.refute _ _ q298) :); (Cash.L.botD _ q299 :)
   exact Classical.byContradiction q300)

set_option maxHeartbeats 4000000 in
theorem pay {D g w ℓ : ℝ} (d : 1 ≤ D) (h : 1 ≤ g)
    (l : 0 < ℓ) (r : ℓ ≤ 1) (b : ℓ ≤ 16*t.high.ell)
    (dy : t.L^2 ≤ (t.m:ℝ)^2 * discFactor t.m)
    (e : t.e x ≤ (w+12*g+1)/t.L)
    (c : t.cost x ≤ t.p * (rdLog K/2) + D * (t.p * log (3/t.p) + (8*g)^6/t.L)) :
    x.h ≤ t.m * t.high.mu * load K (paint D) ℓ t.m w g := by
  rw [high_ell] at b
  have ep : ℓ ≤ 32*t.p := by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                              have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                              have q7 := fun (q1 : ¬ℓ ≤ 32 * p t) => have q4 : ((Band.ell t.b) : ℝ) ≤ (2 * p t) := ((And.right (And.right (And.right (price t)))) :); have q5 : ((32 * p t) : ℝ) < ℓ := ((not_le.mp q1) :);
                                (lt_irrefl _ (by linear_combination q4 + (1 / 16) * q5 + (1 / 16) * b : (0 : ℝ) < 0) :)
                              exact Classical.byContradiction q7)
  have eq : ℓ ≤ 64*t.q := by rw [q_eq]; (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 62)
                                         let q3 : ℝ := Nat.cast t.m
                                         let q4 : ℝ := Nat.cast t.L
                                         let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                         let q7 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                         let q8 := Cash.Proof.leaf ⟨2, 0, 0⟩ q7
                                         let q9 := Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps
                                         let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                         let q11 := Cash.Proof.pre (log q4) 1 Cash.Proof.eps
                                         let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                                         let q13 := Cash.Proof.node q10 q12
                                         let q15 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                         let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                         have q18 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q19 := Cash.Proof.left0 _ _ _ _ _ q18 (@Cash.Proof.azl ℝ q6 q17)
                                         have q20 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl)
                                         have q21 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q6) q21
                                         have q23 := @Cash.Proof.ajs ℝ q6 q17 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                         have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q22 q23
                                         have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 (And.left (mL t))
                                         have q26 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q27 := Cash.Proof.both _ _ _ _ _ _ _ q18 q26 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q28 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q29 := Cash.Proof.both _ _ _ _ _ _ _ q21 q28 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q30 := Cash.L.negD _ _ 6 q29 (Cash.L.negD _ _ 5 q27 (Cash.L.packD _ _ q25))
                                         have q32 := fun (q16 : Cash.L.D q17 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q17) (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) q19
                                           (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q16 q20 q30 (@Cash.L.topD ℝ _ _) rfl
                                         have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q4 q3 _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ q3 q17 _ (@Cash.Proof.normAtom ℝ q6 q3) q26)
                                           (@Cash.Proof.aj ℝ _ _ _)) (And.left (And.right (mL t)))
                                         have q34 := @Cash.Proof.cLeaf ℝ q6 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q35 := Cash.Proof.both _ _ _ _ _ _ _ q34 q28 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q36 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ q6 (log q4))
                                         have q37 := @Cash.Proof.cLeaf ℝ q6 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q38 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) q17 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) Cash.Proof.z q17 q37 (@Cash.Proof.azl ℝ q6 q17)
                                         have q39 := @Cash.Proof.cLeaf ℝ q6 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         let q40 := Cash.Proof.pre (Cash.L.Lg q17) 1 Cash.Proof.eps
                                         let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
                                         have q42 := Cash.Proof.left1 _ _ _ _ _ q39 (@Cash.Proof.azr ℝ q6 q41)
                                         have q44 := fun (q14 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q17) q36 q38 q42 _ _ 6 _
                                           (Cash.L.refute _ _ q32) q14 (Cash.L.negD _ _ 5 q35 (Cash.L.packD _ _ q33)) (@Cash.L.topD ℝ q6 (Cash.Proof.node q41 q12)) (@Eq.refl Bool true)
                                         have q45 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q7) rfl
                                         have q46 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.normAtom ℝ q6 q3) q45
                                         have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q34
                                         have q48 := @Cash.Proof.ajs ℝ q6 q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
                                         have q49 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q46 q47 q48) (And.right (And.right (mL t)))
                                         have q50 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                         have q51 := Cash.Proof.both _ _ _ _ _ _ _ q37 q50 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q52 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q53 := Cash.Proof.both _ _ _ _ _ _ _ q34 q52 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q54 := Cash.L.negD _ _ 6 q53 (Cash.L.negD _ _ 5 q51 (Cash.L.packD _ _ q49))
                                         have q55 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) Cash.Proof.z q8 q37 (@Cash.Proof.azl ℝ q6 q8)
                                         let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                         have q57 := @Cash.Proof.left1 ℝ _ q10 q12 q56 Cash.Proof.z q10 q39 (@Cash.Proof.azr ℝ q6 q10)
                                         have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
                                         have q59 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q58 (@Cash.L.topD ℝ q6 q17)
                                         have q61 := fun (q5 : Cash.L.D q13 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q8) q36 q55 q57 _ _ 5 _ q59 (Cash.L.refute _ _ q44) q54 q5
                                           (@Eq.refl Bool true)
                                         have q62 := @Cash.L.unpackD ℝ q6 q13 Cash.Proof.Kind.ge (Cash.L.refute _ _ q61)
                                         let q64 := Cash.Proof.pre ℓ 1 Cash.Proof.eps
                                         let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ q64
                                         let q66 := Cash.Proof.pre (Cash.L.Lg q65) 1 Cash.Proof.eps
                                         let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
                                         let q68 := q4⁻¹
                                         let q69 := Cash.Proof.pre (p t) 1 Cash.Proof.eps
                                         let q70 := Cash.Proof.pre q3 1 (Cash.Proof.pre q68 1 q69)
                                         let q71 := Cash.Proof.leaf ⟨64, 0, 0⟩ q70
                                         let q72 := Cash.Proof.pre (Cash.L.Lg q71) 1 Cash.Proof.eps
                                         let q73 := Cash.Proof.node q67 (Cash.Proof.leaf ⟨0, 1, 0⟩ q72)
                                         have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q70) rfl
                                         let q76 := Cash.Proof.leaf ⟨1, 0, 0⟩ q70
                                         have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q3 _ q69 _ 1 (@Cash.Proof.preL ℝ _ q68 _ q69 q69 1 (@Cash.Proof.epsL ℝ _ q69))) rfl
                                         let q79 := Cash.Proof.pre q68 1 Cash.Proof.eps
                                         let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 q79)
                                         have q82 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q4))
                                         have q90 := fun (q87 : q4 ≤ 0) => have q88 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q4 _ _ _ (@Cash.Proof.normZero ℝ _) q47 (@Cash.Proof.azl ℝ _ _)) q87 :);
                                           have q89 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q88) (@Cash.L.negD ℝ _ _ _ 1 q34 (Cash.L.refute _ _ q44)) :); (Cash.L.botD _ q89 :)
                                         have q91 := fun (q81 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q79) 6) => have q86 := (fun (q83 : 0 < q68) => have q84 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q68 _ _ _ _
                                           (@Cash.Proof.normAtom ℝ _ q68) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q83 :); have q85 := (Cash.L.intersect _ 1 _
                                           (Cash.L.packD _ _ q84) q81 :); (Cash.L.botD _ q85 :) :); (Or.elim (And.left q82) q86 q90 :)
                                         have q92 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q79)
                                         have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
                                         have q95 := fun (q78 : Cash.L.D q80 6) => Cash.L.Product.conflict _ _ _ q93 _ _ _ (Cash.L.refute _ _ q32) (Cash.L.refute _ _ q91) q78 (@Eq.refl Bool true)
                                         have q96 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         let q97 := Cash.Proof.leaf ⟨1, 0, 0⟩ q69
                                         have q98 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (p t)) q96 (@Cash.Proof.azr ℝ q6 q97)
                                         have q99 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q98 (And.left (price t))
                                         have q101 := fun (q75 : Cash.L.D q76 6) => Cash.L.Product.conflict _ _ _ q77 _ 1 _ (Cash.L.refute _ _ q95) (Cash.L.packD _ _ q99) q75 rfl
                                         have q102 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨64, 0, 0⟩) rfl) q74 (Cash.L.refute _ _ q101)
                                         have q103 := Eq.trans (@Cash.Rules.div_rule ℝ q6 q3 q4) (@Cash.Proof.normMul ℝ _ q3 q68 q17 _ q80 (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ _ q68) q93)
                                         have q104 := Cash.Proof.normMul _ _ _ _ _ q103 (@Cash.Proof.normAtom ℝ q6 (p t)) q77
                                         have q105 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q70) rfl
                                         have q106 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 64) q104 q105
                                         have q107 := @Cash.Proof.cLeaf ℝ q6 q70 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
                                         have q108 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 ℓ) (Cash.Proof.normNeg _ _ _ q106 q107) (@Cash.Proof.ajs ℝ _ q65 _)
                                         have q110 := @Cash.Proof.cLeaf ℝ q6 q70 (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) rfl
                                         have q111 := @Cash.Proof.cLeaf ℝ q6 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q112 := Cash.Proof.both _ _ _ _ _ _ _ q110 q111 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q113 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨1, 0, 63⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q70) rfl
                                         have q114 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 63⟩) (⟨0, 1, 63⟩) (@Cash.Proof.epsR ℝ q6 q64) rfl
                                         have q115 := @Cash.Proof.aj ℝ q6 q76 (Cash.Proof.leaf ⟨0, 1, 63⟩ q64)
                                         have q117 := @Cash.Proof.cLeaf ℝ q6 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q118 := @Cash.Proof.cLeaf ℝ q6 q64 (⟨0, 1, 63⟩) (⟨1, 0, 63⟩) rfl
                                         have q119 := Cash.Proof.both _ _ _ _ _ _ _ q117 q118 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q120 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ q6 q70) rfl
                                         have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 63⟩) (⟨64, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q64) rfl
                                         have q122 := Cash.Proof.mulL _ _ _ _ _ _ q120 q121 (@Cash.Proof.aj ℝ _ _ q65)
                                         have q124 := Cash.Proof.left0 _ _ _ _ _ q110 (@Cash.Proof.azl ℝ q6 q65)
                                         have q125 := @Cash.Proof.cLeaf ℝ q6 q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q126 := Cash.Proof.left1 _ _ _ _ _ q125 (@Cash.Proof.azr ℝ q6 q67)
                                         let q131 := Cash.Proof.pre (log q4⁻¹) 1 Cash.Proof.eps
                                         let q132 := Cash.Proof.leaf ⟨1, 0, 0⟩ q131
                                         let q133 := Cash.Proof.pre (Cash.L.Lg q80) 1 Cash.Proof.eps
                                         let q134 := Cash.Proof.leaf ⟨0, 1, 0⟩ q133
                                         let q135 := Cash.Proof.node (Cash.Proof.node q41 q132) q134
                                         have q136 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q4 q4 _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ _ q68)) (@Cash.Proof.normAtom ℝ q6
                                           (log q4⁻¹))
                                         have q137 := @Cash.Proof.cLeaf ℝ q6 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q138 := @Cash.Proof.cLeaf ℝ q6 q131 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         let q139 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
                                         let q140 := Cash.Proof.leaf ⟨0, 1, 0⟩ q131
                                         have q141 := @Cash.Proof.both ℝ _ q139 q140 q41 q132 Cash.Proof.z Cash.Proof.z Cash.Proof.z q137 q138 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         let q142 := Cash.Proof.leaf ⟨1, 0, 0⟩ q133
                                         have q143 := Cash.Proof.left0 _ _ _ _ _ q141 (@Cash.Proof.azl ℝ q6 q142)
                                         have q144 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q17) q136 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q80) q93 (@Cash.Proof.aj ℝ q6 q41 q132) q143
                                         have q145 := @Cash.L.weaken ℝ _ q80 1 3 rfl (Cash.L.refute _ _ q95)
                                         have q146 := @Cash.Proof.cLeaf ℝ q6 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q147 := @Cash.Proof.cLeaf ℝ q6 q131 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q148 := @Cash.Proof.both ℝ _ q41 q132 q139 q140 Cash.Proof.z Cash.Proof.z Cash.Proof.z q146 q147 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q149 := @Cash.Proof.cLeaf ℝ q6 q133 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         let q150 := Cash.Proof.node q139 q140
                                         have q151 := @Cash.Proof.both ℝ _ (Cash.Proof.node q41 q132) q134 q150 q142 Cash.Proof.z Cash.Proof.z Cash.Proof.z q148 q149 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q153 := fun (q130 : Cash.L.D q135 3) => Cash.L.orClash _ _ _ _ q144 q145 (Cash.L.negD _ _ _ q151 q130)
                                         have q154 := @Cash.L.unpackD ℝ q6 q135 Cash.Proof.Kind.eq (Cash.L.refute _ _ q153)
                                         have q155 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q40) (@Eq.refl Bool true)
                                         have q156 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q131) rfl
                                         have q157 := @Cash.Proof.mulL ℝ _ q41 q132 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q139 q140 q150 q155 q156 (@Cash.Proof.aj ℝ q6 q139 q140)
                                         have q158 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q133) rfl
                                         have q159 := @Cash.Proof.mulL ℝ _ (Cash.Proof.node q41 q132) q134 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q150 q142 (Cash.Proof.node q150 q142) q157 q158 (@Cash.Proof.aj ℝ q6 q150 q142)
                                         let q161 := Cash.Proof.leaf ⟨32, 0, 0⟩ q69
                                         let q162 := Cash.Proof.pre (Cash.L.Lg q161) 1 Cash.Proof.eps
                                         let q163 := Cash.Proof.leaf ⟨1, 0, 0⟩ q162
                                         let q164 := Cash.Proof.pre (Cash.L.Lg q97) 1 Cash.Proof.eps
                                         let q165 := Cash.Proof.leaf ⟨0, 1, 0⟩ q164
                                         let q166 := Cash.Proof.node (Cash.Proof.node q163 q165) (Cash.Proof.leaf ⟨0, 5, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         have q167 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                         have q168 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                         have q169 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                         have q170 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                         have q171 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q172 := Cash.L.assemble _ _ _ _ _ _ q169 q169 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q170 q171
                                         have q173 := Cash.L.assemble _ _ _ _ _ _ q172 q172 (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) q167 q168
                                         have q174 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                         have q175 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                         have q176 := Cash.L.assemble _ _ _ _ _ _ q173 q169 (@Cash.Proof.hpos ℝ q6 (⟨16, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q174 q175
                                         have q177 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q69) rfl
                                         let q178 := Cash.Proof.leaf ⟨1, 0, 0⟩ q164
                                         have q179 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨5, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q178
                                         have q180 := @Cash.Proof.cLeaf ℝ q6 q164 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q181 := Cash.Proof.left1 _ _ _ _ _ q180 (@Cash.Proof.azr ℝ q6 q163)
                                         have q182 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 5, 0⟩) (⟨5, 0, 0⟩) rfl
                                         have q183 := @Cash.Proof.both ℝ _ (Cash.Proof.node q163 q165) (Cash.Proof.leaf ⟨0, 5, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q178
                                           (Cash.Proof.leaf ⟨5, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q163 Cash.Proof.z q163 q181 q182 (@Cash.Proof.azr ℝ q6 q163)
                                         have q184 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q176 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q97) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q161) q177 q179 q183
                                         have q185 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q69) rfl
                                         have q186 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨32, 0, 0⟩) rfl) q185 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q99))
                                         have q187 := fun (q160 : Cash.L.D q166 3) => Cash.L.orClash _ _ _ _ q184 q186 q160
                                         have q188 := @Cash.L.unpackD ℝ q6 q166 Cash.Proof.Kind.eq (Cash.L.refute _ _ q187)
                                         have q189 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                         have q190 := Cash.Proof.mLeaf _ _ _ (⟨0, 5, 0⟩) (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) q189 rfl
                                         have q191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q162) rfl
                                         have q192 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q164) rfl
                                         have q193 := Cash.Proof.mulL _ _ _ _ _ _ q191 q192 (@Cash.Proof.aj ℝ _ _ q178)
                                         let q194 := Cash.Proof.leaf ⟨0, 1, 0⟩ q162
                                         have q195 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q194 q178) (Cash.Proof.leaf ⟨5, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         have q196 := Cash.Proof.heqMul _ _ _ q188 (Cash.Proof.mulL _ _ _ _ _ _ q193 q190 q195)
                                         let q198 := Cash.Proof.leaf ⟨1, 0, 0⟩ q72
                                         let q199 := Cash.Proof.pre (Cash.L.Lg q76) 1 Cash.Proof.eps
                                         let q200 := Cash.Proof.leaf ⟨0, 1, 0⟩ q199
                                         let q201 := Cash.Proof.node q198 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q200)
                                         have q202 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                         have q203 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                         have q204 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                         have q205 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                         have q206 := Cash.L.assemble _ _ _ _ _ _ q172 q169 (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q204 q205
                                         have q207 := Cash.L.assemble _ _ _ _ _ _ q206 q206 (@Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl) q202 q203
                                         let q208 := Cash.Proof.leaf ⟨1, 0, 0⟩ q199
                                         have q209 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨6, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q208
                                         have q210 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                         have q211 := @Cash.Proof.cLeaf ℝ q6 q199 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q212 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q200 (Cash.Proof.leaf ⟨6, 0, 0⟩ (Cash.Proof.pre
                                           (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q208 Cash.Proof.z Cash.Proof.z Cash.Proof.z q210 q211 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q213 := Cash.Proof.left1 _ _ _ _ _ q212 (@Cash.Proof.azr ℝ q6 q198)
                                         have q214 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q207 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q76) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q71) q105 q209 q213
                                         have q215 := @Cash.L.weaken ℝ _ q76 1 3 rfl (Cash.L.refute _ _ q101)
                                         have q216 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨64, 0, 0⟩) rfl) q74 q215
                                         have q217 := fun (q197 : Cash.L.D q201 3) => Cash.L.orClash _ _ _ _ q214 q216 q197
                                         have q218 := @Cash.L.unpackD ℝ q6 q201 Cash.Proof.Kind.eq (Cash.L.refute _ _ q217)
                                         have q220 := @Cash.Proof.cLeaf ℝ q6 q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q221 := Cash.Proof.left1 _ _ _ _ _ q220 (@Cash.Proof.azr ℝ q6 q161)
                                         have q222 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨32, 0, 0⟩) rfl) q185 (@Cash.L.topD ℝ q6 q97)
                                         have q226 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ ℓ q161 _ _ (@Cash.Proof.normMul ℝ _ _ _ _ q97 q161 (@Cash.Proof.normNat ℝ _ 32) (@Cash.Proof.normAtom ℝ q6
                                           (p t)) q177) (@Cash.Proof.normNeg ℝ _ ℓ q65 _ (@Cash.Proof.normAtom ℝ q6 ℓ) q111) (@Cash.Proof.aj ℝ _ q161 _)) ep
                                         have q227 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q69) rfl
                                         have q228 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q6 q64) rfl
                                         have q229 := @Cash.Proof.aj ℝ q6 q97 (Cash.Proof.leaf ⟨0, 1, 31⟩ q64)
                                         have q230 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q227 q228 q229) (Cash.L.packD _ _ q226)
                                         have q231 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 31⟩) (⟨32, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q64) rfl
                                         have q232 := @Cash.Proof.aj ℝ q6 q161 (Cash.Proof.leaf ⟨0, 1, 0⟩ q64)
                                         have q233 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨32, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q185 q231 q232) q230
                                         have q234 := @Cash.Proof.cLeaf ℝ q6 q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q235 := Cash.Proof.left0 _ _ _ _ _ q234 (@Cash.Proof.azl ℝ q6 q163)
                                         have q236 := @Cash.Proof.cLeaf ℝ q6 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q237 := @Cash.Proof.cLeaf ℝ q6 q162 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q238 := Cash.Proof.both _ _ _ _ _ _ _ q236 q237 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         let q241 := Cash.Proof.leaf ⟨0, 1, 0⟩ q66
                                         let q244 := Cash.Proof.node q198 q178
                                         have q245 := Cash.Proof.both _ _ _ _ _ _ _ q237 (@Cash.Proof.ajs ℝ q6 q178 q198) (@Cash.Proof.azl ℝ q6 q244)
                                         have q246 := Cash.Proof.right1 _ _ _ _ _ q245 (@Cash.Proof.aj ℝ q6 q241 q244)
                                         have q247 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨5, 0, 0⟩) (⟨0, 6, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q248 := Cash.Proof.right0 _ _ _ _ _ q247 (@Cash.Proof.aj ℝ _ _ q200)
                                         have q249 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q241 q244) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q200)
                                         have q252 := @Cash.Proof.right0 ℝ _ q198 q178 (Cash.Proof.leaf ⟨0, 1, 0⟩ q72) Cash.Proof.z q178 q125 (@Cash.Proof.azl ℝ q6 q178)
                                         have q253 := Cash.Proof.right1 _ _ _ _ _ q252 (@Cash.Proof.aj ℝ q6 q150 q178)
                                         let q254 := Cash.Proof.node q150 q178
                                         have q255 := Cash.Proof.both _ _ _ _ _ _ _ q236 q253 (@Cash.Proof.azl ℝ q6 q254)
                                         have q256 := @Cash.Proof.aj ℝ q6 q254 (Cash.Proof.node (Cash.Proof.node q142 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q200)
                                         let q259 := Cash.Proof.node q178 (Cash.Proof.node q142 q200)
                                         have q260 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q80) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q97) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q76) q77
                                           (@Cash.Proof.ajs ℝ q6 q142 q178) (@Cash.Proof.both ℝ _ q165 _ q178 q142 _ q208 q208 q180 (@Cash.Proof.left0 ℝ _ q134 q208 q142 _ q208 q149 (@Cash.Proof.azl ℝ _ q208)) (@Cash.Proof.azl ℝ _ q208))
                                         have q261 := @Cash.Proof.cLeaf ℝ q6 q164 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q262 := @Cash.Proof.cLeaf ℝ q6 q133 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q263 := Cash.Proof.both _ _ _ _ _ _ _ q262 q211 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q264 := @Cash.Proof.both ℝ _ q178 (Cash.Proof.node q142 q200) q165 (Cash.Proof.node q134 q208) Cash.Proof.z Cash.Proof.z Cash.Proof.z q261 q263 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q266 := fun (q258 : Cash.L.D q259 3) => Cash.L.orClash _ _ _ _ q260 q215 (Cash.L.negD _ _ _ q264 q258)
                                         have q267 := @Cash.L.unpackD ℝ q6 q259 Cash.Proof.Kind.eq (Cash.L.refute _ _ q266)
                                         have q268 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q164) rfl
                                         have q269 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q133) rfl
                                         have q270 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q199) (@Eq.refl Bool true)
                                         have q271 := @Cash.Proof.mulL ℝ _ q142 q200 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q134 q208 (Cash.Proof.node q134 q208) q269 q270 (@Cash.Proof.aj ℝ q6 q134 q208)
                                         have q272 := @Cash.Proof.aj ℝ q6 q165 (Cash.Proof.node q134 q208)
                                         have q273 := Cash.Proof.heqMul _ _ _ q267 (Cash.Proof.mulL _ _ _ _ _ _ q268 q271 q272)
                                         let q275 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                         let q276 := Cash.Proof.node q41 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q275)
                                         have q277 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q41
                                         have q278 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q279 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                           (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q10 q278 (@Cash.Proof.azl ℝ q6 q10)
                                         have q280 := Cash.Proof.both _ _ _ _ _ _ _ q137 q279 (@Cash.Proof.azl ℝ q6 q10)
                                         have q281 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q169 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q17) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q8) q45 q277 q280
                                         have q282 := @Cash.L.weaken ℝ _ q17 1 3 rfl (Cash.L.refute _ _ q32)
                                         have q283 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q58 q282
                                         have q284 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q285 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q286 := Cash.Proof.both _ _ _ _ _ _ _ q284 q285 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q287 := Cash.Proof.both _ _ _ _ _ _ _ q146 q286 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q289 := fun (q274 : Cash.L.D q276 3) => Cash.L.orClash _ _ _ _ q281 q283 (Cash.L.negD _ _ _ q287 q274)
                                         have q290 := @Cash.L.unpackD ℝ q6 q276 Cash.Proof.Kind.eq (Cash.L.refute _ _ q289)
                                         have q291 := Cash.Proof.both _ _ _ _ _ _ _ q138 q39 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q292 := @Cash.Proof.cLeaf ℝ q6 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q293 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q4)) q292
                                         have q294 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q4⁻¹)) q147
                                         have q295 := @Cash.Proof.normSub ℝ _ (-log q4) (log q4⁻¹) q12 q140 (Cash.Proof.node q140 q12) q293 q294 (@Cash.Proof.ajs ℝ q6 q12 q140)
                                         have q296 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q295 (And.right (And.right (Cash.L.Rules.inv q4)))
                                         have q297 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q132 q56) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q291 (Cash.L.packD _ _ q296))
                                         have q298 := Cash.Proof.hadd _ _ _ _ _ q290 q297 (@Cash.Proof.both ℝ _ q41 _ q132 q56 _ _ _ (@Cash.Proof.aj ℝ q6 q41 q132) (@Cash.Proof.left1 ℝ _ _ q275 q56 _ _ (@Cash.Proof.aj ℝ _ q275 q56)
                                           (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                         have q299 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q273 q298 (@Cash.Proof.both ℝ _ q165 _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q165 _) (@Cash.Proof.both ℝ _ q134 q208 _ _ _ _ _
                                           (@Cash.Proof.aj ℝ _ q134 _) (@Cash.Proof.ajs ℝ _ q208 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                         have q300 := Cash.Proof.both _ _ _ _ _ _ _ q141 q261 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q301 := Cash.Proof.both _ _ _ _ _ _ _ q262 q278 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         let q302 := Cash.Proof.node q275 q56
                                         have q303 := Cash.Proof.right1 _ _ _ _ _ q211 (@Cash.Proof.azr ℝ q6 q302)
                                         have q304 := Cash.Proof.both _ _ _ _ _ _ _ q301 q303 (@Cash.Proof.azl ℝ q6 q302)
                                         have q305 := Cash.Proof.both _ _ _ _ _ _ _ q300 q304 (@Cash.Proof.azl ℝ q6 q302)
                                         have q307 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q308 := Cash.Proof.both _ _ _ _ _ _ _ q307 q39 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                         have q310 := fun (q1 : ¬ℓ ≤ 64 * (q3 / q4 * p t)) => have q109 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q108 (@Cash.Proof.negLE ℝ _ ℓ _ q1) :); have q116 := (Cash.L.posScaleD _ _ _ 2
                                           (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 63⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q113 q114 q115) (Cash.L.negD _ _ 1 q112 (Cash.L.packD _ _ q109)) :); have q123 := (Cash.L.posScaleD _ _ _ 1
                                           (@Cash.Proof.hpos ℝ q6 (⟨64, 0, 0⟩) rfl) q122 (Cash.L.negD _ _ _ q119 q116) :); have q128 := (fun (q63 : Cash.L.D q73 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                           (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q65) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q71) q124 q126 _ _ _ _ (@Cash.L.topD ℝ q6 q65) q102 q123 q63 (@Eq.refl Bool true) :);
                                           have q129 := (@Cash.L.unpackD ℝ q6 q73 Cash.Proof.Kind.gt (Cash.L.refute _ _ q128) :); have q225 := (fun (q223 : Cash.L.D q65 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                           (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q65) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q71) q124 q126 _ _ _ _ q223 q102 q123 (@Cash.L.topD ℝ q6 q73) rfl :); have q240 := (fun (q219 : Cash.L.D
                                           (Cash.Proof.node q67 q194) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q161) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q65) q221 q235 _ _ _ 2 q222
                                           (Cash.L.refute _ _ q225) q233 (Cash.L.negD _ _ _ q238 q219) (@Eq.refl Bool true) :); have q242 := (@Cash.L.unpackD ℝ q6 (Cash.Proof.node q241 q163) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q238
                                           (Cash.L.refute _ _ q240)) :); have q243 := (Cash.Proof.hadd _ _ _ _ _ q218 q242 (@Cash.Proof.left0 ℝ _ q198 _ _ _ _ (@Cash.Proof.right1 ℝ _ q241 q163 q198 _ _ (@Cash.Proof.ajs ℝ _ q198 q163)
                                           (@Cash.Proof.aj ℝ _ q241 _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q250 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q196 q243 (Cash.Proof.both _ _ _ _ _ _ _ q246 q248 q249) :);
                                           have q251 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q154 q159) q250 (@Cash.Proof.both ℝ _ q150 q142 _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q241 q244 q150 _ _
                                           (@Cash.Proof.aj ℝ _ q150 q244) (@Cash.Proof.aj ℝ _ q241 _)) (@Cash.Proof.right0 ℝ _ _ q200 q142 _ _ (@Cash.Proof.aj ℝ _ q142 _) (@Cash.Proof.aj ℝ _ _ q200)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                           have q257 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q129 q251 (Cash.Proof.right0 _ _ _ _ _ q255 q256) :);
                                           have q306 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q257 q299 q305 :); have q309 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q62 q306 q308 :); (Cash.Proof.hfalse q309 :)
                                         exact Classical.byContradiction q310)
  have lp : log (3/t.p) ≤ 10 * log (2/ℓ) := by (set_option backward.isDefEq.respectTransparency false in
                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                let q3 := log (3 / p t)
                                                have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                have q7 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
                                                have q8 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                have q9 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                have q10 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨125000, 0, 0⟩) q9 rfl
                                                have q11 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                have q12 := Cash.Proof.mLeaf _ _ _ (⟨198121, 0, 0⟩) (⟨1, 0, 0⟩) (⟨198121, 0, 0⟩) q11 rfl
                                                have q13 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 125000, 0⟩) (⟨125000, 0, 0⟩) rfl
                                                have q14 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨198121, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                have q15 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q7 q8 (@Cash.Proof.hpos ℝ q6 (⟨3, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q10 q12 (Cash.Proof.left0 _ _ _ _ _ q13 q14)
                                                  (@Eq.refl Bool true)
                                                have q16 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨198121, 0, 0⟩) (⟨0, 198121, 0⟩) rfl
                                                have q17 := Cash.Proof.both _ _ _ _ _ _ _ q13 q16 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                have q18 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                have q19 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 124999⟩) (⟨1, 0, 0⟩) q18 rfl
                                                have q20 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 198121, 0⟩) (⟨1, 0, 124999⟩) (⟨0, 198121, 124999⟩) q20 rfl
                                                have q22 := Cash.Proof.mulL _ _ _ _ _ _ q19 q21 (@Cash.Proof.aj ℝ _ _ _)
                                                have q23 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 124999⟩) rfl) q22 (Cash.L.negD _ _ 1 q17 (Cash.L.packD _ _ q15))
                                                have q24 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q25 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 198121, 124999⟩) (⟨198121, 0, 124999⟩) rfl
                                                have q26 := Cash.Proof.both _ _ _ _ _ _ _ q24 q25 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                have q27 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                  ⟨198121, 0, 124999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q26 q23)
                                                have q28 := @Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
                                                have q29 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q30 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                have q31 := Cash.L.log2Upper _ _ q8 (Cash.Proof.left1 _ _ _ _ _ q29 q30)
                                                have q32 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q20 rfl
                                                have q34 := Cash.Proof.mulL _ _ _ _ _ _ q32 q33 (@Cash.Proof.aj ℝ _ _ _)
                                                have q35 := Cash.L.posScaleD _ _ _ 1 q28 q34 (Cash.L.packD _ _ q31)
                                                have q36 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q35
                                                have q37 := @Cash.Proof.hpos ℝ q6 (⟨1025476523779616245359, 0, 6249999999999⟩) rfl
                                                have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1025476523779616245359, 0, 6249999999999⟩) (⟨1025476523779616245359, 0, 6249999999999⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1025476523779616245359, 0, 6249999999999⟩) (⟨0, 14794498752561, 62499⟩) q20 rfl
                                                have q40 := Cash.Proof.mulL _ _ _ _ _ _ q38 q39 (@Cash.Proof.aj ℝ _ _ _)
                                                let q42 := Cash.Proof.pre (log (p t)⁻¹) 1 Cash.Proof.eps
                                                let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ q42
                                                let q44 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                let q45 := Cash.Proof.leaf ⟨0, 1, 0⟩ q44
                                                let q46 := Cash.Proof.node q43 (Cash.Proof.node q45 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                let q47 := Cash.Proof.pre (p t)⁻¹ 1 Cash.Proof.eps
                                                have q48 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q47) rfl
                                                have q49 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 3) (@Cash.Proof.normAtom ℝ q6 ((p t)⁻¹)) q48
                                                have q50 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 3 (p t)) q49) (@Cash.Proof.normAtom ℝ q6 q3)
                                                have q51 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q6 ((p t)⁻¹))) (@Cash.Proof.normAtom ℝ q6
                                                  (log (p t)⁻¹))
                                                have q52 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q43
                                                have q53 := @Cash.Proof.cLeaf ℝ q6 q42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q54 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
                                                have q56 := Cash.Proof.left1 _ _ _ _ _ q54 (@Cash.Proof.azr ℝ q6 q55)
                                                have q57 := Cash.Proof.both _ _ _ _ _ _ _ q53 q56 (@Cash.Proof.azl ℝ q6 q55)
                                                have q58 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q7 q51 q50 q48 q52 q57
                                                have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q47) rfl
                                                have q61 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 (p t)))
                                                let q67 := Cash.Proof.pre (p t) 1 Cash.Proof.eps
                                                have q68 := @Cash.Proof.cLeaf ℝ q6 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q69 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (p t)) q68
                                                have q70 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q67)
                                                have q71 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q69 q70
                                                have q73 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                have q74 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q67)
                                                have q75 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (p t)) q73 q74
                                                have q76 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q75 (And.left (price t))
                                                have q78 := fun (q66 : p t ≤ 0) => have q72 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q71 q66 :); have q77 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q72) (Cash.L.negD _ _ 1 q68
                                                  (Cash.L.packD _ _ q76)) :); (Cash.L.botD _ q77 :)
                                                have q79 := fun (q60 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q47) 6) => have q65 := (fun (q62 : 0 < (p t)⁻¹) => have q63 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                                  (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 ((p t)⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q6 Cash.Proof.z))
                                                  (@Cash.Proof.azr ℝ _ _)) q62 :); have q64 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q63) q60 :); (Cash.L.botD _ q64 :) :); (Or.elim (And.left q61) q65 q78 :)
                                                have q80 := @Cash.L.weaken ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q47) 1 3 rfl (Cash.L.refute _ _ q79)
                                                have q81 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨3, 0, 0⟩) rfl) q59 q80
                                                have q82 := @Cash.Proof.cLeaf ℝ q6 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q83 := @Cash.Proof.cLeaf ℝ q6 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q84 := @Cash.Proof.both ℝ _ q45 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q55 (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                  (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z Cash.Proof.z Cash.Proof.z q83 q24 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                have q85 := Cash.Proof.both _ _ _ _ _ _ _ q82 q84 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                have q87 := fun (q41 : Cash.L.D q46 3) => Cash.L.orClash _ _ _ _ q58 q81 (Cash.L.negD _ _ _ q85 q41)
                                                have q88 := @Cash.L.unpackD ℝ q6 q46 Cash.Proof.Kind.eq (Cash.L.refute _ _ q87)
                                                let q89 := Cash.Proof.pre (log (2 / ℓ)) 1 Cash.Proof.eps
                                                have q90 := @Cash.Proof.cLeaf ℝ q6 q89 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                                have q91 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q89) rfl
                                                have q92 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 10) (@Cash.Proof.normAtom ℝ q6 (log (2 / ℓ))) q91
                                                have q93 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (Cash.Proof.normNeg _ _ _ q92 q90) (@Cash.Proof.aj ℝ _ q55 _)
                                                let q96 := Cash.Proof.pre (log ℓ) 1 Cash.Proof.eps
                                                let q97 := Cash.Proof.leaf ⟨1, 0, 0⟩ q96
                                                let q98 := Cash.Proof.leaf ⟨32, 0, 0⟩ q67
                                                let q99 := Cash.Proof.pre (Cash.L.Lg q98) 1 Cash.Proof.eps
                                                let q100 := Cash.Proof.leaf ⟨0, 1, 0⟩ q99
                                                let q101 := Cash.Proof.node q97 q100
                                                have q102 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 ℓ) (@Cash.Proof.normAtom ℝ q6 (log ℓ))
                                                let q103 := Cash.Proof.pre ℓ 1 Cash.Proof.eps
                                                have q104 := @Cash.Proof.cLeaf ℝ q6 q103 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q105 := Cash.Proof.left0 _ _ _ _ _ q104 (@Cash.Proof.azl ℝ q6 q98)
                                                have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q67) rfl
                                                have q107 := @Cash.L.topD ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q67)
                                                have q108 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨32, 0, 0⟩) rfl) q106 q107
                                                have q109 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q103)
                                                have q110 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 ℓ) q73 q109
                                                have q111 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q110 l
                                                have q112 := @Cash.Proof.cLeaf ℝ q6 q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q113 := @Cash.Proof.cLeaf ℝ q6 q67 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                have q114 := Cash.Proof.both _ _ _ _ _ _ _ q112 q113 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                have q115 := @Cash.Proof.cLeaf ℝ q6 q67 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                have q116 := Cash.Proof.both _ _ _ _ _ _ _ q104 q115 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                have q117 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q67) rfl
                                                have q118 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 32) (@Cash.Proof.normAtom ℝ q6 (p t)) q117
                                                have q119 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 ℓ) q112
                                                have q120 := @Cash.Proof.ajs ℝ q6 q98 (Cash.Proof.leaf ⟨0, 1, 0⟩ q103)
                                                have q121 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q118 q119 q120) ep
                                                have q122 := Cash.L.negD _ _ 6 q114 (Cash.L.negD _ _ 5 q116 (Cash.L.packD _ _ q121))
                                                have q123 := @Cash.Proof.cLeaf ℝ q6 q96 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                let q124 := Cash.Proof.leaf ⟨1, 0, 0⟩ q99
                                                have q125 := Cash.Proof.left0 _ _ _ _ _ q123 (@Cash.Proof.azl ℝ q6 q124)
                                                have q126 := @Cash.Proof.cLeaf ℝ q6 q96 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q127 := @Cash.Proof.cLeaf ℝ q6 q99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q128 := Cash.Proof.both _ _ _ _ _ _ _ q126 q127 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                let q129 := Cash.Proof.leaf ⟨0, 1, 0⟩ q96
                                                let q130 := Cash.Proof.node q129 q124
                                                have q132 := fun (q95 : Cash.L.D q101 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q98) q102 q105 q125 _ 1 5 2 q108 (Cash.L.packD _ _ q111) q122
                                                  (@Cash.L.negD ℝ _ q101 q130 1 q128 q95) (@Eq.refl Bool true)
                                                have q133 := @Cash.L.unpackD ℝ q6 q130 Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q128 (Cash.L.refute _ _ q132))
                                                have q135 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                have q136 := @Cash.Proof.aj ℝ q6 q43 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                have q137 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q83 q135) q136
                                                let q138 := Cash.Proof.node q43 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                let q139 := Cash.Proof.leaf ⟨0, 10, 0⟩ q89
                                                have q140 := @Cash.Proof.aj ℝ q6 q138 (Cash.Proof.node q129 (Cash.Proof.node q124 q139))
                                                have q142 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1025476523779616245359, 0, 6249999999999⟩ Cash.Proof.eps) q138
                                                have q143 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 14794498752561, 62499⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q139
                                                let q144 := Cash.Proof.node q139 (Cash.Proof.leaf ⟨0, 14794498752561, 62499⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                have q145 := Cash.Proof.right1 _ _ _ _ _ q143 (@Cash.Proof.aj ℝ q6 q124 q144)
                                                let q146 := Cash.Proof.node q124 q144
                                                have q147 := Cash.Proof.right1 _ _ _ _ _ q145 (@Cash.Proof.aj ℝ q6 q129 q146)
                                                have q148 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1025476523779616245359, 0, 6249999999999⟩ Cash.Proof.eps) q138) (Cash.Proof.node q129 q146)
                                                let q150 := Cash.Proof.pre (log (p t)) 1 Cash.Proof.eps
                                                have q151 := @Cash.Proof.cLeaf ℝ q6 q150 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q152 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log (p t))) q151
                                                have q153 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log (p t)⁻¹)) q82
                                                let q154 := Cash.Proof.leaf ⟨0, 1, 0⟩ q42
                                                have q155 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q150) q154
                                                have q156 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q152 q153 q155) (And.right (And.right (Cash.L.Rules.inv (p t))))
                                                have q157 := @Cash.Proof.cLeaf ℝ q6 q150 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q158 := Cash.Proof.both _ _ _ _ _ _ _ q53 q157 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                let q159 := Cash.Proof.leaf ⟨1, 0, 0⟩ q150
                                                have q160 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q43 q159) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q158 (Cash.L.packD _ _ q156))
                                                have q161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q42) rfl
                                                have q162 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q150) rfl
                                                have q163 := Cash.Proof.mulL _ _ _ _ _ _ q161 q162 (@Cash.Proof.aj ℝ _ q154 _)
                                                let q165 := Cash.Proof.pre (log ℓ⁻¹) 1 Cash.Proof.eps
                                                let q166 := Cash.Proof.leaf ⟨1, 0, 0⟩ q165
                                                let q167 := Cash.Proof.node q166 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q89) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                have q168 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q6 ℓ) (@Cash.Proof.normAtom ℝ q6 ℓ) (@Cash.Proof.normAtom ℝ q6 (ℓ⁻¹))
                                                have q169 := Cash.L.linkGiven _ _ _ q168 (@Cash.Proof.normAtom ℝ q6 (log ℓ⁻¹))
                                                have q170 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre ℓ⁻¹ 1 Cash.Proof.eps)
                                                have q171 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q170 rfl
                                                have q172 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.normAtom ℝ q6 (ℓ⁻¹)) q171
                                                have q173 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 2 ℓ) q172) (@Cash.Proof.normAtom ℝ q6 (log (2 / ℓ)))
                                                have q174 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q166
                                                have q175 := @Cash.Proof.cLeaf ℝ q6 q165 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                let q176 := Cash.Proof.leaf ⟨1, 0, 0⟩ q89
                                                have q177 := Cash.Proof.left1 _ _ _ _ _ q29 (@Cash.Proof.azr ℝ q6 q176)
                                                have q178 := Cash.Proof.both _ _ _ _ _ _ _ q175 q177 (@Cash.Proof.azl ℝ q6 q176)
                                                have q179 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q8 q169 q173 q171 q174 q178
                                                have q180 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre ℓ⁻¹ 1 Cash.Proof.eps)
                                                have q181 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q180 rfl
                                                let q183 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ℓ⁻¹ 1 Cash.Proof.eps)
                                                have q184 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 ℓ))
                                                have q186 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                have q187 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (ℓ⁻¹)) q186 (@Cash.Proof.azr ℝ q6 q183)
                                                have q192 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q103)
                                                have q193 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q119 q192
                                                have q196 := fun (q191 : ℓ ≤ 0) => have q194 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q193 q191 :); have q195 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q194) (Cash.L.negD _ _ 1 q112
                                                  (Cash.L.packD _ _ q111)) :); (Cash.L.botD _ q195 :)
                                                have q197 := fun (q182 : Cash.L.D q183 6) => have q190 := (fun (q185 : 0 < ℓ⁻¹) => have q188 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q187 q185 :); have q189 := (Cash.L.intersect _ 1 _
                                                  (Cash.L.packD _ _ q188) q182 :); (Cash.L.botD _ q189 :) :); (Or.elim (And.left q184) q190 q196 :)
                                                have q198 := @Cash.L.weaken ℝ _ q183 1 3 rfl (Cash.L.refute _ _ q197)
                                                have q199 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q181 q198
                                                have q200 := @Cash.Proof.cLeaf ℝ q6 q165 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q201 := @Cash.Proof.cLeaf ℝ q6 q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q202 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q203 := Cash.Proof.both _ _ _ _ _ _ _ q201 q202 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                have q204 := Cash.Proof.both _ _ _ _ _ _ _ q200 q203 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                have q206 := fun (q164 : Cash.L.D q167 3) => Cash.L.orClash _ _ _ _ q179 q199 (Cash.L.negD _ _ _ q204 q164)
                                                have q207 := @Cash.L.unpackD ℝ q6 q167 Cash.Proof.Kind.eq (Cash.L.refute _ _ q206)
                                                have q208 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q6 q165) rfl
                                                have q209 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q89) rfl
                                                have q210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 10, 0⟩) q20 rfl
                                                have q211 := Cash.Proof.mulL _ _ _ _ _ _ q209 q210 (@Cash.Proof.aj ℝ _ _ _)
                                                let q212 := Cash.Proof.leaf ⟨10, 0, 0⟩ q89
                                                have q213 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 10, 0⟩ q165) (Cash.Proof.node q212 (Cash.Proof.leaf ⟨0, 10, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                have q214 := Cash.Proof.heqMul _ _ _ q207 (Cash.Proof.mulL _ _ _ _ _ _ q208 q211 q213)
                                                have q215 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q129 _ _ (@Cash.Proof.normNeg ℝ _ _ q97 q129 (@Cash.Proof.normAtom ℝ q6 (log ℓ)) q126)
                                                  (@Cash.Proof.normNeg ℝ _ _ q166 _ (@Cash.Proof.normAtom ℝ q6 (log ℓ⁻¹)) q200) (@Cash.Proof.ajs ℝ _ q129 _)) (And.right (And.right (Cash.L.Rules.inv ℓ)))
                                                have q216 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ q129 q166 q97 _ _ _ q175 q123 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (Cash.L.packD _ _ q215)
                                                have q217 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q166 q97) Cash.Proof.Kind.eq q216
                                                have q218 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q165) rfl
                                                have q219 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q96) rfl
                                                have q220 := Cash.Proof.mulL _ _ _ _ _ _ q218 q219 (@Cash.Proof.aj ℝ _ _ _)
                                                have q221 := Cash.Proof.hadd _ _ _ _ _ q214 (Cash.Proof.heqMul _ _ _ q217 q220) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q165 _ _
                                                  (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                have q222 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q160 q163) q221 (@Cash.Proof.left1 ℝ _ q154 _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                  (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q154 _))
                                                let q224 := Cash.Proof.node q159 (Cash.Proof.node q100 (Cash.Proof.leaf ⟨5, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                have q225 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                have q226 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                                have q227 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                have q228 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                                have q229 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                have q230 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                have q231 := Cash.L.assemble _ _ _ _ _ _ q8 q8 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q229 q230
                                                have q232 := Cash.L.assemble _ _ _ _ _ _ q231 q231 (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) q227 q228
                                                have q233 := Cash.L.assemble _ _ _ _ _ _ q232 q8 (@Cash.Proof.hpos ℝ q6 (⟨16, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q225 q226
                                                have q234 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 (p t)) (@Cash.Proof.normAtom ℝ q6 (log (p t)))
                                                have q235 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨5, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q159
                                                have q236 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 5, 0⟩) (⟨5, 0, 0⟩) rfl
                                                have q237 := @Cash.Proof.left1 ℝ _ q124 (Cash.Proof.leaf ⟨0, 5, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨5, 0, 0⟩
                                                  (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q124 q236 (@Cash.Proof.azr ℝ q6 q124)
                                                have q238 := Cash.Proof.both _ _ _ _ _ _ _ q157 q237 (@Cash.Proof.azl ℝ q6 q124)
                                                have q239 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q233 q234 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q98) q117 q235 q238
                                                have q240 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨32, 0, 0⟩) rfl) q106 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q76))
                                                have q241 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
                                                have q242 := Cash.Proof.both _ _ _ _ _ _ _ q127 q241 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                have q243 := Cash.Proof.both _ _ _ _ _ _ _ q151 q242 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                have q245 := fun (q223 : Cash.L.D q224 3) => Cash.L.orClash _ _ _ _ q239 q240 (Cash.L.negD _ _ _ q243 q223)
                                                have q246 := @Cash.L.unpackD ℝ q6 q224 Cash.Proof.Kind.eq (Cash.L.refute _ _ q245)
                                                have q248 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q249 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q103)
                                                have q250 := @Cash.L.topD ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                have q251 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q252 := Cash.Proof.both _ _ _ _ _ _ _ q251 q104 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                have q253 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ ℓ _ _ _ (@Cash.Proof.normOne ℝ _) q119 (@Cash.Proof.aj ℝ _ _ _)) r
                                                have q255 := fun (q247 : Cash.L.D q97 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q102 (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q248 q249)
                                                  (@Cash.Proof.azr ℝ q6 q97) 1 _ 6 _ (Cash.L.packD _ _ q111) q250 (Cash.L.negD _ _ 5 q252 (Cash.L.packD _ _ q253)) q247 rfl
                                                have q256 := @Cash.L.unpackD ℝ q6 q129 Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q126 (Cash.L.refute _ _ q255))
                                                have q257 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨9, 0, 0⟩) (⟨0, 9, 0⟩) (@Cash.Proof.epsR ℝ q6 q96) rfl
                                                have q258 := Cash.Proof.hmul _ _ _ _ _ q256 (@Cash.Proof.hpos ℝ q6 (⟨9, 0, 0⟩) rfl) q257
                                                have q259 := @Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
                                                have q260 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                have q261 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                have q262 := Cash.L.log2Lower _ _ q8 (Cash.Proof.left0 _ _ _ _ _ q260 q261)
                                                have q263 := Cash.Proof.both _ _ _ _ _ _ _ q260 q202 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                have q264 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                have q265 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q20 rfl
                                                have q266 := Cash.Proof.mulL _ _ _ _ _ _ q264 q265 (@Cash.Proof.aj ℝ _ _ _)
                                                have q267 := Cash.L.posScaleD _ _ _ 2 q259 q266 (Cash.L.negD _ _ 1 q263 (Cash.L.packD _ _ q262))
                                                have q268 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                have q269 := Cash.Proof.both _ _ _ _ _ _ _ q251 q268 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                have q270 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q269 q267)
                                                have q271 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1025476523779616245359, 0, 6249999999999⟩) (⟨0, 1025476523779616245359, 6249999999999⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                have q272 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1025476523779616245359, 0, 6249999999999⟩) (⟨29588997932001, 0, 124999⟩) q20 rfl
                                                have q273 := Cash.Proof.mulL _ _ _ _ _ _ q271 q272 (@Cash.Proof.aj ℝ _ _ _)
                                                have q274 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q258 (Cash.Proof.hmul _ _ _ _ _ q270 q37 q273) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                  (@Cash.Proof.aj ℝ _ _ _))
                                                have q275 := @Cash.Proof.aj ℝ q6 q159 (Cash.Proof.leaf ⟨0, 9, 0⟩ q96)
                                                have q276 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨5, 0, 0⟩) (⟨29588997932001, 0, 124999⟩)
                                                  (⟨29588998557001, 0, 124999⟩) rfl
                                                have q277 := Cash.Proof.left1 _ _ _ _ _ q276 (@Cash.Proof.aj ℝ _ q100 _)
                                                let q278 := Cash.Proof.node q159 (Cash.Proof.leaf ⟨0, 9, 0⟩ q96)
                                                let q279 := Cash.Proof.node q100 (Cash.Proof.leaf ⟨29588998557001, 0, 124999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                have q280 := Cash.Proof.both _ _ _ _ _ _ _ q275 q277 (@Cash.Proof.aj ℝ q6 q278 q279)
                                                have q281 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1025476523779616245359, 6249999999999⟩ Cash.Proof.eps) (Cash.Proof.node q278 q279)
                                                have q282 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q246 q274 (Cash.Proof.right1 _ _ _ _ _ q280 q281)
                                                have q283 := @Cash.Proof.aLeaf ℝ q6 q96 (⟨10, 0, 0⟩) (⟨0, 9, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q284 := Cash.Proof.both _ _ _ _ _ _ _ q157 q283 (@Cash.Proof.azl ℝ q6 q97)
                                                have q285 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 10, 0⟩) (⟨29588998557001, 0, 124999⟩)
                                                  (⟨29588997307001, 0, 124999⟩) rfl
                                                have q286 := @Cash.Proof.aj ℝ q6 q212 (Cash.Proof.leaf ⟨29588997307001, 0, 124999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                let q287 := Cash.Proof.node q212 (Cash.Proof.leaf ⟨29588997307001, 0, 124999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                have q288 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q285 q286) (@Cash.Proof.aj ℝ q6 q100 q287)
                                                let q289 := Cash.Proof.node q100 q287
                                                have q290 := Cash.Proof.both _ _ _ _ _ _ _ q284 q288 (@Cash.Proof.aj ℝ q6 q97 q289)
                                                have q291 := @Cash.Proof.ajs ℝ q6 q154 (Cash.Proof.leaf ⟨0, 1025476523779616245359, 6249999999999⟩ Cash.Proof.eps)
                                                have q292 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1025476523779616245359, 6249999999999⟩ Cash.Proof.eps) q154) (Cash.Proof.node q97 q289)
                                                have q293 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q222 q282 (Cash.Proof.both _ _ _ _ _ _ _ q291 q290 q292)
                                                have q294 := @Cash.Proof.cLeaf ℝ q6 q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q295 := @Cash.Proof.cLeaf ℝ q6 q89 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                                have q296 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 14794498752561, 62499⟩) (⟨29588997307001, 0, 124999⟩)
                                                  (⟨0, 198121, 124999⟩) rfl
                                                have q297 := Cash.Proof.both _ _ _ _ _ _ _ q295 q296 (@Cash.Proof.azl ℝ _ _)
                                                have q298 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 198121, 124999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                have q299 := Cash.Proof.both _ _ _ _ _ _ _ q123 (Cash.Proof.both _ _ _ _ _ _ _ q294 q297 q298) q298
                                                have q300 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1025476523779616245359, 0, 6249999999999⟩) (⟨0, 1025476523779616245359, 6249999999999⟩) rfl
                                                have q301 := Cash.Proof.both _ _ _ _ _ _ _ q300 (@Cash.Proof.left0 ℝ _ q43 _ q154 _ _ q82 q135) q135
                                                have q302 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 198121, 124999⟩
                                                  (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                have q305 := fun (q1 : ¬q3 ≤ 10 * log (2 / ℓ)) => have q94 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q93 (@Cash.Proof.negLE ℝ _ q3 _ q1) :); have q134 := (Cash.Proof.hadd _ _ _ _ _
                                                  (Cash.L.unpackD _ _ (Cash.L.packD _ _ q94)) q133 (@Cash.Proof.left1 ℝ _ q55 _ q130 _ _ (@Cash.Proof.right1 ℝ _ q129 q124 _ _ _ (@Cash.Proof.ajs ℝ _ _ q124) (@Cash.Proof.aj ℝ _ q129 _))
                                                  (@Cash.Proof.aj ℝ _ q55 _)) :); have q141 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q88 q134 (Cash.Proof.right0 _ _ _ _ _ q137 q140) :);
                                                  have q149 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q36 q37 q40) q141 (Cash.Proof.both _ _ _ _ _ _ _ q142 q147 q148) :);
                                                  have q303 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q149 q293 (Cash.Proof.both _ _ _ _ _ _ _ q301 q299 q302) :);
                                                  have q304 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q27 q303 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q54 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                                  (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q304 :)
                                                exact Classical.byContradiction q305)
  have val : (t.L/t.q) * t.p ≤ t.m * discFactor t.m := by rw [pricing]; (set_option backward.isDefEq.respectTransparency false in
                                                                         let q2 : ℝ := Nat.cast t.L
                                                                         let q3 : ℝ := Nat.cast t.m
                                                                         let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                         let q5 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
                                                                         have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log q3)) q6
                                                                         let q8 := Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps
                                                                         have q9 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log q3⁻¹)) q9
                                                                         let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
                                                                         let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                                                         have q13 := Cash.Proof.normSub _ _ _ _ _ q7 q10 (@Cash.Proof.aj ℝ q4 q11 q12)
                                                                         have q14 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.eq _ _ _ q13 (And.right (And.right (Cash.L.Rules.inv q3)))
                                                                         have q15 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q16 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q17 := Cash.Proof.both _ _ _ _ _ _ _ q15 q16 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                         let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                                                         let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                                                         let q20 := Cash.Proof.node q18 q19
                                                                         have q21 := @Cash.L.unpackD ℝ q4 q20 Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q17 (Cash.L.packD _ _ q14))
                                                                         have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                                         have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                                                                         have q24 := Cash.Proof.mulL _ _ _ _ _ _ q22 q23 (@Cash.Proof.aj ℝ q4 q11 q12)
                                                                         let q26 := Cash.Proof.pre (discFactor t.m) 1 Cash.Proof.eps
                                                                         let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
                                                                         let q28 := Cash.Proof.pre (Cash.L.Lg q27) 1 Cash.Proof.eps
                                                                         let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
                                                                         let q30 := Cash.Proof.pre q3 1 q26
                                                                         let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
                                                                         let q32 := Cash.Proof.pre (Cash.L.Lg q31) 1 Cash.Proof.eps
                                                                         let q33 := Cash.Proof.leaf ⟨0, 1, 0⟩ q32
                                                                         let q34 := Cash.Proof.node q18 (Cash.Proof.node q29 q33)
                                                                         have q35 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q26)
                                                                         have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
                                                                         have q37 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.normAtom ℝ q4 (log q3))
                                                                         have q38 := @Cash.Proof.cLeaf ℝ q4 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q32
                                                                         have q40 := Cash.Proof.left0 _ _ _ _ _ q38 (@Cash.Proof.azl ℝ q4 q39)
                                                                         have q41 := Cash.Proof.both _ _ _ _ _ _ _ q15 q40 (@Cash.Proof.azl ℝ q4 q39)
                                                                         have q42 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q37 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q27) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q31) q36
                                                                           (@Cash.Proof.aj ℝ q4 q18 q29) q41
                                                                         let q45 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                                         have q46 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                                                                         have q47 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q4) q47
                                                                         have q49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q48 (@Cash.Proof.ajs ℝ _ _ _)
                                                                         have q50 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q49 (And.left (mL t))
                                                                         have q51 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q52 := @Cash.Proof.cLeaf ℝ q4 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q53 := Cash.Proof.both _ _ _ _ _ _ _ q51 q52 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                         have q54 := @Cash.Proof.cLeaf ℝ q4 q45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q55 := Cash.Proof.both _ _ _ _ _ _ _ q47 q54 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                         have q56 := Cash.L.negD _ _ 6 q55 (Cash.L.negD _ _ 5 q53 (Cash.L.packD _ _ q50))
                                                                         have q58 := fun (q44 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q45) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q37 (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw)
                                                                           (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ q4 q18) _ 1 5 _ q44 q46 q56
                                                                           (@Cash.L.topD ℝ q4 q18) rfl
                                                                         have q60 := Cash.Proof.left0 _ _ _ _ _ q51 (@Cash.Proof.azl ℝ q4 q27)
                                                                         have q61 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q27 _ _ (@Cash.Proof.normAtom ℝ _ _) q48 (@Cash.Proof.ajs ℝ _ q27 _)) (And.left
                                                                           (disc t.m))
                                                                         have q62 := @Cash.Proof.cLeaf ℝ q4 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q63 := Cash.Proof.both _ _ _ _ _ _ _ q51 q62 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                         have q64 := Cash.L.negD _ _ 6 (@Cash.Proof.both ℝ _ _ _ _ q27 _ _ _ q47 (@Cash.Proof.cLeaf ℝ _ q26 _ _ rfl) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (Cash.L.negD _ _ 5 q63
                                                                           (Cash.L.packD _ _ q61))
                                                                         have q66 := fun (q59 : Cash.L.D q27 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q27)
                                                                           (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q60 (@Cash.Proof.azr ℝ q4 q29) _ 1 5 _ q59 q46 q64 (@Cash.L.topD ℝ q4 q29) rfl
                                                                         have q68 := fun (q43 : Cash.L.D q31 6) => Cash.L.Product.conflict _ _ _ q36 _ _ _ (Cash.L.refute _ _ q58) (Cash.L.refute _ _ q66) q43 rfl
                                                                         have q69 := @Cash.L.weaken ℝ _ q31 1 3 rfl (Cash.L.refute _ _ q68)
                                                                         have q70 := @Cash.Proof.cLeaf ℝ q4 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q71 := @Cash.Proof.cLeaf ℝ q4 q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         let q72 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
                                                                         have q73 := @Cash.Proof.both ℝ _ q29 q33 q72 q39 Cash.Proof.z Cash.Proof.z Cash.Proof.z q70 q71 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                         have q74 := Cash.Proof.both _ _ _ _ _ _ _ q6 q73 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                         have q76 := fun (q25 : Cash.L.D q34 3) => Cash.L.orClash _ _ _ _ q42 q69 (Cash.L.negD _ _ _ q74 q25)
                                                                         have q77 := @Cash.L.unpackD ℝ q4 q34 Cash.Proof.Kind.eq (Cash.L.refute _ _ q76)
                                                                         have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q28) rfl
                                                                         have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q32) (@Eq.refl Bool true)
                                                                         let q80 := Cash.Proof.node q72 q39
                                                                         have q81 := @Cash.Proof.mulL ℝ _ q29 q33 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q72 q39 q80 q78 q79 (@Cash.Proof.aj ℝ q4 q72 q39)
                                                                         have q82 := Cash.Proof.mulL _ _ _ _ _ _ q22 q81 (@Cash.Proof.aj ℝ q4 q11 q80)
                                                                         let q84 := Cash.Proof.pre q3 2 q26
                                                                         let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ q84
                                                                         let q86 := Cash.Proof.pre (Cash.L.Lg q85) 1 Cash.Proof.eps
                                                                         let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q86
                                                                         let q88 := Cash.Proof.pre q2 2 Cash.Proof.eps
                                                                         let q89 := Cash.Proof.leaf ⟨1, 0, 0⟩ q88
                                                                         let q90 := Cash.Proof.pre (Cash.L.Lg q89) 1 Cash.Proof.eps
                                                                         let q91 := Cash.Proof.leaf ⟨0, 1, 0⟩ q90
                                                                         let q92 := Cash.Proof.node q87 q91
                                                                         have q94 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                                         have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 rfl
                                                                         have q97 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 q3 _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ q3 _ _
                                                                           (@Cash.Proof.normAtom ℝ q4 q3) q52) (@Cash.Proof.aj ℝ _ _ _)) (And.left (And.right (mL t)))
                                                                         have q99 := fun (q96 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                                           (@Cash.L.linkAtom ℝ _ _ _) q37 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q54 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.left1 ℝ _ _ q11 q18 _ _ q15
                                                                           (@Cash.Proof.azr ℝ _ _)) _ _ 5 _ q96 (Cash.L.refute _ _ q58) (Cash.L.packD _ _ q97) (@Cash.L.topD ℝ _ _) rfl
                                                                         have q101 := fun (q93 : Cash.L.D q89 6) => Cash.L.Product.conflict _ _ _ q95 _ _ _ (Cash.L.refute _ _ q99) (Cash.L.refute _ _ q99) q93 rfl
                                                                         have q102 := Cash.Proof.preL q3 _ _ _ 2 (@Cash.Proof.epsL ℝ q4 q26)
                                                                         have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q102 rfl
                                                                         have q104 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                                         have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 rfl
                                                                         have q106 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ q3 _ (@Cash.Proof.normAtom ℝ q4 q3)) q105
                                                                         have q107 := Cash.Proof.normMul _ _ _ _ _ q106 (@Cash.Proof.normAtom ℝ q4 (discFactor t.m)) q103
                                                                         have q108 := @Cash.Proof.cLeaf ℝ q4 q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q109 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.powDouble ℝ _ q2 1 _ q89 (@Cash.Proof.normPowOne ℝ _ q2 _ (@Cash.Proof.normAtom ℝ _ q2)) q95) q108
                                                                         have q110 := Cash.Proof.normSub _ _ _ _ _ q107 q109 (@Cash.Proof.ajs ℝ _ q85 _)
                                                                         have q111 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q110 dy
                                                                         have q112 := @Cash.Proof.cLeaf ℝ q4 q88 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q113 := @Cash.Proof.cLeaf ℝ q4 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         let q114 := Cash.Proof.leaf ⟨0, 1, 0⟩ q84
                                                                         have q115 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q88) q85 q89 q114 Cash.Proof.z Cash.Proof.z Cash.Proof.z q112 q113 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                         have q116 := @Cash.Proof.cLeaf ℝ q4 q84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q117 := @Cash.Proof.both ℝ _ q89 q114 (Cash.Proof.leaf ⟨0, 1, 0⟩ q88) q85 Cash.Proof.z Cash.Proof.z Cash.Proof.z q108 q116 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                         have q118 := Cash.L.negD _ _ 6 q117 (Cash.L.negD _ _ 5 q115 (Cash.L.packD _ _ q111))
                                                                         have q119 := Cash.Proof.left0 _ _ _ _ _ q112 (@Cash.Proof.azl ℝ q4 q85)
                                                                         have q120 := @Cash.Proof.cLeaf ℝ q4 q90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         let q121 := Cash.Proof.leaf ⟨1, 0, 0⟩ q90
                                                                         have q122 := @Cash.Proof.left1 ℝ _ q87 q91 q121 Cash.Proof.z q87 q120 (@Cash.Proof.azr ℝ q4 q87)
                                                                         have q124 := fun (q83 : Cash.L.D q92 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q85)
                                                                           (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q89) q119 q122 _ _ 5 _ (@Cash.L.topD ℝ q4 q85) (Cash.L.refute _ _ q101) q118 q83 (@Eq.refl Bool true)
                                                                         have q125 := @Cash.L.unpackD ℝ q4 q92 Cash.Proof.Kind.ge (Cash.L.refute _ _ q124)
                                                                         let q127 := q3⁻¹
                                                                         let q128 := Cash.Proof.pre q127 1 Cash.Proof.eps
                                                                         let q129 := Cash.Proof.pre q2 2 q128
                                                                         let q130 := Cash.Proof.leaf ⟨1, 0, 0⟩ q129
                                                                         let q131 := Cash.Proof.pre (Cash.L.Lg q130) 1 Cash.Proof.eps
                                                                         let q132 := Cash.Proof.leaf ⟨1, 0, 0⟩ q131
                                                                         let q133 := Cash.Proof.node q132 q33
                                                                         have q134 := Cash.Proof.left1 _ _ _ _ _ q71 (@Cash.Proof.azr ℝ q4 q132)
                                                                         have q135 := Cash.Proof.preL q2 _ _ _ 2 (@Cash.Proof.epsL ℝ q4 q128)
                                                                         have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q135 rfl
                                                                         have q137 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ q2 _ (@Cash.Proof.normAtom ℝ _ q2)) q95
                                                                         have q138 := Cash.Proof.normMul _ _ _ _ _ q137 (@Cash.Proof.normAtom ℝ q4 q127) q136
                                                                         have q139 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (q2 ^ 2 :) q3) q138
                                                                         have q140 := @Cash.Proof.cLeaf ℝ q4 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q141 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.normAtom ℝ q4 (discFactor t.m)) q36
                                                                         let q142 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
                                                                         have q143 := Cash.Proof.normSub _ _ _ _ _ q139 (Cash.Proof.normNeg _ _ _ q141 q140) (@Cash.Proof.ajs ℝ q4 q130 q142)
                                                                         have q145 := @Cash.Proof.cLeaf ℝ q4 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q146 := @Cash.Proof.cLeaf ℝ q4 q129 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         let q147 := Cash.Proof.leaf ⟨0, 1, 0⟩ q129
                                                                         have q148 := @Cash.Proof.both ℝ _ q142 q130 q31 q147 Cash.Proof.z Cash.Proof.z Cash.Proof.z q145 q146 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                         have q149 := @Cash.Proof.cLeaf ℝ q4 q129 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q150 := @Cash.Proof.both ℝ _ q31 q147 q142 q130 Cash.Proof.z Cash.Proof.z Cash.Proof.z q140 q149 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                         have q152 := Cash.Proof.left0 _ _ _ _ _ q145 (@Cash.Proof.azl ℝ q4 q130)
                                                                         let q157 := Cash.Proof.node q87 q132
                                                                         have q158 := @Cash.Proof.cLeaf ℝ q4 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q159 := @Cash.Proof.left1 ℝ _ q72 q39 q33 Cash.Proof.z q72 q158 (@Cash.Proof.azr ℝ q4 q72)
                                                                         let q160 := Cash.Proof.node q91 q72
                                                                         have q161 := @Cash.Proof.right1 ℝ _ q91 q33 q80 q72 q160 q159 (@Cash.Proof.aj ℝ q4 q91 q72)
                                                                         let q162 := Cash.Proof.node q11 q157
                                                                         have q163 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q11 q157) q161 (@Cash.Proof.aj ℝ q4 q162 q160)
                                                                         let q166 := Cash.Proof.node q132 (Cash.Proof.node q91 q12)
                                                                         have q169 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 q3))
                                                                         have q177 := fun (q174 : q3 ≤ 0) => have q175 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q3 _ _ _ (@Cash.Proof.normZero ℝ _)
                                                                           (@Cash.Proof.normNeg ℝ _ q3 _ _ (@Cash.Proof.normAtom ℝ q4 q3) q52) (@Cash.Proof.azl ℝ _ _)) q174 :); have q176 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q175)
                                                                           (@Cash.L.negD ℝ _ _ _ 1 q52 (Cash.L.refute _ _ q58)) :); (Cash.L.botD _ q176 :)
                                                                         have q178 := fun (q168 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q128) 6) => have q173 := (fun (q170 : 0 < q127) =>
                                                                           have q171 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q127 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q127) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                           (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q170 :); have q172 := (Cash.L.intersect _ 1 _
                                                                           (Cash.L.packD _ _ q171) q168 :); (Cash.L.botD _ q172 :) :); (Or.elim (And.left q169) q173 q177 :)
                                                                         have q180 := fun (q167 : Cash.L.D q130 6) => Cash.L.Product.conflict _ _ _ q136 _ _ _ (Cash.L.refute _ _ q101) (Cash.L.refute _ _ q178) q167 rfl
                                                                         have q181 := @Cash.L.weaken ℝ _ q130 1 3 rfl (Cash.L.refute _ _ q180)
                                                                         have q183 := fun (q165 : Cash.L.D q166 3) => Cash.L.orClash _ _ _ _ (@Cash.L.prodLinked ℝ _ _ q89 _ q130 q121 q19 q132 _ q166
                                                                           (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q89) (@Cash.L.linkGiven ℝ _ _ _ _ q19 (@Cash.Proof.invOther ℝ _ q3 q3 _ _ (@Cash.Proof.normAtom ℝ q4 q3)
                                                                           (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.normAtom ℝ q4 q127)) (@Cash.Proof.normAtom ℝ q4 (log q3⁻¹))) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q130) q136
                                                                           (@Cash.Proof.aj ℝ _ q121 q19) (@Cash.Proof.left1 ℝ _ q132 _ _ _ q132 (@Cash.Proof.both ℝ _ q91 q12 q121 q19 _ _ _ q120 q16 (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
                                                                           (@Cash.Proof.azr ℝ q4 q132))) q181 q165
                                                                         have q184 := @Cash.L.unpackD ℝ q4 q166 Cash.Proof.Kind.eq (Cash.L.refute _ _ q183)
                                                                         have q185 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q131) (@Eq.refl Bool true)
                                                                         have q186 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q90) (@Eq.refl Bool true)
                                                                         have q187 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                                                                         let q188 := Cash.Proof.node q121 q19
                                                                         have q189 := @Cash.Proof.mulL ℝ _ q91 q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q121 q19 q188 q186 q187 (@Cash.Proof.aj ℝ q4 q121 q19)
                                                                         let q190 := Cash.Proof.leaf ⟨0, 1, 0⟩ q131
                                                                         have q191 := Cash.Proof.mulL _ _ _ _ _ _ q185 q189 (@Cash.Proof.aj ℝ q4 q190 q188)
                                                                         have q192 := @Cash.Proof.aLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                         let q193 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 2 Cash.Proof.eps)
                                                                         have q194 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                         let q195 := Cash.Proof.pre (Cash.L.Lg q193) 1 Cash.Proof.eps
                                                                         let q196 := Cash.Proof.leaf ⟨1, 0, 0⟩ q195
                                                                         have q197 := Cash.Proof.left0 _ _ _ _ _ q194 (@Cash.Proof.azl ℝ q4 q196)
                                                                         have q198 := Cash.L.sqLinked _ _ _ _ _ _ q37 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q193) q105 q192 q197
                                                                         have q199 := @Cash.Proof.cLeaf ℝ q4 q195 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q200 := Cash.Proof.both _ _ _ _ _ _ _ q194 q199 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                         have q201 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                                         have q202 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q195) rfl
                                                                         have q203 := Cash.Proof.mulL _ _ _ _ _ _ q201 q202 (@Cash.Proof.aj ℝ _ q18 _)
                                                                         have q204 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q203 (Cash.L.negD _ _ 4 q200 (Cash.L.packD _ _ q198))
                                                                         have q205 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q18 (Cash.Proof.leaf ⟨0, 1, 1⟩ q195)) Cash.Proof.Kind.eq q204
                                                                         have q206 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                                         have q207 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q195) rfl
                                                                         have q208 := Cash.Proof.mulL _ _ _ _ _ _ q206 q207 (@Cash.Proof.aj ℝ _ _ _)
                                                                         have q209 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q184 q191) (Cash.Proof.heqMul _ _ _ q205 q208) (@Cash.Proof.both ℝ _ q190 q188 _ _ _ _ _
                                                                           (@Cash.Proof.ajs ℝ _ q190 _) (@Cash.Proof.left1 ℝ _ q121 q19 _ _ _ (@Cash.Proof.aj ℝ _ q19 _) (@Cash.Proof.aj ℝ _ q121 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                         let q211 := Cash.Proof.leaf ⟨0, 1, 0⟩ q195
                                                                         let q212 := Cash.Proof.node q72 q211
                                                                         let q213 := Cash.Proof.node q87 q212
                                                                         have q214 := @Cash.Proof.cLeaf ℝ q4 q195 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q215 := Cash.Proof.both _ _ _ _ _ _ _ q38 q214 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                         let q216 := Cash.Proof.node q29 q196
                                                                         have q217 := @Cash.Proof.left1 ℝ _ q87 q212 q216 Cash.Proof.z q87 q215 (@Cash.Proof.azr ℝ q4 q87)
                                                                         have q218 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q193) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q27)
                                                                           (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q85) q103 (@Cash.Proof.ajs ℝ q4 q196 q29) q217
                                                                         have q222 := fun (q220 : Cash.L.D q193 6) => Cash.L.Product.conflict _ _ _ q105 _ _ _ (Cash.L.refute _ _ q58) (Cash.L.refute _ _ q58) q220 rfl
                                                                         have q224 := fun (q219 : Cash.L.D q85 6) => Cash.L.Product.conflict _ _ _ q103 _ _ _ (Cash.L.refute _ _ q222) (Cash.L.refute _ _ q66) q219 rfl
                                                                         have q225 := @Cash.L.weaken ℝ _ q85 1 3 rfl (Cash.L.refute _ _ q224)
                                                                         have q226 := fun (q210 : Cash.L.D q213 3) => Cash.L.orClash _ _ _ _ q218 q225 q210
                                                                         have q227 := @Cash.L.unpackD ℝ q4 q213 Cash.Proof.Kind.eq (Cash.L.refute _ _ q226)
                                                                         have q228 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q86) (@Eq.refl Bool true)
                                                                         have q229 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q28) rfl
                                                                         have q230 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q195) rfl
                                                                         have q231 := Cash.Proof.mulL _ _ _ _ _ _ q229 q230 (@Cash.Proof.aj ℝ q4 q29 q196)
                                                                         let q232 := Cash.Proof.leaf ⟨0, 1, 0⟩ q86
                                                                         have q233 := Cash.Proof.mulL _ _ _ _ _ _ q228 q231 (@Cash.Proof.aj ℝ q4 q232 q216)
                                                                         let q234 := Cash.Proof.leaf ⟨2, 0, 0⟩ q5
                                                                         let q235 := Cash.Proof.node q232 q190
                                                                         have q236 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q190 q232) (@Cash.Proof.aj ℝ q4 q234 q235)
                                                                         have q237 := @Cash.Proof.left1 ℝ _ q19 q211 q196 Cash.Proof.z q19 q214 (@Cash.Proof.azr ℝ q4 q19)
                                                                         let q238 := Cash.Proof.node q121 q29
                                                                         have q239 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q121 q29) q237 (@Cash.Proof.aj ℝ q4 q238 q19)
                                                                         let q240 := Cash.Proof.node q234 q235
                                                                         let q241 := Cash.Proof.node q238 q19
                                                                         have q242 := Cash.Proof.both _ _ _ _ _ _ _ q236 q239 (@Cash.Proof.aj ℝ q4 q240 q241)
                                                                         have q243 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q209 (Cash.Proof.heqMul _ _ _ q227 q233) q242
                                                                         have q244 := @Cash.Proof.aLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q245 := @Cash.Proof.cLeaf ℝ q4 q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q246 := @Cash.Proof.cLeaf ℝ q4 q131 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q247 := @Cash.Proof.both ℝ _ q87 q132 q232 q190 Cash.Proof.z Cash.Proof.z Cash.Proof.z q245 q246 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                         have q248 := @Cash.Proof.both ℝ _ q11 q157 q234 q235 q18 Cash.Proof.z q18 q244 q247 (@Cash.Proof.azr ℝ q4 q18)
                                                                         have q249 := Cash.Proof.both _ _ _ _ _ _ _ q120 q38 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                         have q250 := @Cash.Proof.right0 ℝ _ q238 q19 q160 Cash.Proof.z q19 q249 (@Cash.Proof.azl ℝ q4 q19)
                                                                         have q251 := @Cash.Proof.both ℝ _ q162 q160 q240 q241 q18 q19 q20 q248 q250 (@Cash.Proof.aj ℝ q4 q18 q19)
                                                                         have q254 := fun (q1 : (¬q2 ^ 2 / q3 ≤ q3 * discFactor t.m :)) => have q144 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q143 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                                           have q151 := (Cash.L.negD _ _ 2 q150 (Cash.L.negD _ _ 1 q148 (Cash.L.packD _ _ q144)) :); have q154 := (fun (q126 : Cash.L.D q133 6) =>
                                                                           Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q130) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q31) q152 q134 _ _ 1 _
                                                                           (@Cash.L.topD ℝ q4 q130) (Cash.L.refute _ _ q68) q151 q126 (@Eq.refl Bool true) :); have q155 := (@Cash.L.unpackD ℝ q4 q133 Cash.Proof.Kind.gt
                                                                           (Cash.L.refute _ _ q154) :); have q156 := (Cash.Proof.hadd _ _ _ _ _ q125 q155 (@Cash.Proof.both ℝ _ q87 q91 q132 q33 _ _ _ (@Cash.Proof.aj ℝ _ q87 q132)
                                                                           (@Cash.Proof.aj ℝ _ q91 q33) (@Cash.Proof.aj ℝ _ _ _)) :); have q164 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q77 q82) q156 q163 :);
                                                                           have q252 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q164 q243 q251 :); have q253 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                                                           (Cash.Proof.heqMul _ _ _ q21 q24) q252 q17 :); (Cash.Proof.hfalse q253 :)
                                                                         exact Classical.byContradiction q254)
  rw [t.height_cost]
  apply mul_le_mul_of_nonneg_left _ (by (set_option backward.isDefEq.respectTransparency false in
                                         let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                         have q3 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                           (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q2 t.m)
                                         have q4 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                           (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (Band.mu_pos (high t))
                                         have q5 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Band.mu (high t)) 1 Cash.Proof.eps)
                                         have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast t.m) _ _ _ 1 q5) rfl
                                         have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast t.m)) (@Cash.Proof.normAtom ℝ q2 (Band.mu (high t))) q6
                                         have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast t.m) 1 (Cash.Proof.pre (Band.mu (high t)) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q7 q8) (@Cash.Proof.azl ℝ _ _)
                                         have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast t.m) 1 (Cash.Proof.pre (Band.mu (high t)) 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q13 := fun (q1 : ¬0 ≤ Nat.cast t.m * Band.mu (high t)) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 (Cash.Proof.negLE _ _ _ q1) :);
                                           (Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preL ℝ _ _ _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) 5 1 2 (Cash.L.packD _ _ q3) (Cash.L.packD _ _ q4)
                                              (Cash.L.negD _ _ 1 q11 (Cash.L.packD _ _ q10)) rfl :)
                                         exact Classical.byContradiction q13))
  apply (add_le_add ((le_div_iff₀' (by (set_option backward.isDefEq.respectTransparency false in
                                        let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                        let q4 : ℝ := Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps
                                        let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                                        have q6 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q7 := Cash.Proof.left0 _ _ _ _ _ q6 (@Cash.Proof.azl ℝ q3 q5)
                                        have q8 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                                        have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q9
                                        have q11 := @Cash.Proof.ajs ℝ q3 q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                        have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.m)) q10 q11
                                        have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (And.left (mL t))
                                        have q14 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q15 := Cash.Proof.both _ _ _ _ _ _ _ q6 q14 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                        have q16 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q17 := Cash.Proof.both _ _ _ _ _ _ _ q9 q16 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                        have q18 := Cash.L.negD _ _ 6 q17 (Cash.L.negD _ _ 5 q15 (Cash.L.packD _ _ q13))
                                        have q20 := fun (q2 : Cash.L.D q5 (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q5) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q7
                                          (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q2 q8 q18 (@Cash.L.topD ℝ _ _) rfl
                                        have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                          (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q3 t.L)
                                        let q22 : ℝ := Cash.Proof.pre (Nat.cast t.L) 1 Cash.Proof.eps
                                        have q23 := @Cash.Proof.cLeaf ℝ q3 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q24 := @Cash.Proof.cLeaf ℝ q3 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.L)) q24
                                        have q26 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q22)
                                        have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q25 q26
                                        have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.L)) (@Cash.Proof.normNeg ℝ _ _ q5 _ (@Cash.Proof.normAtom ℝ q3
                                          (Nat.cast t.m)) q14) (@Cash.Proof.ajs ℝ _ _ _)) (Lm t)
                                        have q31 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ q5 _ _ _ _ q16 q24 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (Cash.L.packD _ _ q30)
                                        let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
                                        have q33 := @Cash.Proof.left1 ℝ _ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q22) q32 Cash.Proof.z q5 q23 (@Cash.Proof.azr ℝ q3 q5)
                                        let q34 := Cash.Proof.pre (Cash.L.Lg q32) 1 Cash.Proof.eps
                                        have q35 := @Cash.Proof.cLeaf ℝ q3 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        let q36 := Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps
                                        let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
                                        have q38 := Cash.Proof.left0 _ _ _ _ _ q35 (@Cash.Proof.azl ℝ q3 q37)
                                        have q39 := @Cash.Proof.cLeaf ℝ q3 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q40 := @Cash.Proof.cLeaf ℝ q3 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
                                        let q42 := Cash.Proof.leaf ⟨0, 1, 0⟩ q36
                                        have q43 := @Cash.Proof.both ℝ _ q41 q42 (Cash.Proof.leaf ⟨0, 1, 0⟩ q34) q37 Cash.Proof.z Cash.Proof.z Cash.Proof.z q39 q40 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                        have q44 := Cash.L.negD _ _ _ q43 (@Cash.L.topD ℝ q3 (Cash.Proof.node q41 q42))
                                        have q46 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast t.L))) => have q28 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 (Cash.Proof.negLT _ _ _ q1) :); have q29 := (Cash.L.intersect _ 5 6
                                          (Cash.L.packD _ _ q21) (Cash.L.negD _ _ 5 q23 (Cash.L.packD _ _ q28)) :);
                                          (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q5) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q32) q33 q38 _ _ 6 7 (Cash.L.refute _ _ q20) q29 q31 q44
                                             (@Eq.refl Bool true) :)
                                        exact Classical.byContradiction q46))).mp e)
    (mul_le_mul_of_nonneg_left c (by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                      have q3 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                                        (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q2 t.L)
                                      have q5 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 (q t)))
                                      have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (q t) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (q t)) q11
                                      have q13 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (q t) 1 Cash.Proof.eps))
                                      have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q12 q13
                                      have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                      have q17 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (q t) 1 Cash.Proof.eps))
                                      have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (q t)) q16 q17
                                      have q19 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 (And.left (rate t))
                                      have q21 := fun (q10 : q t ≤ 0) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 q10 :); have q20 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q15) (Cash.L.negD _ _ 1 q11
                                        (Cash.L.packD _ _ q19)) :); (Cash.L.botD _ q20 :)
                                      have q22 := fun (q4 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (q t)⁻¹ 1 Cash.Proof.eps)) 6) => have q9 := (fun (q6 : 0 < (q t)⁻¹) => have q7 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                        (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q6 :); (Cash.L.botD _
                                        (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q7) q4) :) :); (Or.elim (And.left q5) q9 q21 :)
                                      have q23 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (q t)⁻¹ 1 Cash.Proof.eps)
                                      have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast t.L) _ _ _ 1 q23) rfl
                                      have q25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast t.L)) (@Cash.Proof.normAtom ℝ q2 ((q t)⁻¹)) q24
                                      have q26 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (Nat.cast t.L) (q t)) q25
                                      have q27 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast t.L) 1 (Cash.Proof.pre (q t)⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q26 q27) (@Cash.Proof.azl ℝ _ _)
                                      have q30 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast t.L) 1 (Cash.Proof.pre (q t)⁻¹ 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q32 := fun (q1 : ¬0 ≤ Nat.cast t.L / q t) => have q29 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q28 (Cash.Proof.negLE _ _ _ q1) :);
                                        (Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preL ℝ _ _ _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) 5 _ 2 (Cash.L.packD _ _ q3) (Cash.L.refute _ _ q22)
                                           (Cash.L.negD _ _ 1 q30 (Cash.L.packD _ _ q29)) rfl :)
                                      exact Classical.byContradiction q32)))).trans
  rw [load,mul_add D,mul_add (t.L/t.q),mul_add (t.L/t.q),mul_add (t.m:ℝ)]
  have rd : (t.L/t.q)*(t.p * (rdLog K/2)) ≤
      t.m * (discFactor t.m * (rdLog K/2)) := by
    rw [←mul_assoc,←mul_assoc (t.m:ℝ)]
    exact mul_le_mul_of_nonneg_right val (by (set_option backward.isDefEq.respectTransparency false in
                                              rename_i qi1 qi2
                                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                              have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@rdLog_nonneg _ _ qi2)
                                              let q5 := Cash.Proof.pre (rdLog K) 1 Cash.Proof.eps
                                              have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                                              have q7 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                              have q8 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                              have q9 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q8
                                              have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                                              have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rdLog K)) q9 q10
                                              have q12 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (rdLog K) 2) q11
                                              have q13 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                              have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q12 q13) (@Cash.Proof.azl ℝ _ _)
                                              have q18 := fun (q1 : ¬0 ≤ rdLog K / 2) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 (Cash.Proof.negLE _ _ _ q1) :); have q16 := (Cash.L.posScaleD _ _ _ 2
                                                (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q6 (Cash.L.negD _ _ 1 q7 (Cash.L.packD _ _ q15)) :); (Cash.L.botD _ (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ q4) q16) :)
                                              exact Classical.byContradiction q18))
  have lg : (t.L/t.q)*(D * (t.p * log (3/t.p))) ≤
      t.m * (paint D * log (2/ℓ)) := by
    unfold paint
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : ℝ := Nat.cast t.L
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
     let q4 := log (3 / p t)
     let q5 : ℝ := Nat.cast t.m
     have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99999998)
     have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q9 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q10 := Cash.Proof.pre (discFactor t.m) 1 Cash.Proof.eps
     let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
     let q12 := Cash.Proof.pre (Cash.L.Lg q11) 1 Cash.Proof.eps
     let q13 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ q12)
     have q14 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
     have q15 := Cash.Proof.left0 _ _ _ _ _ q14 (@Cash.Proof.azl ℝ q9 q11)
     have q17 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q18 := Cash.Proof.left0 _ _ _ _ _ q17 (@Cash.Proof.azl ℝ q9 q11)
     have q19 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 0⟩) rfl)
     have q20 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q9) q20
     have q22 := @Cash.Proof.ajs ℝ q9 q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (discFactor t.m)) q21 q22
     have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 (And.left (disc t.m))
     have q25 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q26 := Cash.Proof.both _ _ _ _ _ _ _ q17 q25 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q27 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q28 := Cash.Proof.both _ _ _ _ _ _ _ q20 q27 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q29 := Cash.L.negD _ _ 6 q28 (Cash.L.negD _ _ 5 q26 (Cash.L.packD _ _ q24))
     have q31 := fun (q16 : Cash.L.D q11 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q11) (@Cash.L.linkOne ℝ q9 Cash.L.Rules.realLaw) q18 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q16 q19 q29
       (@Cash.L.topD ℝ _ _) rfl
     have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q33 := @Cash.L.topD ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have q34 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q9 (⟨4, 0, 0⟩) rfl) q32 q33
     have q35 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 4) (@Cash.Proof.normNeg ℝ _ _ q11 _ (@Cash.Proof.normAtom ℝ q9 (discFactor t.m)) q25) (@Cash.Proof.aj ℝ _ _ _))
       (And.right (disc t.m))
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q9 q10) rfl
     have q38 := Cash.Proof.mulL _ _ _ _ _ _ q36 q37 (@Cash.Proof.aj ℝ _ _ _)
     have q39 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 3⟩) rfl) q38 (Cash.L.packD _ _ q35)
     have q40 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
     have q41 := Cash.Proof.both _ _ _ _ _ _ _ q20 q40 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q10) rfl
     have q44 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 4, 0⟩ Cash.Proof.eps) q11
     have q45 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q9 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q42 q43 q44) (Cash.L.negD _ _ _ q41 q39)
     have q46 := @Cash.Proof.epsR ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q46 rfl
     have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q12) rfl
     have q49 := Cash.Proof.mulL _ _ _ _ _ _ q47 q48 (@Cash.Proof.aj ℝ _ _ _)
     have q50 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q51 := @Cash.Proof.cLeaf ℝ q9 q12 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q52 := Cash.Proof.both _ _ _ _ _ _ _ q50 q51 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q54 := @Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
     have q55 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q56 := @Cash.Proof.aLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q57 := Cash.L.assemble _ _ _ _ _ _ q54 q54 (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) q55 q56
     have q58 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
     have q60 := Cash.Proof.left0 _ _ _ _ _ q58 (@Cash.Proof.azl ℝ q9 q59)
     have q62 := fun (q8 : Cash.L.D q13 2) => have q53 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) q49 (Cash.L.negD _ _ _ q52 q8) :);
       (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q11) q57 q15 q60 _ _ _ _ (Cash.L.refute _ _ q31) q34 q45 q53 (@Eq.refl Bool true) :)
     have q63 := @Cash.L.unpackD ℝ q9 q13 Cash.Proof.Kind.ge (Cash.L.refute _ _ q62)
     have q64 := @Cash.Proof.hpos ℝ q9 (⟨100000000, 0, 69314718⟩) rfl
     have q65 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q66 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
     have q67 := Cash.L.log2Upper _ _ q54 (Cash.Proof.left1 _ _ _ _ _ q65 q66)
     have q68 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q69 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q46 rfl
     have q70 := Cash.Proof.mulL _ _ _ _ _ _ q68 q69 (@Cash.Proof.aj ℝ _ _ _)
     have q71 := Cash.L.posScaleD _ _ _ 1 q64 q70 (Cash.L.packD _ _ q67)
     have q72 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q71
     have q73 := @Cash.Proof.hpos ℝ q9 (⟨1063672538875453469259, 0, 2083324999999⟩) rfl
     have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1063672538875453469259, 0, 2083324999999⟩) (⟨1063672538875453469259, 0, 2083324999999⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1063672538875453469259, 0, 2083324999999⟩) (⟨0, 61382203042644, 83332⟩) q46 rfl
     have q76 := Cash.Proof.mulL _ _ _ _ _ _ q74 q75 (@Cash.Proof.aj ℝ _ _ _)
     let q78 := (q t)⁻¹
     let q79 := Cash.Proof.pre (p t) 1 Cash.Proof.eps
     let q80 := Cash.Proof.pre q2 1 (Cash.Proof.pre q78 1 q79)
     let q81 := Cash.Proof.leaf ⟨1, 0, 0⟩ q80
     let q82 := Cash.Proof.pre (Cash.L.Lg q81) 1 Cash.Proof.eps
     let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q82
     let q84 := Cash.Proof.pre q78 1 Cash.Proof.eps
     let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q84)
     let q86 := Cash.Proof.pre (Cash.L.Lg q85) 1 Cash.Proof.eps
     let q87 := Cash.Proof.pre (log (p t)) 1 Cash.Proof.eps
     let q88 := Cash.Proof.node q83 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q86) (Cash.Proof.leaf ⟨0, 1, 0⟩ q87))
     have q89 := Cash.Proof.preL q78 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q79)
     have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q89) (@Eq.refl Bool true)
     have q91 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q9 (p t)) (@Cash.Proof.normAtom ℝ q9 (log (p t)))
     let q92 := Cash.Proof.leaf ⟨1, 0, 0⟩ q86
     have q93 := @Cash.Proof.aj ℝ q9 q92 (Cash.Proof.leaf ⟨1, 0, 0⟩ q87)
     have q94 := @Cash.Proof.cLeaf ℝ q9 q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q95 := @Cash.Proof.cLeaf ℝ q9 q87 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q96 := Cash.Proof.both _ _ _ _ _ _ _ q94 q95 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q97 := Cash.Proof.left1 _ _ _ _ _ q96 (@Cash.Proof.azr ℝ q9 q83)
     have q98 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q85) q91 (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q81) q90 q93 q97
     let q102 := Cash.Proof.pre q2 1 Cash.Proof.eps
     let q103 := Cash.Proof.leaf ⟨1, 0, 0⟩ q102
     let q105 := Cash.Proof.pre q5 1 Cash.Proof.eps
     let q106 := Cash.Proof.leaf ⟨1, 0, 0⟩ q105
     have q107 := Cash.Proof.left0 _ _ _ _ _ q17 (@Cash.Proof.azl ℝ q9 q106)
     have q108 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ q106 _ _ (@Cash.Proof.normAtom ℝ _ q5) q21 (@Cash.Proof.ajs ℝ _ q106 _)) (And.left (mL t))
     have q109 := @Cash.Proof.cLeaf ℝ q9 q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q110 := Cash.Proof.both _ _ _ _ _ _ _ q17 q109 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q111 := @Cash.Proof.cLeaf ℝ q9 q105 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q112 := Cash.Proof.both _ _ _ _ _ _ _ q20 q111 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q113 := Cash.L.negD _ _ 6 q112 (Cash.L.negD _ _ 5 q110 (Cash.L.packD _ _ q108))
     have q115 := fun (q104 : Cash.L.D q106 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q106) (@Cash.L.linkOne ℝ q9 Cash.L.Rules.realLaw) q107 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q104 q19 q113
       (@Cash.L.topD ℝ _ _) rfl
     have q116 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 q5 q103 _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ q5 q106 _ (@Cash.Proof.normAtom ℝ _ q5) q109) (@Cash.Proof.ajs ℝ _ q103 _))
       (And.left (And.right (mL t)))
     have q117 := @Cash.Proof.cLeaf ℝ q9 q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q118 := Cash.Proof.both _ _ _ _ _ _ _ q111 q117 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q119 := @Cash.Proof.cLeaf ℝ q9 q102 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q120 := Cash.Proof.both _ _ _ _ _ _ _ q109 q119 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q121 := Cash.L.negD _ _ 6 q120 (Cash.L.negD _ _ 5 q118 (Cash.L.packD _ _ q116))
     have q122 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q105) q103 q106 Cash.Proof.z q103 q111 (@Cash.Proof.azl ℝ q9 q103)
     let q123 := Cash.Proof.pre (Cash.L.Lg q106) 1 Cash.Proof.eps
     have q124 := @Cash.Proof.cLeaf ℝ q9 q123 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q125 := Cash.Proof.pre (Cash.L.Lg q103) 1 Cash.Proof.eps
     let q126 := Cash.Proof.leaf ⟨1, 0, 0⟩ q125
     have q127 := Cash.Proof.left0 _ _ _ _ _ q124 (@Cash.Proof.azl ℝ q9 q126)
     have q128 := @Cash.Proof.cLeaf ℝ q9 q123 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q129 := @Cash.Proof.cLeaf ℝ q9 q125 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q130 := Cash.Proof.leaf ⟨1, 0, 0⟩ q123
     let q131 := Cash.Proof.leaf ⟨0, 1, 0⟩ q125
     have q132 := @Cash.Proof.both ℝ _ q130 q131 (Cash.Proof.leaf ⟨0, 1, 0⟩ q123) q126 Cash.Proof.z Cash.Proof.z Cash.Proof.z q128 q129 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q133 := Cash.L.negD _ _ _ q132 (@Cash.L.topD ℝ q9 (Cash.Proof.node q130 q131))
     have q135 := fun (q101 : Cash.L.D q103 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q103) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q106) q122 q127 _ _ 5 7 q101
       (Cash.L.refute _ _ q115) q121 q133 (@Eq.refl Bool true)
     have q137 := And.right (And.right (@Cash.Rules.inv_rule ℝ q9 (q t)))
     have q143 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (q t) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q144 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 (q t)) q143
     have q145 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (q t) 1 Cash.Proof.eps))
     have q146 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q9) q144 q145
     have q148 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q9) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q149 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (q t) 1 Cash.Proof.eps))
     have q150 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (q t)) q148 q149
     have q151 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q150 (And.left (rate t))
     have q153 := fun (q142 : q t ≤ 0) => have q147 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q146 q142 :); have q152 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q147) (Cash.L.negD _ _ 1 q143 (Cash.L.packD _ _ q151)) :);
       (Cash.L.botD _ q152 :)
     have q154 := fun (q136 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q84) 6) => have q141 := (fun (q138 : 0 < q78) => have q139 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q78 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q78)
       (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q138 :); have q140 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q139) q136 :); (Cash.L.botD _ q140 :) :);
       (Or.elim (And.left q137) q141 q153 :)
     have q155 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q84)
     have q156 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q155 rfl
     have q158 := fun (q100 : Cash.L.D q85 6) => Cash.L.Product.conflict _ _ _ q156 _ _ _ (Cash.L.refute _ _ q135) (Cash.L.refute _ _ q154) q100 (@Eq.refl Bool true)
     have q159 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q79)
     have q160 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (p t)) q148 q159
     have q161 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q160 (And.left (price t))
     have q163 := fun (q99 : Cash.L.D q81 6) => Cash.L.Product.conflict _ _ _ q90 _ 1 _ (Cash.L.refute _ _ q158) (Cash.L.packD _ _ q161) q99 rfl
     have q164 := @Cash.L.weaken ℝ _ q81 1 3 rfl (Cash.L.refute _ _ q163)
     have q165 := fun (q77 : Cash.L.D q88 3) => Cash.L.orClash _ _ _ _ q98 q164 q77
     have q166 := @Cash.L.unpackD ℝ q9 q88 Cash.Proof.Kind.eq (Cash.L.refute _ _ q165)
     have q167 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q82) rfl
     have q168 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q86) rfl
     have q169 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q87) rfl
     have q170 := Cash.Proof.mulL _ _ _ _ _ _ q168 q169 (@Cash.Proof.aj ℝ _ _ _)
     let q171 := Cash.Proof.leaf ⟨1, 0, 1⟩ q82
     let q172 := Cash.Proof.leaf ⟨0, 1, 1⟩ q86
     have q173 := @Cash.Proof.aj ℝ q9 q171 (Cash.Proof.node q172 (Cash.Proof.leaf ⟨0, 1, 1⟩ q87))
     have q174 := Cash.Proof.heqMul _ _ _ q166 (Cash.Proof.mulL _ _ _ _ _ _ q167 q170 q173)
     let q176 := Cash.Proof.pre (log (2 / ℓ)) 1 Cash.Proof.eps
     let q177 := Cash.Proof.pre D 1 q176
     let q178 := Cash.Proof.leaf ⟨100000000, 0, 0⟩ q177
     let q179 := Cash.Proof.pre (Cash.L.Lg q178) 1 Cash.Proof.eps
     let q180 := Cash.Proof.leaf ⟨1, 0, 0⟩ q179
     let q181 := Cash.Proof.pre D 1 Cash.Proof.eps
     let q182 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨100000000, 0, 0⟩ q181)) 1 Cash.Proof.eps
     let q183 := Cash.Proof.leaf ⟨1, 0, 0⟩ q176
     let q184 := Cash.Proof.pre (Cash.L.Lg q183) 1 Cash.Proof.eps
     let q185 := Cash.Proof.node q180 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q182) (Cash.Proof.leaf ⟨0, 1, 0⟩ q184))
     have q186 := @Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨100000000, 0, 0⟩ q181)
     have q187 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q176)
     have q188 := Cash.Proof.mLeaf _ _ _ (⟨100000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) q187 rfl
     let q189 := Cash.Proof.leaf ⟨1, 0, 0⟩ q182
     let q190 := Cash.Proof.leaf ⟨1, 0, 0⟩ q184
     have q191 := @Cash.Proof.cLeaf ℝ q9 q182 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q192 := @Cash.Proof.cLeaf ℝ q9 q184 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q193 := Cash.Proof.both _ _ _ _ _ _ _ q191 q192 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q194 := Cash.Proof.left1 _ _ _ _ _ q193 (@Cash.Proof.azr ℝ q9 q180)
     have q195 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q186 (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q183) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q178) q188 (@Cash.Proof.aj ℝ q9 q189 q190) q194
     have q196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q177) rfl
     let q198 := Cash.Proof.leaf ⟨1, 0, 0⟩ q177
     have q199 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q187 rfl
     let q201 := Cash.Proof.leaf ⟨1, 0, 0⟩ q181
     have q202 := Cash.Proof.left0 _ _ _ _ _ q17 (@Cash.Proof.azl ℝ q9 q201)
     have q203 := @Cash.Proof.cLeaf ℝ q9 q181 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q204 := Cash.Proof.both _ _ _ _ _ _ _ q20 q203 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q205 := @Cash.Proof.cLeaf ℝ q9 q181 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q206 := Cash.Proof.both _ _ _ _ _ _ _ q17 q205 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q207 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ D _ q201 _ _ (@Cash.Proof.normAtom ℝ _ D) q21 (@Cash.Proof.ajs ℝ _ q201 _)) d
     have q208 := Cash.L.negD _ _ 6 q204 (Cash.L.negD _ _ 5 q206 (Cash.L.packD _ _ q207))
     have q210 := fun (q200 : Cash.L.D q201 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q201) (@Cash.L.linkOne ℝ q9 Cash.L.Rules.realLaw) q202 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q200 q19 q208
       (@Cash.L.topD ℝ _ _) rfl
     let q212 := Cash.Proof.pre (log ℓ) 1 Cash.Proof.eps
     have q213 := @Cash.Proof.cLeaf ℝ q9 q212 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q215 := Cash.Proof.leaf ⟨1, 0, 0⟩ q212
     have q216 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q9 ℓ) (@Cash.Proof.normAtom ℝ q9 (log ℓ))
     let q217 := Cash.Proof.pre ℓ 1 Cash.Proof.eps
     have q218 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q217)
     have q219 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q217)
     have q220 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 ℓ) q148 q219
     have q221 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q220 l
     have q222 := @Cash.Proof.cLeaf ℝ q9 q217 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q223 := Cash.Proof.both _ _ _ _ _ _ _ q20 q222 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q224 := @Cash.Proof.cLeaf ℝ q9 q217 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q225 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 ℓ) q224
     have q226 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q217)
     have q227 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q9) q225 q226
     have q228 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q227 r
     have q230 := fun (q214 : Cash.L.D q215 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q216 (@Cash.L.linkOne ℝ q9 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q17 q218) (@Cash.Proof.azr ℝ q9 q215) 1 _ 6 _ (Cash.L.packD _ _ q221) q33
       (Cash.L.negD _ _ 5 q223 (Cash.L.packD _ _ q228)) q214 rfl
     have q231 := @Cash.L.unpackD ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q212) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q213 (Cash.L.refute _ _ q230))
     let q233 := Cash.Proof.pre (log ℓ⁻¹) 1 Cash.Proof.eps
     let q234 := Cash.Proof.leaf ⟨0, 1, 0⟩ q233
     let q235 := Cash.Proof.node (Cash.Proof.node q183 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q234
     have q236 := @Cash.Proof.epsL ℝ q9 (Cash.Proof.pre ℓ⁻¹ 1 Cash.Proof.eps)
     have q237 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q236 rfl
     have q238 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q9 2) (@Cash.Proof.normAtom ℝ q9 (ℓ⁻¹)) q237
     have q239 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q9 2 ℓ) q238) (@Cash.Proof.normAtom ℝ q9 (log (2 / ℓ)))
     have q240 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q9 ℓ) (@Cash.Proof.normAtom ℝ q9 ℓ) (@Cash.Proof.normAtom ℝ q9 (ℓ⁻¹))
     have q241 := Cash.L.linkGiven _ _ _ q240 (@Cash.Proof.normAtom ℝ q9 (log ℓ⁻¹))
     have q242 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q233)
     have q243 := @Cash.Proof.cLeaf ℝ q9 q233 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q244 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q183 _ _ _ q183 q65 (@Cash.Proof.azr ℝ _ q183)) q243 (@Cash.Proof.azr ℝ q9 q183)
     have q245 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q54 q241 q239 q237 q242 q244
     have q246 := @Cash.Proof.epsR ℝ q9 (Cash.Proof.pre ℓ⁻¹ 1 Cash.Proof.eps)
     have q247 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q246 rfl
     let q249 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ℓ⁻¹ 1 Cash.Proof.eps)
     have q250 := And.right (And.right (@Cash.Rules.inv_rule ℝ q9 ℓ))
     have q252 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q9) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q253 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (ℓ⁻¹)) q252 (@Cash.Proof.azr ℝ q9 q249)
     have q258 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q217)
     have q259 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q9) q225 q258
     have q262 := fun (q257 : ℓ ≤ 0) => have q260 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q259 q257 :); have q261 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q260) (Cash.L.negD _ _ 1 q224 (Cash.L.packD _ _ q221)) :);
       (Cash.L.botD _ q261 :)
     have q263 := fun (q248 : Cash.L.D q249 6) => have q256 := (fun (q251 : 0 < ℓ⁻¹) => have q254 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q253 q251 :); have q255 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q254) q248 :);
       (Cash.L.botD _ q255 :) :); (Or.elim (And.left q250) q256 q262 :)
     have q264 := @Cash.L.weaken ℝ _ q249 1 3 rfl (Cash.L.refute _ _ q263)
     have q265 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) q247 q264
     have q266 := fun (q232 : Cash.L.D q235 3) => Cash.L.orClash _ _ _ _ q245 q265 q232
     have q267 := @Cash.L.unpackD ℝ q9 q235 Cash.Proof.Kind.eq (Cash.L.refute _ _ q266)
     have q268 := @Cash.Proof.hpos ℝ q9 (⟨50000000, 0, 34657358⟩) rfl
     have q269 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
     have q270 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q271 := Cash.L.log2Lower _ _ q54 (Cash.Proof.left0 _ _ _ _ _ q269 q270)
     have q272 := Cash.Proof.both _ _ _ _ _ _ _ q269 q50 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q273 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q274 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q46 rfl
     have q275 := Cash.Proof.mulL _ _ _ _ _ _ q273 q274 (@Cash.Proof.aj ℝ _ _ _)
     have q276 := Cash.L.posScaleD _ _ _ 2 q268 q275 (Cash.L.negD _ _ 1 q272 (Cash.L.packD _ _ q271))
     have q277 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
     have q278 := Cash.Proof.both _ _ _ _ _ _ _ q20 q277 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q279 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q278 q276)
     have q280 := @Cash.Proof.hpos ℝ q9 (⟨2402265100367121, 0, 49999999⟩) rfl
     have q281 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨0, 2402265100367121, 49999999⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q282 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨69314719, 0, 0⟩) q46 rfl
     have q283 := Cash.Proof.mulL _ _ _ _ _ _ q281 q282 (@Cash.Proof.aj ℝ _ _ _)
     have q284 := @Cash.Proof.aLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨69314719, 0, 0⟩) (⟨69314718, 0, 0⟩) rfl
     have q285 := Cash.Proof.left1 _ _ _ _ _ q284 (@Cash.Proof.aj ℝ _ q183 _)
     let q286 := Cash.Proof.node q183 (Cash.Proof.leaf ⟨69314718, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q287 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 2402265100367121, 49999999⟩ Cash.Proof.eps) q286
     have q288 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2402265100367121, 49999999⟩ Cash.Proof.eps) q286) q234
     have q289 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q285 q287) q288
     have q290 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q267 (Cash.Proof.hmul _ _ _ _ _ q279 q280 q283) q289
     have q291 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨2402265100367121, 0, 49999999⟩) (⟨0, 2402265100367121, 49999999⟩) rfl
     have q292 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 69314718, 0⟩) (⟨69314718, 0, 0⟩) rfl
     have q293 := Cash.Proof.right1 _ _ _ _ _ q292 (@Cash.Proof.azr ℝ q9 q183)
     have q294 := Cash.Proof.both _ _ _ _ _ _ _ q291 q293 (@Cash.Proof.azl ℝ q9 q183)
     have q295 := Cash.Proof.right0 _ _ _ _ _ q294 (@Cash.Proof.aj ℝ q9 q183 q234)
     have q296 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨2402265100367121, 0, 49999999⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q297 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨0, 69314718, 0⟩) q46 rfl
     have q298 := Cash.Proof.mulL _ _ _ _ _ _ q296 q297 (@Cash.Proof.aj ℝ _ _ _)
     have q299 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q72 q280 q298) q290 q295
     let q300 := Cash.Proof.leaf ⟨0, 1, 0⟩ q176
     have q302 := @Cash.Proof.cLeaf ℝ q9 q176 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q303 := @Cash.Proof.left0 ℝ _ q183 q234 q300 Cash.Proof.z q234 q302 (@Cash.Proof.azl ℝ q9 q234)
     have q305 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 (log ℓ)) q213
     have q306 := @Cash.Proof.ajs ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q212) q234
     have q307 := @Cash.Proof.cLeaf ℝ q9 q233 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q308 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 (log ℓ⁻¹)) q307
     have q309 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q305 q308 q306) (And.right (And.right (Cash.L.Rules.inv ℓ)))
     have q310 := @Cash.Proof.cLeaf ℝ q9 q212 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q311 := Cash.Proof.both _ _ _ _ _ _ _ q243 q310 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q312 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q233) q215) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q311 (Cash.L.packD _ _ q309))
     have q315 := fun (q211 : Cash.L.D q183 6) => have q301 := (@Cash.L.unpackD ℝ q9 q300 Cash.Proof.Kind.ge (@Cash.L.negD ℝ _ q183 _ 6 (@Cash.Proof.cLeaf ℝ _ q176 _ _ (@Eq.refl Bool true)) q211) :);
       have q304 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q299 q301 q303 :); have q313 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q304 q312 (@Cash.Proof.right0 ℝ _ _ q215 q234 _ q215 q243 (@Cash.Proof.azl ℝ _ q215)) :);
       have q314 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q231 q313 q310 :); (Cash.Proof.hfalse q314 :)
     have q317 := fun (q197 : Cash.L.D q198 6) => Cash.L.Product.conflict _ _ _ q199 _ _ _ (Cash.L.refute _ _ q210) (Cash.L.refute _ _ q315) q197 rfl
     have q318 := @Cash.L.weaken ℝ _ q198 1 3 rfl (Cash.L.refute _ _ q317)
     have q319 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q9 (⟨100000000, 0, 0⟩) rfl) q196 q318
     have q320 := fun (q175 : Cash.L.D q185 3) => Cash.L.orClash _ _ _ _ q195 q319 q175
     have q321 := @Cash.L.unpackD ℝ q9 q185 Cash.Proof.Kind.eq (Cash.L.refute _ _ q320)
     have q322 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q179) (@Eq.refl Bool true)
     have q323 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q182) rfl
     have q324 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q184) rfl
     have q325 := Cash.Proof.mulL _ _ _ _ _ _ q323 q324 (@Cash.Proof.aj ℝ _ _ _)
     let q326 := Cash.Proof.leaf ⟨1, 0, 1⟩ q179
     let q327 := Cash.Proof.leaf ⟨0, 1, 1⟩ q182
     let q328 := Cash.Proof.leaf ⟨0, 1, 1⟩ q184
     have q329 := @Cash.Proof.aj ℝ q9 q326 (Cash.Proof.node q327 q328)
     have q330 := Cash.Proof.heqMul _ _ _ q321 (Cash.Proof.mulL _ _ _ _ _ _ q322 q325 q329)
     have q331 := Cash.Proof.hadd _ _ _ _ _ q174 q330 (@Cash.Proof.both ℝ _ q171 _ q326 _ _ _ _ (@Cash.Proof.aj ℝ _ q171 q326) (@Cash.Proof.both ℝ _ q172 _ q327 q328 _ _ _ (@Cash.Proof.aj ℝ _ q172 q327) (@Cash.Proof.ajs ℝ _ _ q328)
       (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q332 := @Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
     have q333 := @Cash.Proof.epsL ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q334 := Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193493, 0, 0⟩) q333 rfl
     have q335 := @Cash.Proof.epsL ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q336 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q335 rfl
     have q337 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 193493, 0⟩) (⟨193493, 0, 0⟩) rfl
     have q338 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨83333, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q339 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q54 q332 (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q9 (⟨5, 0, 0⟩) rfl) q334 q336 (Cash.Proof.left1 _ _ _ _ _ q337 q338) (@Eq.refl Bool true)
     have q340 := @Cash.Proof.epsR ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q341 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 83332⟩) (⟨1, 0, 0⟩) q340 rfl
     have q342 := Cash.Proof.mLeaf _ _ _ (⟨0, 193493, 0⟩) (⟨1, 0, 83332⟩) (⟨0, 193493, 83332⟩) q46 rfl
     have q343 := Cash.Proof.mulL _ _ _ _ _ _ q341 q342 (@Cash.Proof.aj ℝ _ _ _)
     have q344 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 83332⟩) rfl) q343 (Cash.L.packD _ _ q339)
     have q345 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 193493, 83332⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q344
     have q346 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7, 0, 1⟩) (⟨7, 0, 1⟩) q340 rfl
     have q347 := Cash.Proof.mLeaf _ _ _ (⟨0, 193493, 83332⟩) (⟨7, 0, 1⟩) (⟨0, 1354451, 166665⟩) q46 rfl
     have q348 := Cash.Proof.mulL _ _ _ _ _ _ q346 q347 (@Cash.Proof.aj ℝ _ _ _)
     have q349 := Cash.Proof.hmul _ _ _ _ _ q345 (@Cash.Proof.hpos ℝ q9 (⟨7, 0, 1⟩) rfl) q348
     have q350 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1063672538875453469259, 0, 2083324999999⟩) (⟨0, 1063672538875453469259, 2083324999999⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q351 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1063672538875453469259, 0, 2083324999999⟩) (⟨61382203928202, 0, 83332⟩) q46 rfl
     have q352 := Cash.Proof.mulL _ _ _ _ _ _ q350 q351 (@Cash.Proof.aj ℝ _ _ _)
     have q353 := @Cash.Proof.aLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1354451, 166665⟩) (⟨61382203928202, 0, 83332⟩) (⟨122764406501953, 0, 166665⟩) rfl
     have q354 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨7, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨122764406501953, 0, 166665⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q355 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 1063672538875453469259, 2083324999999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨7, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨122764406501953, 0, 166665⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     have q356 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q353 q354) q355
     have q357 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q349 (Cash.Proof.hmul _ _ _ _ _ q279 q73 q352) q356
     have q358 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q331 q357 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q359 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨1063672538875453469259, 0, 2083324999999⟩) (⟨0, 1063672538875453469259, 2083324999999⟩) rfl
     have q360 := @Cash.Proof.aLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 61382203042644, 83332⟩) (⟨122764406501953, 0, 166665⟩) (⟨5, 0, 1⟩) rfl
     have q361 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨7, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨5, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let q362 := Cash.Proof.node q171 q326
     have q363 := @Cash.Proof.aj ℝ q9 q362 (Cash.Proof.node (Cash.Proof.leaf ⟨7, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨5, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     have q364 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q360 q361) q363
     let q365 := Cash.Proof.node q362 (Cash.Proof.node (Cash.Proof.leaf ⟨7, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨5, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     have q366 := Cash.Proof.both _ _ _ _ _ _ _ q359 q364 (@Cash.Proof.azl ℝ q9 q365)
     let q367 := Cash.Proof.node q172 q327
     have q368 := @Cash.Proof.aj ℝ q9 q365 (Cash.Proof.node q367 (Cash.Proof.node q328 (Cash.Proof.leaf ⟨0, 1, 1⟩ q87)))
     have q369 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q72 q73 q76) q358 (Cash.Proof.right0 _ _ _ _ _ q366 q368)
     let q371 := Cash.Proof.pre q5 1 q177
     let q372 := Cash.Proof.leaf ⟨100000000, 0, 0⟩ q371
     let q373 := Cash.Proof.pre (Cash.L.Lg q372) 1 Cash.Proof.eps
     let q374 := Cash.Proof.leaf ⟨0, 1, 0⟩ q373
     let q375 := Cash.Proof.node (Cash.Proof.node q180 q374) q130
     have q376 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q177)
     have q377 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) (⟨100000000, 0, 0⟩) q376 rfl
     have q378 := @Cash.Proof.cLeaf ℝ q9 q179 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q379 := Cash.Proof.leaf ⟨1, 0, 0⟩ q373
     have q380 := Cash.Proof.left0 _ _ _ _ _ q378 (@Cash.Proof.azl ℝ q9 q379)
     have q381 := Cash.Proof.both _ _ _ _ _ _ _ q380 q124 (@Cash.Proof.azr ℝ q9 q379)
     have q382 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q106) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q178) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q372) q377
       (@Cash.Proof.ajs ℝ q9 q130 q180) q381
     have q383 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q371) rfl
     let q385 := Cash.Proof.leaf ⟨1, 0, 0⟩ q371
     have q386 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q376 rfl
     have q388 := fun (q384 : Cash.L.D q385 6) => Cash.L.Product.conflict _ _ _ q386 _ _ _ (Cash.L.refute _ _ q115) (Cash.L.refute _ _ q317) q384 rfl
     have q389 := @Cash.L.weaken ℝ _ q385 1 3 rfl (Cash.L.refute _ _ q388)
     have q390 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q9 (⟨100000000, 0, 0⟩) rfl) q383 q389
     have q391 := @Cash.Proof.cLeaf ℝ q9 q179 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q392 := @Cash.Proof.cLeaf ℝ q9 q373 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q393 := @Cash.Proof.both ℝ _ q180 q374 (Cash.Proof.leaf ⟨0, 1, 0⟩ q179) q379 Cash.Proof.z Cash.Proof.z Cash.Proof.z q391 q392 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q394 := Cash.Proof.both _ _ _ _ _ _ _ q393 q128 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q396 := fun (q370 : Cash.L.D q375 3) => Cash.L.orClash _ _ _ _ q382 q390 (Cash.L.negD _ _ _ q394 q370)
     have q397 := @Cash.L.unpackD ℝ q9 q375 Cash.Proof.Kind.eq (Cash.L.refute _ _ q396)
     have q398 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q123) (@Eq.refl Bool true)
     have q399 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q179) rfl
     have q400 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q373) rfl
     let q401 := Cash.Proof.leaf ⟨0, 1, 1⟩ q179
     let q402 := Cash.Proof.leaf ⟨1, 0, 1⟩ q373
     have q403 := Cash.Proof.mulL _ _ _ _ _ _ q399 q400 (@Cash.Proof.aj ℝ q9 q401 q402)
     let q404 := Cash.Proof.leaf ⟨0, 1, 1⟩ q123
     have q405 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q401 q402) q404
     have q406 := Cash.Proof.heqMul _ _ _ q397 (Cash.Proof.mulL _ _ _ _ _ _ q403 q398 q405)
     let q408 := Cash.Proof.pre q4 1 Cash.Proof.eps
     let q409 := Cash.Proof.pre (p t) 1 q408
     let q410 := Cash.Proof.leaf ⟨1, 0, 0⟩ q409
     let q411 := Cash.Proof.pre (Cash.L.Lg q410) 1 Cash.Proof.eps
     let q412 := Cash.Proof.leaf ⟨1, 0, 0⟩ q411
     let q413 := Cash.Proof.leaf ⟨1, 0, 0⟩ q408
     let q414 := Cash.Proof.pre (Cash.L.Lg q413) 1 Cash.Proof.eps
     let q415 := Cash.Proof.leaf ⟨0, 1, 0⟩ q414
     let q416 := Cash.Proof.node (Cash.Proof.node q412 (Cash.Proof.leaf ⟨0, 1, 0⟩ q87)) q415
     have q417 := @Cash.Proof.preL ℝ _ (p t) Cash.Proof.eps q408 q408 1 (@Cash.Proof.epsL ℝ q9 q408)
     have q418 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q417 (@Eq.refl Bool true)
     have q419 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q91 (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q413) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q410) q418 (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.both ℝ _ _ q415 _ _ q412 _ q412
       (@Cash.Proof.left1 ℝ _ q412 _ _ _ q412 q95 (@Cash.Proof.azr ℝ _ q412)) (@Cash.Proof.cLeaf ℝ _ q414 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q412))
     let q422 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 q409)
     have q423 := Cash.Proof.preR D _ _ _ 1 (@Cash.Proof.preL ℝ _ q2 q84 q409 _ 1 (@Cash.Proof.preL ℝ _ q78 _ q409 q409 1 (@Cash.Proof.epsL ℝ _ q409)))
     have q424 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q423 rfl
     let q426 := Cash.Proof.pre D 1 (Cash.Proof.pre q2 1 (Cash.Proof.pre q78 1 q409))
     let q427 := Cash.Proof.leaf ⟨1, 0, 0⟩ q426
     have q428 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q9 (⟨100000000, 0, 0⟩) rfl) q383 (Cash.L.refute _ _ q388)
     have q429 := Eq.trans (@Cash.Rules.div_rule ℝ q9 q2 (q t)) (@Cash.Proof.normMul ℝ _ q2 q78 q103 _ q85 (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ _ q78) q156)
     have q430 := @Cash.Proof.normMul ℝ _ (p t) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q79) q413 q410 (@Cash.Proof.normAtom ℝ q9 (p t)) (@Cash.Proof.normAtom ℝ q9 q4) q418
     have q431 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q409)
     have q432 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q431 rfl
     have q433 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 D) q430 q432
     have q434 := Cash.Proof.mLeaf _ _ _ (⟨100000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q181) rfl
     have q435 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q9 100000000) (@Cash.Proof.normAtom ℝ q9 D) q434
     have q436 := Cash.Proof.normMul _ _ _ _ _ q435 (@Cash.Proof.normAtom ℝ q9 (log (2 / ℓ))) q188
     have q437 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q5) q436 q377
     have q438 := @Cash.Proof.cLeaf ℝ q9 q371 (⟨100000000, 0, 0⟩) (⟨0, 100000000, 0⟩) rfl
     have q439 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q429 q433 q424) (Cash.Proof.normNeg _ _ _ q437 q438) (@Cash.Proof.ajs ℝ _ q427 _)
     have q441 := @Cash.Proof.cLeaf ℝ q9 q371 (⟨0, 100000000, 0⟩) (⟨100000000, 0, 0⟩) rfl
     have q442 := @Cash.Proof.cLeaf ℝ q9 q426 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q443 := Cash.Proof.leaf ⟨0, 100000000, 0⟩ q371
     have q444 := @Cash.Proof.both ℝ _ q443 q427 q372 (Cash.Proof.leaf ⟨0, 1, 0⟩ q426) Cash.Proof.z Cash.Proof.z Cash.Proof.z q441 q442 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q445 := Cash.Proof.mLeaf _ _ _ (⟨100000000, 0, 0⟩) (⟨1, 0, 99999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q371) rfl
     have q446 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 99999999⟩) (⟨0, 1, 99999999⟩) (@Cash.Proof.epsR ℝ q9 q426) (@Eq.refl Bool true)
     let q447 := Cash.Proof.leaf ⟨0, 1, 99999999⟩ q426
     have q448 := Cash.Proof.mulL _ _ _ _ _ _ q445 q446 (@Cash.Proof.aj ℝ q9 q385 q447)
     have q450 := @Cash.Proof.cLeaf ℝ q9 q371 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q451 := @Cash.Proof.cLeaf ℝ q9 q426 (⟨0, 1, 99999999⟩) (⟨1, 0, 99999999⟩) rfl
     have q452 := @Cash.Proof.both ℝ _ q385 q447 (Cash.Proof.leaf ⟨0, 1, 0⟩ q371) (Cash.Proof.leaf ⟨1, 0, 99999999⟩ q426) Cash.Proof.z Cash.Proof.z Cash.Proof.z q450 q451 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q453 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 0⟩) (⟨0, 100000000, 0⟩) (@Cash.Proof.epsR ℝ q9 q371) rfl
     have q454 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 99999999⟩) (⟨100000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q426) rfl
     have q455 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q371) (Cash.Proof.leaf ⟨1, 0, 99999999⟩ q426) (Cash.Proof.leaf ⟨100000000, 0, 0⟩ Cash.Proof.eps) q443 q427 (Cash.Proof.node q443 q427) q453 q454
       (@Cash.Proof.aj ℝ q9 q443 q427)
     have q457 := Cash.Proof.left0 _ _ _ _ _ q441 (@Cash.Proof.azl ℝ q9 q427)
     let q458 := Cash.Proof.pre (Cash.L.Lg q427) 1 Cash.Proof.eps
     let q459 := Cash.Proof.leaf ⟨1, 0, 0⟩ q458
     have q460 := Cash.Proof.left0 _ _ _ _ _ q392 (@Cash.Proof.azl ℝ q9 q459)
     have q461 := @Cash.Proof.cLeaf ℝ q9 q373 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q462 := @Cash.Proof.cLeaf ℝ q9 q458 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q463 := Cash.Proof.both _ _ _ _ _ _ _ q461 q462 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     let q464 := Cash.Proof.leaf ⟨0, 1, 0⟩ q458
     let q465 := Cash.Proof.node q379 q464
     have q475 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q414) rfl
     have q476 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q411) (@Eq.refl Bool true)
     have q477 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q87) rfl
     let q478 := Cash.Proof.leaf ⟨0, 1, 1⟩ q411
     have q479 := @Cash.Proof.aj ℝ q9 q478 (Cash.Proof.leaf ⟨1, 0, 1⟩ q87)
     let q480 := Cash.Proof.node q478 (Cash.Proof.leaf ⟨1, 0, 1⟩ q87)
     let q481 := Cash.Proof.leaf ⟨1, 0, 1⟩ q414
     have q482 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q476 q477 q479) q475 (@Cash.Proof.aj ℝ q9 q480 q481)
     have q487 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q373) rfl
     have q488 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q458) rfl
     have q489 := Cash.Proof.mulL _ _ _ _ _ _ q487 q488 (@Cash.Proof.aj ℝ _ _ _)
     have q492 := @Cash.Proof.cLeaf ℝ q9 q373 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q493 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 1⟩ q373) q480 q402 Cash.Proof.z q480 q492 (@Cash.Proof.azl ℝ q9 q480)
     have q494 := Cash.Proof.left1 _ _ _ _ _ q493 (@Cash.Proof.aj ℝ q9 q401 q480)
     let q495 := Cash.Proof.node q404 q481
     let q496 := Cash.Proof.leaf ⟨1, 0, 1⟩ q458
     have q497 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q404 q481) (@Cash.Proof.aj ℝ q9 q495 q496)
     let q498 := Cash.Proof.node q495 q496
     have q499 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q401 q480) q498
     have q501 := @Cash.Proof.cLeaf ℝ q9 q179 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q502 := @Cash.Proof.left1 ℝ _ q171 q326 q401 Cash.Proof.z q171 q501 (@Cash.Proof.azr ℝ q9 q171)
     have q503 := @Cash.Proof.aj ℝ q9 q171 (Cash.Proof.node (Cash.Proof.leaf ⟨7, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨5, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     have q504 := @Cash.Proof.cLeaf ℝ q9 q87 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     let q505 := Cash.Proof.node q478 q328
     have q506 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q328 q478) q504 (@Cash.Proof.azr ℝ q9 q505)
     have q507 := Cash.Proof.left1 _ _ _ _ _ q506 (@Cash.Proof.aj ℝ q9 q367 q505)
     let q508 := Cash.Proof.node q171 (Cash.Proof.node (Cash.Proof.leaf ⟨7, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨5, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     let q509 := Cash.Proof.node q367 q505
     have q510 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q502 q503) q507 (@Cash.Proof.aj ℝ q9 q508 q509)
     have q511 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q508 q509) q498
     let q514 := Cash.Proof.leaf ⟨10, 0, 0⟩ q176
     let q515 := Cash.Proof.pre (Cash.L.Lg q514) 1 Cash.Proof.eps
     let q516 := Cash.Proof.leaf ⟨0, 1, 0⟩ q515
     have q517 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q176) rfl
     have q518 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q9 (⟨10, 0, 0⟩) rfl) q517 (@Cash.L.topD ℝ q9 q183)
     have q522 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q176) rfl
     have q523 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q9 10) (@Cash.Proof.normAtom ℝ q9 (log (2 / ℓ))) q522
     have q524 := @Cash.Proof.cLeaf ℝ q9 q408 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q525 := Cash.Proof.leaf ⟨0, 1, 0⟩ q408
     have q526 := @Cash.Proof.normNeg ℝ _ q4 q413 q525 (@Cash.Proof.normAtom ℝ q9 q4) q524
     have q527 := Cash.Proof.normSub _ _ _ _ _ q523 q526 (@Cash.Proof.aj ℝ q9 q514 q525)
     have q528 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q527 lp
     have q529 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q176) rfl
     have q530 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q9 q408) (@Eq.refl Bool true)
     let q531 := Cash.Proof.leaf ⟨0, 1, 9⟩ q408
     have q532 := Cash.Proof.mulL _ _ _ _ _ _ q529 q530 (@Cash.Proof.aj ℝ q9 q183 q531)
     have q533 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 9⟩) rfl) q532 (Cash.L.packD _ _ q528)
     have q534 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9⟩) (⟨10, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q408) rfl
     have q535 := @Cash.Proof.mulL ℝ _ q183 q531 (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) q514 q525 (Cash.Proof.node q514 q525) q517 q534 (@Cash.Proof.aj ℝ q9 q514 q525)
     have q536 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q9 (⟨10, 0, 0⟩) rfl) q535 q533
     have q537 := @Cash.Proof.cLeaf ℝ q9 q408 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q538 := @Cash.Proof.left1 ℝ _ q514 q525 q413 Cash.Proof.z q514 q537 (@Cash.Proof.azr ℝ q9 q514)
     have q539 := @Cash.Proof.cLeaf ℝ q9 q414 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q540 := Cash.Proof.leaf ⟨1, 0, 0⟩ q515
     have q541 := Cash.Proof.left0 _ _ _ _ _ q539 (@Cash.Proof.azl ℝ q9 q540)
     have q542 := @Cash.Proof.cLeaf ℝ q9 q414 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q543 := @Cash.Proof.cLeaf ℝ q9 q515 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q544 := Cash.Proof.both _ _ _ _ _ _ _ q542 q543 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q548 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q414) rfl
     have q549 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q515) rfl
     have q550 := Cash.Proof.mulL _ _ _ _ _ _ q548 q549 (@Cash.Proof.aj ℝ _ _ _)
     let q553 := Cash.Proof.pre (Cash.L.Lg q201) 1 Cash.Proof.eps
     let q554 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 7⟩ q182)) (Cash.Proof.leaf ⟨1, 0, 7⟩ q553)
     have q555 := Cash.Proof.mLeaf _ _ _ (⟨625, 0, 0⟩) (⟨625, 0, 0⟩) (⟨390625, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q556 := @Cash.Proof.aLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨8, 0, 0⟩) rfl
     have q557 := Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨25, 0, 0⟩) (⟨625, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q558 := @Cash.Proof.aLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
     have q559 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨25, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q560 := @Cash.Proof.aLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q561 := Cash.L.assemble _ _ _ _ _ _ q332 q332 (@Cash.Proof.hpos ℝ q9 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q9 (⟨5, 0, 0⟩) rfl) q559 q560
     have q562 := Cash.L.assemble _ _ _ _ _ _ q561 q561 (@Cash.Proof.hpos ℝ q9 (⟨25, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q9 (⟨25, 0, 0⟩) rfl) q557 q558
     have q563 := Cash.L.assemble _ _ _ _ _ _ q562 q562 (@Cash.Proof.hpos ℝ q9 (⟨625, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q9 (⟨625, 0, 0⟩) rfl) q555 q556
     have q564 := Cash.Proof.mLeaf _ _ _ (⟨256, 0, 0⟩) (⟨390625, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q565 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q566 := @Cash.Proof.aLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨8, 0, 0⟩) rfl
     have q567 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q568 := @Cash.Proof.aLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
     have q569 := Cash.L.assemble _ _ _ _ _ _ q57 q57 (@Cash.Proof.hpos ℝ q9 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q9 (⟨4, 0, 0⟩) rfl) q567 q568
     have q570 := Cash.L.assemble _ _ _ _ _ _ q569 q569 (@Cash.Proof.hpos ℝ q9 (⟨16, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q9 (⟨16, 0, 0⟩) rfl) q565 q566
     have q571 := @Cash.Proof.ajs ℝ q9 (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q572 := Cash.L.assemble _ _ _ _ _ _ q570 q563 (@Cash.Proof.hpos ℝ q9 (⟨256, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q9 (⟨390625, 0, 0⟩) rfl) q564 q571
     have q573 := @Cash.Proof.cLeaf ℝ q9 q553 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q574 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
     have q575 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
     have q576 := Cash.Proof.both _ _ _ _ _ _ _ q574 q575 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q577 := Cash.Proof.left0 _ _ _ _ _ q576 (@Cash.Proof.azl ℝ q9 q189)
     have q578 := Cash.Proof.both _ _ _ _ _ _ _ q577 q573 (@Cash.Proof.azr ℝ q9 q189)
     have q579 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q572 (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q201) q186 q434 (@Cash.Proof.aj ℝ _ _ _) q578
     have q580 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q181) rfl
     have q581 := @Cash.L.weaken ℝ _ q201 1 3 rfl (Cash.L.refute _ _ q210)
     have q582 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q9 (⟨100000000, 0, 0⟩) rfl) q580 q581
     have q583 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 7⟩) (⟨8, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q553) rfl
     have q584 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 7⟩) (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q182) rfl
     have q585 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) q340 rfl
     have q586 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) q46 rfl
     have q587 := Cash.Proof.mulL _ _ _ _ _ _ q585 q586 (@Cash.Proof.aj ℝ _ _ _)
     have q588 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q189
     have q589 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre
       (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q189) (Cash.Proof.leaf ⟨0, 1, 0⟩ q553)
     have q590 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q587 q584 q588) q583 q589
     have q591 := @Cash.Proof.cLeaf ℝ q9 q553 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
     have q592 := @Cash.Proof.cLeaf ℝ q9 q182 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
     have q593 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q594 := Cash.Proof.both _ _ _ _ _ _ _ q593 q50 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q595 := Cash.Proof.both _ _ _ _ _ _ _ q594 q592 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q596 := Cash.Proof.both _ _ _ _ _ _ _ q595 q591 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q598 := fun (q552 : Cash.L.D q554 3) => have q597 := (Cash.L.posScaleD _ _ _ 3 (@Cash.Proof.hpos ℝ q9 (⟨8, 0, 0⟩) rfl) q590 (Cash.L.negD _ _ _ q596 q552) :); (Cash.L.orClash _ _ _ _ q579 q582 q597 :)
     have q599 := @Cash.L.unpackD ℝ q9 q554 Cash.Proof.Kind.eq (Cash.L.refute _ _ q598)
     have q600 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 7⟩) (⟨0, 4, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q553) rfl
     have q601 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 7⟩) (⟨0, 4, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q182) rfl
     have q602 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) q340 rfl
     have q603 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) q46 rfl
     have q604 := Cash.Proof.mulL _ _ _ _ _ _ q602 q603 (@Cash.Proof.aj ℝ _ _ _)
     let q605 := Cash.Proof.leaf ⟨1, 0, 1⟩ q182
     have q606 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q605
     let q607 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q605
     let q608 := Cash.Proof.leaf ⟨0, 1, 1⟩ q553
     have q609 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q604 q601 q606) q600 (@Cash.Proof.aj ℝ q9 q607 q608)
     let q611 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 1 q10)
     let q612 := Cash.Proof.pre (Cash.L.Lg q611) 1 Cash.Proof.eps
     let q613 := Cash.Proof.leaf ⟨0, 1, 0⟩ q612
     let q614 := Cash.Proof.node (Cash.Proof.node q130 q613) q59
     have q615 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q10)
     have q616 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q615 rfl
     have q617 := @Cash.Proof.cLeaf ℝ q9 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q618 := Cash.Proof.leaf ⟨1, 0, 0⟩ q612
     have q619 := Cash.Proof.left0 _ _ _ _ _ q124 (@Cash.Proof.azl ℝ q9 q618)
     have q620 := Cash.Proof.both _ _ _ _ _ _ _ q619 q617 (@Cash.Proof.azr ℝ q9 q618)
     have q621 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q106) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q11) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q611) q616
       (@Cash.Proof.aj ℝ q9 q130 q59) q620
     have q624 := fun (q622 : Cash.L.D q611 6) => Cash.L.Product.conflict _ _ _ q616 _ _ _ (Cash.L.refute _ _ q115) (Cash.L.refute _ _ q31) q622 rfl
     have q625 := @Cash.L.weaken ℝ _ q611 1 3 rfl (Cash.L.refute _ _ q624)
     have q626 := @Cash.Proof.cLeaf ℝ q9 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q627 := @Cash.Proof.cLeaf ℝ q9 q612 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q628 := Cash.Proof.both _ _ _ _ _ _ _ q128 q627 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q629 := Cash.Proof.both _ _ _ _ _ _ _ q628 q626 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q631 := fun (q610 : Cash.L.D q614 3) => Cash.L.orClash _ _ _ _ q621 q625 (Cash.L.negD _ _ _ q629 q610)
     have q632 := @Cash.L.unpackD ℝ q9 q614 Cash.Proof.Kind.eq (Cash.L.refute _ _ q631)
     have q633 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q12) rfl
     have q634 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q123) rfl
     have q635 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q612) rfl
     let q636 := Cash.Proof.leaf ⟨1, 0, 1⟩ q123
     let q637 := Cash.Proof.leaf ⟨0, 1, 1⟩ q612
     have q638 := Cash.Proof.mulL _ _ _ _ _ _ q634 q635 (@Cash.Proof.aj ℝ q9 q636 q637)
     let q639 := Cash.Proof.leaf ⟨1, 0, 1⟩ q12
     have q640 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q636 q637) q639
     have q641 := Cash.Proof.heqMul _ _ _ q632 (Cash.Proof.mulL _ _ _ _ _ _ q638 q633 q640)
     let q642 := Cash.Proof.node q608 q637
     have q643 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q608 q637) (@Cash.Proof.aj ℝ q9 q636 q642)
     let q644 := Cash.Proof.node q636 q642
     have q645 := Cash.Proof.right0 _ _ _ _ _ q643 (@Cash.Proof.aj ℝ q9 q644 q639)
     have q646 := @Cash.Proof.aj ℝ q9 q607 (Cash.Proof.node q644 q639)
     have q647 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q599 q609) q641 (Cash.Proof.left1 _ _ _ _ _ q645 q646)
     let q648 := Cash.Proof.leaf ⟨0, 1, 1⟩ q414
     let q649 := Cash.Proof.node q636 q648
     have q650 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q648 q636) (@Cash.Proof.aj ℝ q9 q649 q642)
     let q651 := Cash.Proof.leaf ⟨1, 0, 1⟩ q515
     let q652 := Cash.Proof.node q649 q642
     let q653 := Cash.Proof.node q639 q651
     have q654 := Cash.Proof.both _ _ _ _ _ _ _ q650 (@Cash.Proof.ajs ℝ q9 q651 q639) (@Cash.Proof.aj ℝ q9 q652 q653)
     have q655 := @Cash.Proof.aj ℝ q9 q607 (Cash.Proof.node q652 q653)
     have q658 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q5) (@Cash.Proof.normAtom ℝ q9 (discFactor t.m)) q616
     have q659 := Cash.Proof.normMul _ _ _ _ _ q429 (@Cash.Proof.normAtom ℝ q9 (p t)) q90
     have q660 := @Cash.Proof.cLeaf ℝ q9 q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q661 := Cash.Proof.leaf ⟨0, 1, 0⟩ q80
     have q662 := @Cash.Proof.normNeg ℝ _ (q2 / q t * p t) q81 q661 q659 q660
     have q663 := Cash.Proof.normSub _ _ _ _ _ q658 q662 (@Cash.Proof.aj ℝ q9 q611 q661)
     have q664 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q663 val
     have q665 := @Cash.Proof.cLeaf ℝ q9 q80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q666 := @Cash.Proof.left1 ℝ _ q611 q661 q81 Cash.Proof.z q611 q665 (@Cash.Proof.azr ℝ q9 q611)
     have q667 := @Cash.Proof.cLeaf ℝ q9 q82 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q668 := Cash.Proof.left0 _ _ _ _ _ q667 (@Cash.Proof.azl ℝ q9 q618)
     have q669 := @Cash.Proof.cLeaf ℝ q9 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q670 := Cash.Proof.both _ _ _ _ _ _ _ q669 q627 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q672 := fun (q657 : Cash.L.D (Cash.Proof.node q83 q613) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q611) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q81) q666 q668 _ _ 5 2
       (@Cash.L.topD ℝ q9 q611) (Cash.L.refute _ _ q163) (Cash.L.packD _ _ q664) (Cash.L.negD _ _ _ q670 q657) (@Eq.refl Bool true)
     have q673 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q82) q618) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q670 (Cash.L.refute _ _ q672))
     have q674 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q82) rfl
     have q675 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q612) rfl
     have q676 := Cash.Proof.mulL _ _ _ _ _ _ q674 q675 (@Cash.Proof.aj ℝ _ _ _)
     have q677 := Cash.Proof.hmul _ _ _ _ _ q673 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) q676
     let q679 := Cash.Proof.leaf ⟨1, 0, 0⟩ q553
     let q680 := Cash.Proof.pre (Cash.L.Lg q422) 1 Cash.Proof.eps
     let q681 := Cash.Proof.node q412 (Cash.Proof.node q679 (Cash.Proof.leaf ⟨0, 1, 0⟩ q680))
     have q682 := @Cash.Proof.cLeaf ℝ q9 q411 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q683 := Cash.Proof.leaf ⟨1, 0, 0⟩ q680
     have q684 := Cash.Proof.left0 _ _ _ _ _ q573 (@Cash.Proof.azl ℝ q9 q683)
     have q685 := Cash.Proof.both _ _ _ _ _ _ _ q682 q684 (@Cash.Proof.azl ℝ q9 q683)
     have q686 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q201) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q410) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q422) q432
       (@Cash.Proof.ajs ℝ q9 q679 q412) q685
     have q688 := @Cash.Proof.cLeaf ℝ q9 q411 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q689 := @Cash.Proof.cLeaf ℝ q9 q553 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q690 := @Cash.Proof.cLeaf ℝ q9 q680 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q691 := Cash.Proof.both _ _ _ _ _ _ _ q689 q690 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q692 := Cash.Proof.both _ _ _ _ _ _ _ q688 q691 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q696 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q411) rfl
     have q697 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q553) rfl
     have q698 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q680) rfl
     have q699 := Cash.Proof.mulL _ _ _ _ _ _ q697 q698 (@Cash.Proof.aj ℝ _ _ _)
     let q700 := Cash.Proof.leaf ⟨1, 0, 1⟩ q411
     let q701 := Cash.Proof.leaf ⟨1, 0, 1⟩ q553
     let q702 := Cash.Proof.leaf ⟨0, 1, 1⟩ q680
     have q703 := @Cash.Proof.aj ℝ q9 q700 (Cash.Proof.node q701 q702)
     let q707 := Cash.Proof.node q92 (Cash.Proof.node q464 q683)
     have q708 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q85) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q422) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q427) q424 (@Cash.Proof.aj ℝ q9 q92 q683)
       (@Cash.Proof.both ℝ _ _ _ q92 q683 _ q459 q459 q94 (@Cash.Proof.left1 ℝ _ q459 _ q683 _ q459 q690 (@Cash.Proof.azr ℝ _ q459)) (@Cash.Proof.azl ℝ q9 q459))
     have q710 := @Cash.Proof.cLeaf ℝ q9 q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q711 := @Cash.Proof.cLeaf ℝ q9 q680 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q712 := Cash.Proof.both _ _ _ _ _ _ _ q462 q711 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q713 := Cash.Proof.both _ _ _ _ _ _ _ q710 q712 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q717 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q86) rfl
     have q718 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q458) rfl
     have q719 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q680) rfl
     have q720 := Cash.Proof.mulL _ _ _ _ _ _ q718 q719 (@Cash.Proof.aj ℝ _ _ _)
     let q721 := Cash.Proof.leaf ⟨1, 0, 1⟩ q86
     let q722 := Cash.Proof.leaf ⟨0, 1, 1⟩ q458
     let q723 := Cash.Proof.leaf ⟨1, 0, 1⟩ q680
     have q724 := @Cash.Proof.aj ℝ q9 q721 (Cash.Proof.node q722 q723)
     let q727 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q190) q516
     have q728 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q729 := Cash.Proof.both _ _ _ _ _ _ _ q728 q65 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q730 := Cash.Proof.both _ _ _ _ _ _ _ q729 q192 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q731 := Cash.Proof.left0 _ _ _ _ _ q730 (@Cash.Proof.azl ℝ q9 q540)
     have q732 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q733 := Cash.L.assemble _ _ _ _ _ _ q54 q332 (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q9 (⟨5, 0, 0⟩) rfl) q732 (@Cash.Proof.ajs ℝ _ _ _)
     have q734 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q190
     have q735 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q733 (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q183) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q514) q522 q734 q731
     have q736 := @Cash.L.weaken ℝ _ q183 1 3 rfl (Cash.L.refute _ _ q315)
     have q737 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q9 (⟨10, 0, 0⟩) rfl) q517 q736
     have q738 := @Cash.Proof.cLeaf ℝ q9 q184 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q739 := Cash.Proof.both _ _ _ _ _ _ _ q594 q738 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q740 := Cash.Proof.both _ _ _ _ _ _ _ q739 q543 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q742 := fun (q726 : Cash.L.D q727 3) => Cash.L.orClash _ _ _ _ q735 q737 (Cash.L.negD _ _ _ q740 q726)
     have q743 := @Cash.L.unpackD ℝ q9 q727 Cash.Proof.Kind.eq (Cash.L.refute _ _ q742)
     have q744 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q515) rfl
     have q745 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q184) rfl
     have q746 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q340 rfl
     have q747 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q46 rfl
     have q748 := Cash.Proof.mulL _ _ _ _ _ _ q746 q747 (@Cash.Proof.aj ℝ _ _ _)
     let q749 := Cash.Proof.leaf ⟨1, 0, 1⟩ q184
     have q750 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q749
     let q751 := Cash.Proof.leaf ⟨0, 1, 1⟩ q515
     have q752 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre
       (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q749) q751
     have q753 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q748 q745 q750) q744 q752
     let q755 := Cash.Proof.leaf ⟨0, 1, 1⟩ q82
     have q756 := @Cash.Proof.aj ℝ q9 q755 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     let q757 := Cash.Proof.node q700 q749
     have q758 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q700 q749) (@Cash.Proof.aj ℝ q9 q721 q757)
     let q759 := Cash.Proof.node q755 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     let q760 := Cash.Proof.node q721 q757
     have q761 := Cash.Proof.both _ _ _ _ _ _ _ q756 q758 (@Cash.Proof.aj ℝ q9 q759 q760)
     have q762 := @Cash.Proof.cLeaf ℝ q9 q680 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q763 := @Cash.Proof.right0 ℝ _ q723 q751 q702 Cash.Proof.z q751 q762 (@Cash.Proof.azl ℝ q9 q751)
     let q764 := Cash.Proof.node q701 (Cash.Proof.leaf ⟨1, 0, 1⟩ q612)
     let q765 := Cash.Proof.node q764 q722
     have q766 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q764 q722) q763 (@Cash.Proof.aj ℝ q9 q765 q751)
     have q767 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q759 q760) (Cash.Proof.node q765 q751)
     have q769 := @Cash.Proof.aLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨1, 0, 1⟩) (⟨0, 7, 1⟩) rfl
     have q770 := @Cash.Proof.aLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨1, 0, 1⟩) (⟨0, 7, 1⟩) rfl
     have q771 := Cash.Proof.both _ _ _ _ _ _ _ q769 q770 (@Cash.Proof.aj ℝ _ _ _)
     have q772 := @Cash.Proof.aj ℝ q9 q755 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 7, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 7, 1⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     let q773 := Cash.Proof.node q721 q605
     have q774 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q605 q721) (@Cash.Proof.aj ℝ q9 q773 q757)
     have q775 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q755 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 7, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 7, 1⟩ (Cash.Proof.pre
       (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) (Cash.Proof.node q773 q757)
     have q776 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q771 q772) q774 q775
     have q777 := @Cash.Proof.cLeaf ℝ q9 q553 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q778 := @Cash.Proof.cLeaf ℝ q9 q612 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q779 := Cash.Proof.both _ _ _ _ _ _ _ q777 q778 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q780 := Cash.Proof.right0 _ _ _ _ _ q779 (@Cash.Proof.azl ℝ q9 q722)
     let q781 := Cash.Proof.node q649 q722
     have q782 := @Cash.Proof.left1 ℝ _ q649 q642 q765 q722 q781 q780 (@Cash.Proof.aj ℝ q9 q649 q722)
     have q783 := @Cash.Proof.cLeaf ℝ q9 q515 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q784 := @Cash.Proof.left1 ℝ _ q639 q651 q751 Cash.Proof.z q639 q783 (@Cash.Proof.azr ℝ q9 q639)
     have q785 := @Cash.Proof.both ℝ _ q652 q653 q765 q751 q781 q639 (Cash.Proof.node q781 q639) q782 q784 (@Cash.Proof.aj ℝ q9 q781 q639)
     have q786 := Cash.Proof.both _ _ _ _ _ _ _ q776 q785 (@Cash.Proof.aj ℝ _ _ _)
     have q788 := @Cash.Proof.cLeaf ℝ q9 q86 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q789 := @Cash.Proof.cLeaf ℝ q9 q182 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q790 := Cash.Proof.both _ _ _ _ _ _ _ q788 q789 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q791 := @Cash.Proof.cLeaf ℝ q9 q411 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q792 := @Cash.Proof.cLeaf ℝ q9 q184 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q793 := @Cash.Proof.both ℝ _ q478 q328 q700 q749 Cash.Proof.z Cash.Proof.z Cash.Proof.z q791 q792 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q794 := @Cash.Proof.both ℝ _ q367 q505 q773 q757 Cash.Proof.z Cash.Proof.z Cash.Proof.z q790 q793 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q795 := @Cash.Proof.cLeaf ℝ q9 q82 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q796 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨7, 0, 1⟩) (⟨0, 7, 1⟩) rfl
     have q797 := @Cash.Proof.aLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨5, 0, 1⟩) (⟨0, 7, 1⟩) (⟨0, 1, 0⟩) rfl
     have q798 := Cash.Proof.both _ _ _ _ _ _ _ q796 q797 (@Cash.Proof.azl ℝ _ _)
     have q799 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q800 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q801 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q795 q798 q799) q794 q800
     have q802 := @Cash.Proof.cLeaf ℝ q9 q123 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q803 := @Cash.Proof.cLeaf ℝ q9 q414 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q804 := @Cash.Proof.both ℝ _ q404 q481 q636 q648 Cash.Proof.z Cash.Proof.z Cash.Proof.z q802 q803 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q805 := @Cash.Proof.cLeaf ℝ q9 q458 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q806 := @Cash.Proof.both ℝ _ q495 q496 q649 q722 Cash.Proof.z Cash.Proof.z Cash.Proof.z q804 q805 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q807 := @Cash.Proof.right0 ℝ _ q781 q639 q498 Cash.Proof.z q639 q806 (@Cash.Proof.azl ℝ q9 q639)
     have q808 := Cash.Proof.both _ _ _ _ _ _ _ q801 q807 (@Cash.Proof.aj ℝ _ _ q639)
     have q811 := fun (q1 : ¬q2 / q t * (D * (p t * q4)) ≤ q5 * (100000000 * D * log (2 / ℓ))) => have q440 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q439 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q449 := (Cash.L.posScaleD _ _ _ 2
       (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 99999999⟩) rfl) q448 (Cash.L.negD _ _ 1 q444 (Cash.L.packD _ _ q440)) :); have q456 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q9 (⟨100000000, 0, 0⟩) rfl) q455 (Cash.L.negD _ _ _ q452 q449) :);
       have q467 := (fun (q425 : Cash.L.D q427 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q427) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q372) q457 q460 _ _ _ 7 q425 q428 q456
       (Cash.L.negD _ _ _ q463 (@Cash.L.topD ℝ q9 q465)) (@Eq.refl Bool true) :); have q469 := (fun (q421 : Cash.L.D q422 6) => Cash.L.Product.conflict _ _ _ q424 _ _ _ (Cash.L.refute _ _ q158) q421 (Cash.L.refute _ _ q467) rfl :);
       have q471 := (fun (q420 : Cash.L.D q410 6) => Cash.L.Product.conflict _ _ _ q432 _ _ _ (Cash.L.refute _ _ q210) q420 (Cash.L.refute _ _ q469) (@Eq.refl Bool true) :); have q472 := (@Cash.L.weaken ℝ _ q410 1 3 rfl
       (Cash.L.refute _ _ q471) :); have q473 := (fun (q407 : Cash.L.D q416 3) => Cash.L.orClash _ _ _ _ q419 q472 q407 :); have q474 := (@Cash.L.unpackD ℝ q9 q416 Cash.Proof.Kind.eq (Cash.L.refute _ _ q473) :); have q485 := (fun
       (q483 : Cash.L.D q465 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q427) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q372) q457 q460 _ _ _ 6 (@Cash.L.topD ℝ q9 q427) q428 q456
       (@Cash.L.negD ℝ _ q465 _ 5 q463 q483) rfl :); have q486 := (@Cash.L.unpackD ℝ q9 (Cash.Proof.node q374 q459) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q463 (Cash.L.refute _ _ q485)) :); have q490 := (Cash.Proof.hmul _ _ _ _ _ q486
       (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) q489 :); have q491 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q474 q482) q490 (@Cash.Proof.both ℝ _ q480 q481 _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q480 _)
       (@Cash.Proof.aj ℝ _ q481 _) (@Cash.Proof.aj ℝ _ _ _)) :); have q500 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q406 q491 (Cash.Proof.both _ _ _ _ _ _ _ q494 q497 q499) :);
       have q512 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q369 q500 (Cash.Proof.right0 _ _ _ _ _ q510 q511) :); have q521 := (fun (q519 : Cash.L.D q413 6) => Cash.L.Product.conflict _ _ _ q418 1 _ _
       (Cash.L.packD _ _ q161) q519 (Cash.L.refute _ _ q471) rfl :); have q546 := (fun (q513 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q414) q516) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _
       (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q514) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q413) q538 q541 _ _ _ 2 q518 (Cash.L.refute _ _ q521) q536 (Cash.L.negD _ _ _ q544 q513) (@Eq.refl Bool true) :);
       have q547 := (@Cash.L.unpackD ℝ q9 (Cash.Proof.node q415 q540) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q544 (Cash.L.refute _ _ q546)) :); have q551 := (Cash.Proof.hmul _ _ _ _ _ q547 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) q550 :);
       have q656 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q551 q647 (Cash.Proof.right1 _ _ _ _ _ q654 q655) :); have q687 := (@Cash.L.weaken ℝ _ q422 1 3 rfl (Cash.L.refute _ _ q469) :); have q694 := (fun
       (q678 : Cash.L.D q681 3) => Cash.L.orClash _ _ _ _ q686 q687 (Cash.L.negD _ _ _ q692 q678) :); have q695 := (@Cash.L.unpackD ℝ q9 q681 Cash.Proof.Kind.eq (Cash.L.refute _ _ q694) :); have q704 := (Cash.Proof.heqMul _ _ _ q695
       (Cash.Proof.mulL _ _ _ _ _ _ q696 q699 q703) :); have q705 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q677 q704 (@Cash.Proof.both ℝ _ _ _ q700 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q700) (@Cash.Proof.right0 ℝ _ q701 q702 _ _ _
       (@Cash.Proof.ajs ℝ _ _ q701) (@Cash.Proof.aj ℝ _ _ q702)) (@Cash.Proof.aj ℝ _ _ _)) :); have q709 := (@Cash.L.weaken ℝ _ q427 1 3 rfl (Cash.L.refute _ _ q467) :); have q715 := (fun (q706 : Cash.L.D q707 3) =>
       Cash.L.orClash _ _ _ _ q708 q709 (Cash.L.negD _ _ _ q713 q706) :); have q716 := (@Cash.L.unpackD ℝ q9 q707 Cash.Proof.Kind.eq (Cash.L.refute _ _ q715) :); have q725 := (Cash.Proof.heqMul _ _ _ q716
       (Cash.Proof.mulL _ _ _ _ _ _ q717 q720 q724) :); have q754 := (Cash.Proof.hadd _ _ _ _ _ q725 (Cash.Proof.heqMul _ _ _ q743 q753) (@Cash.Proof.both ℝ _ q721 _ _ q751 _ _ _ (@Cash.Proof.right1 ℝ _ _ q749 q721 _ _
       (@Cash.Proof.aj ℝ _ q721 q749) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.left1 ℝ _ q722 q723 q751 _ _ (@Cash.Proof.aj ℝ _ q723 q751) (@Cash.Proof.aj ℝ _ q722 _)) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q768 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q705 q754 (Cash.Proof.both _ _ _ _ _ _ _ q761 q766 q767) :); have q787 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q656 q768 q786 :);
       have q809 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q512 q787 q808 :); have q810 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q63 q809 q52 :); (Cash.Proof.hfalse q810 :)
     exact Classical.byContradiction q811)
  have tail : (t.L/t.q)*(D * ((8*g)^6/t.L)) + (12*g+1) ≤ paint D * g^6 / ℓ := by
    have m : (t.L/t.q)*(D * ((8*g)^6/t.L)) ≤ paint D * g^6 / ℓ / 2 := by
      unfold paint; (set_option backward.isDefEq.respectTransparency false in
                     let q2 : ℝ := Nat.cast t.L
                     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99999998)
                     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                     have q7 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                     have q8 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)
                     have q9 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                     have q10 := Cash.Proof.mLeaf _ _ _ (⟨244396, 0, 0⟩) (⟨1, 0, 0⟩) (⟨244396, 0, 0⟩) q9 rfl
                     have q11 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                     have q12 := Cash.Proof.mLeaf _ _ _ (⟨13157, 0, 0⟩) (⟨1, 0, 0⟩) (⟨13157, 0, 0⟩) q11 (@Eq.refl Bool true)
                     have q13 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 244396, 0⟩) (⟨244396, 0, 0⟩) rfl
                     have q14 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨13157, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                     have q15 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q7 q8 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨390625, 0, 0⟩) rfl) q10 q12 (Cash.Proof.left0 _ _ _ _ _ q13 q14) (@Eq.refl Bool true)
                     have q16 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨13157, 0, 0⟩) (⟨0, 13157, 0⟩) rfl
                     have q17 := Cash.Proof.both _ _ _ _ _ _ _ q13 q16 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q18 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                     have q19 := Cash.Proof.mLeaf _ _ _ (⟨244396, 0, 0⟩) (⟨1, 0, 244395⟩) (⟨1, 0, 0⟩) q18 rfl
                     have q20 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                     have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 13157, 0⟩) (⟨1, 0, 244395⟩) (⟨0, 13157, 244395⟩) q20 (@Eq.refl Bool true)
                     have q22 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 13157, 244395⟩ (Cash.Proof.pre (Cash.L.Lg
                       (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                     have q23 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 244395⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q19 q21 q22) (Cash.L.negD _ _ 1 q17 (Cash.L.packD _ _ q15))
                     have q24 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q25 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 13157, 244395⟩) (⟨13157, 0, 244395⟩) rfl
                     have q26 := Cash.Proof.both _ _ _ _ _ _ _ q24 q25 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q27 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨13157, 0, 244395⟩ (Cash.Proof.pre
                       (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q26 q23)
                     have q28 := @Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
                     have q29 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q30 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                     have q31 := Cash.L.log2Upper _ _ q7 (Cash.Proof.left1 _ _ _ _ _ q29 q30)
                     have q32 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                     have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q18 rfl
                     have q34 := Cash.Proof.mulL _ _ _ _ _ _ q32 q33 (@Cash.Proof.aj ℝ _ _ _)
                     have q35 := Cash.L.posScaleD _ _ _ 1 q28 q34 (Cash.L.packD _ _ q31)
                     have q36 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q35
                     have q37 := @Cash.Proof.hpos ℝ q6 (⟨49791748735309316967, 0, 12219799999999⟩) rfl
                     have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨49791748735309316967, 0, 12219799999999⟩) (⟨49791748735309316967, 0, 12219799999999⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                     have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨49791748735309316967, 0, 12219799999999⟩) (⟨0, 718343079993, 122197⟩) q18 rfl
                     have q40 := Cash.Proof.mulL _ _ _ _ _ _ q38 q39 (@Cash.Proof.aj ℝ _ _ _)
                     let q42 := q2⁻¹
                     let q43 := Cash.Proof.pre q42 1 Cash.Proof.eps
                     let q44 := Cash.Proof.pre g 6 q43
                     let q45 := Cash.Proof.pre D 1 q44
                     let q46 := Cash.Proof.leaf ⟨262144, 0, 0⟩ q45
                     let q47 := Cash.Proof.pre (Cash.L.Lg q46) 1 Cash.Proof.eps
                     let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ q47
                     let q49 := Cash.Proof.pre D 1 Cash.Proof.eps
                     let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
                     let q51 := Cash.Proof.pre (Cash.L.Lg q50) 1 Cash.Proof.eps
                     let q52 := Cash.Proof.leaf ⟨0, 1, 0⟩ q51
                     let q53 := Cash.Proof.leaf ⟨262144, 0, 0⟩ q44
                     let q54 := Cash.Proof.pre (Cash.L.Lg q53) 1 Cash.Proof.eps
                     let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
                     let q56 := Cash.Proof.node (Cash.Proof.node q48 q52) q55
                     have q57 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q44)
                     have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨262144, 0, 0⟩) (⟨262144, 0, 0⟩) q57 rfl
                     have q59 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q50) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q53) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q46) q58
                       (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.both ℝ _ _ q55 _ _ q48 _ q48 (@Cash.Proof.left1 ℝ _ q48 q52 _ _ q48 (@Cash.Proof.cLeaf ℝ _ q51 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q48)) (@Cash.Proof.cLeaf ℝ _ q54 _ _
                       (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q48))
                     have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨262144, 0, 0⟩) (⟨262144, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q45) rfl
                     let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
                     have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
                     have q65 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q66 := Cash.Proof.left0 _ _ _ _ _ q65 (@Cash.Proof.azl ℝ q6 q50)
                     have q67 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl)
                     have q68 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q69 := @Cash.Proof.cLeaf ℝ q6 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q70 := Cash.Proof.both _ _ _ _ _ _ _ q68 q69 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q71 := @Cash.Proof.cLeaf ℝ q6 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q72 := Cash.Proof.both _ _ _ _ _ _ _ q65 q71 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q73 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ D _ q50 _ _ (@Cash.Proof.normAtom ℝ _ D) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q68) (@Cash.Proof.ajs ℝ _ q50 _)) d
                     have q74 := Cash.L.negD _ _ 6 q70 (Cash.L.negD _ _ 5 q72 (Cash.L.packD _ _ q73))
                     have q76 := fun (q64 : Cash.L.D q50 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q50) (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) q66 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q64 q67 q74
                       (@Cash.L.topD ℝ _ _) rfl
                     let q78 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
                     have q79 := Cash.Proof.preL g _ _ _ 6 (@Cash.Proof.epsL ℝ q6 q43)
                     have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 rfl
                     let q82 := Cash.Proof.pre g 6 Cash.Proof.eps
                     let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q82
                     have q84 := Cash.Proof.preB g _ _ _ 3 3 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                     have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 rfl
                     let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 3 Cash.Proof.eps)
                     have q88 := Cash.Proof.preB g _ _ _ 2 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                     have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q88 rfl
                     let q91 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 2 Cash.Proof.eps)
                     have q92 := Cash.Proof.preB g _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                     have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
                     let q95 := Cash.Proof.pre g 1 Cash.Proof.eps
                     let q96 := Cash.Proof.leaf ⟨1, 0, 0⟩ q95
                     have q97 := Cash.Proof.left0 _ _ _ _ _ q65 (@Cash.Proof.azl ℝ q6 q96)
                     have q98 := @Cash.Proof.cLeaf ℝ q6 q95 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q99 := Cash.Proof.both _ _ _ _ _ _ _ q68 q98 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q100 := @Cash.Proof.cLeaf ℝ q6 q95 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q101 := Cash.Proof.both _ _ _ _ _ _ _ q65 q100 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q102 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ g _ q96 _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q68) (@Cash.Proof.ajs ℝ _ q96 _)) h
                     have q103 := Cash.L.negD _ _ 6 q99 (Cash.L.negD _ _ 5 q101 (Cash.L.packD _ _ q102))
                     have q105 := fun (q94 : Cash.L.D q96 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q96) (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) q97
                       (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q94 q67 q103 (@Cash.L.topD ℝ _ _) rfl
                     have q107 := fun (q90 : Cash.L.D q91 6) => Cash.L.Product.conflict _ _ _ q93 _ _ _ (Cash.L.refute _ _ q105) (Cash.L.refute _ _ q105) q90 rfl
                     have q109 := fun (q86 : Cash.L.D q87 6) => Cash.L.Product.conflict _ _ _ q89 _ _ _ (Cash.L.refute _ _ q107) (Cash.L.refute _ _ q105) q86 rfl
                     have q111 := fun (q81 : Cash.L.D q83 6) => Cash.L.Product.conflict _ _ _ q85 _ _ _ (Cash.L.refute _ _ q109) (Cash.L.refute _ _ q109) q81 rfl
                     let q113 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                     have q114 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q2))
                     have q116 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q117 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q42) q116 (@Cash.Proof.azr ℝ q6 q113)
                     let q122 := Cash.Proof.pre q2 1 Cash.Proof.eps
                     have q123 := @Cash.Proof.cLeaf ℝ q6 q122 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q124 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q123
                     have q125 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q122)
                     have q126 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q124 q125
                     let q130 := Cash.Proof.pre (q t)⁻¹ 1 Cash.Proof.eps
                     have q131 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 (q t)))
                     let q137 := Cash.Proof.pre (q t) 1 Cash.Proof.eps
                     have q138 := @Cash.Proof.cLeaf ℝ q6 q137 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q139 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (q t)) q138
                     have q140 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q137)
                     have q141 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q139 q140
                     have q143 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q144 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q137)
                     have q145 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (q t)) q143 q144
                     have q146 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q145 (And.left (rate t))
                     have q148 := fun (q136 : q t ≤ 0) => have q142 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q141 q136 :); have q147 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q142) (Cash.L.negD _ _ 1 q138
                       (Cash.L.packD _ _ q146)) :); (Cash.L.botD _ q147 :)
                     have q149 := fun (q129 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q130) 6) => have q135 := (fun (q132 : 0 < (q t)⁻¹) => have q133 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _
                       (@Cash.Proof.normAtom ℝ _ _) q116 (@Cash.Proof.azr ℝ _ _)) q132 :); have q134 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q133) q129 :); (Cash.L.botD _ q134 :) :); (Or.elim (And.left q131) q135 q148 :)
                     let q151 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q130)
                     have q152 := Cash.Proof.preL ((q t)⁻¹) _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q43)
                     have q153 := Cash.Proof.preR g _ _ _ 6 (Cash.Proof.preL q2 _ _ _ 1 q152)
                     have q154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR D _ _ _ 1 q153) rfl
                     have q163 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q116 (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q6 t.L)
                     have q166 := fun (q162 : q2 < 0) => have q164 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q126 q162 :); have q165 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q164) (Cash.L.negD _ _ 5 q123
                       (Cash.L.packD _ _ q163)) :); (Cash.L.botD _ q165 :)
                     have q168 := fun (q157 : Cash.L.D q113 2) => have q161 := (fun (q158 : 0 ≤ q42) => have q159 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q117 q158 :); have q160 := (Cash.L.intersect _ 5 _
                       (Cash.L.packD _ _ q159) q157 :); (Cash.L.botD _ q160 :) :); (Or.elim (And.left (@Cash.Rules.inv_rule ℝ q6 q2)) q161 q166 :)
                     have q170 := fun (q156 : Cash.L.D q78 2) => Cash.L.Product.conflict _ _ _ q80 5 _ _ (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q85)) (Cash.L.refute _ _ q168) q156 rfl
                     have q172 := fun (q155 : Cash.L.D q62 2) => Cash.L.Product.conflict _ _ _ q63 _ _ _ (Cash.L.refute _ _ q76) (Cash.L.refute _ _ q170) q155 rfl
                     let q174 := Cash.Proof.pre D 1 (Cash.Proof.pre g 6 (Cash.Proof.pre q2 1 (Cash.Proof.pre (q t)⁻¹ 1 q43)))
                     let q176 := Cash.Proof.pre ℓ⁻¹ 1 Cash.Proof.eps
                     let q177 := Cash.Proof.pre D 1 (Cash.Proof.pre g 6 q176)
                     have q178 := Cash.Proof.preL g _ _ _ 6 (@Cash.Proof.epsL ℝ q6 q176)
                     have q179 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL D _ _ _ 1 q178) rfl
                     let q181 := Cash.Proof.pre D 1 q82
                     have q182 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q82)
                     have q183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q182 rfl
                     have q185 := fun (q180 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q181) 6) => Cash.L.Product.conflict _ _ _ q183 _ _ _ (Cash.L.refute _ _ q76) (Cash.L.refute _ _ q111) q180 rfl
                     have q187 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 ℓ))
                     have q189 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q176)
                     have q190 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (ℓ⁻¹)) q116 q189
                     let q195 := Cash.Proof.pre ℓ 1 Cash.Proof.eps
                     have q196 := @Cash.Proof.cLeaf ℝ q6 q195 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q197 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 ℓ) q196
                     have q198 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q195)
                     have q199 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q197 q198
                     have q201 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q195)
                     have q202 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 ℓ) q143 q201
                     have q203 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q202 l
                     have q205 := fun (q194 : ℓ ≤ 0) => have q200 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q199 q194 :); have q204 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q200) (Cash.L.negD _ _ 1 q196
                       (Cash.L.packD _ _ q203)) :); (Cash.L.botD _ q204 :)
                     have q206 := fun (q186 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q176) 6) => have q193 := (fun (q188 : 0 < ℓ⁻¹) => have q191 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q190 q188 :); have q192 := (Cash.L.intersect _ 1 _
                       (Cash.L.packD _ _ q191) q186 :); (Cash.L.botD _ q192 :) :); (Or.elim (And.left q187) q193 q205 :)
                     have q208 := fun (q175 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q177) 6) => Cash.L.Product.conflict _ _ _ q179 _ _ _ (Cash.L.refute _ _ q185) (Cash.L.refute _ _ q206) q175 rfl
                     have q209 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50000000, 0, 0⟩) (⟨50000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q177) rfl
                     have q210 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 0⟩) rfl) q209 (Cash.L.refute _ _ q208)
                     have q211 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q130)
                     have q212 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q211 rfl
                     have q213 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ q6 ((q t)⁻¹)) q212
                     have q214 := Eq.trans (@Cash.Rules.div_rule ℝ q6 q2 (q t)) q213
                     have q215 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q95) rfl
                     have q216 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 8) (@Cash.Proof.normAtom ℝ q6 g) q215
                     have q217 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q92 rfl
                     have q218 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q216) q217
                     have q219 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨8, 0, 0⟩) (⟨512, 0, 0⟩) q88 rfl
                     have q220 := Cash.Proof.mLeaf _ _ _ (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) (⟨262144, 0, 0⟩) q84 rfl
                     have q221 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powSucc _ _ _ _ _ q218 q216 q219) q220
                     have q222 := Cash.Proof.mLeaf _ _ _ (⟨262144, 0, 0⟩) (⟨1, 0, 0⟩) (⟨262144, 0, 0⟩) q79 rfl
                     have q223 := Cash.Proof.normMul _ _ _ _ _ q221 (@Cash.Proof.normAtom ℝ q6 q42) q222
                     have q224 := Eq.trans (@Cash.Rules.div_rule ℝ q6 ((8 * g) ^ 6 :) q2) q223
                     have q225 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 D) q224 q58
                     have q226 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨262144, 0, 0⟩) (⟨262144, 0, 0⟩) (Cash.Proof.preR D _ _ _ 1 q153) rfl
                     have q227 := Cash.Proof.mLeaf _ _ _ (⟨100000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q49) rfl
                     have q228 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 100000000) (@Cash.Proof.normAtom ℝ q6 D) q227
                     have q229 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 g)
                     have q230 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q229 q93) (@Cash.Proof.normAtom ℝ q6 g) q89
                     have q231 := Cash.Proof.mLeaf _ _ _ (⟨100000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) q182 rfl
                     have q232 := Cash.Proof.normMul _ _ _ _ _ q228 (Cash.Proof.powDouble _ _ _ _ q230 q85) q231
                     have q233 := Cash.Proof.mLeaf _ _ _ (⟨100000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) (Cash.Proof.preL D _ _ _ 1 q178) rfl
                     have q234 := Cash.Proof.normMul _ _ _ _ _ q232 (@Cash.Proof.normAtom ℝ q6 (ℓ⁻¹)) q233
                     have q235 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                     have q236 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 2) q235
                     have q237 := Cash.Proof.mLeaf _ _ _ (⟨100000000, 0, 0⟩) (⟨1, 0, 1⟩) (⟨50000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q177) rfl
                     have q238 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ ℓ) q234) q236 q237
                     have q239 := @Cash.Proof.cLeaf ℝ q6 q177 (⟨50000000, 0, 0⟩) (⟨0, 50000000, 0⟩) rfl
                     have q240 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) q238) q239
                     have q241 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q214 q225 q226) q240 (@Cash.Proof.ajs ℝ _ _ _)
                     have q243 := @Cash.Proof.cLeaf ℝ q6 q177 (⟨0, 50000000, 0⟩) (⟨50000000, 0, 0⟩) rfl
                     have q244 := @Cash.Proof.cLeaf ℝ q6 q174 (⟨262144, 0, 0⟩) (⟨0, 262144, 0⟩) rfl
                     have q245 := Cash.Proof.both _ _ _ _ _ _ _ q243 q244 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q246 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 0⟩) (⟨1, 0, 49999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q177) rfl
                     have q247 := Cash.Proof.mLeaf _ _ _ (⟨0, 262144, 0⟩) (⟨1, 0, 49999999⟩) (⟨0, 2048, 390624⟩) (@Cash.Proof.epsR ℝ q6 q174) rfl
                     have q248 := Cash.Proof.mulL _ _ _ _ _ _ q246 q247 (@Cash.Proof.aj ℝ _ _ _)
                     have q250 := @Cash.Proof.cLeaf ℝ q6 q177 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q251 := @Cash.Proof.cLeaf ℝ q6 q174 (⟨0, 2048, 390624⟩) (⟨2048, 0, 390624⟩) rfl
                     have q252 := Cash.Proof.both _ _ _ _ _ _ _ q250 q251 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q253 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 0⟩) (⟨0, 50000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q177) rfl
                     have q254 := Cash.Proof.mLeaf _ _ _ (⟨2048, 0, 390624⟩) (⟨50000000, 0, 0⟩) (⟨262144, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q174) rfl
                     have q255 := Cash.Proof.mulL _ _ _ _ _ _ q253 q254 (@Cash.Proof.aj ℝ _ _ _)
                     let q257 := Cash.Proof.leaf ⟨262144, 0, 0⟩ q174
                     let q258 := Cash.Proof.leaf ⟨50000000, 0, 0⟩ q177
                     have q259 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 50000000, 0⟩ q177) q257 q258 Cash.Proof.z q257 q243 (@Cash.Proof.azl ℝ q6 q257)
                     let q260 := Cash.Proof.pre (Cash.L.Lg q258) 1 Cash.Proof.eps
                     have q261 := @Cash.Proof.cLeaf ℝ q6 q260 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     let q262 := Cash.Proof.pre (Cash.L.Lg q257) 1 Cash.Proof.eps
                     let q263 := Cash.Proof.leaf ⟨1, 0, 0⟩ q262
                     have q264 := Cash.Proof.left0 _ _ _ _ _ q261 (@Cash.Proof.azl ℝ q6 q263)
                     have q265 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨262144, 0, 0⟩) (⟨262144, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q174) rfl
                     have q267 := @Cash.Proof.cLeaf ℝ q6 q260 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q268 := @Cash.Proof.cLeaf ℝ q6 q262 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q269 := Cash.Proof.both _ _ _ _ _ _ _ q267 q268 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     let q270 := Cash.Proof.leaf ⟨1, 0, 0⟩ q260
                     let q271 := Cash.Proof.leaf ⟨0, 1, 0⟩ q262
                     let q272 := Cash.Proof.node q270 q271
                     have q290 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 13157, 244395⟩) (⟨13157, 0, 244395⟩) (@Cash.Proof.epsR ℝ q6 q54) (@Eq.refl Bool true)
                     have q291 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 13157, 244395⟩) (⟨0, 13157, 244395⟩) (@Cash.Proof.epsR ℝ q6 q47) (@Eq.refl Bool true)
                     have q292 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 13157, 244395⟩) (⟨13157, 0, 244395⟩) (@Cash.Proof.epsR ℝ q6 q51) (@Eq.refl Bool true)
                     let q293 := Cash.Proof.leaf ⟨0, 13157, 244395⟩ q47
                     let q294 := Cash.Proof.leaf ⟨13157, 0, 244395⟩ q51
                     have q295 := Cash.Proof.mulL _ _ _ _ _ _ q291 q292 (@Cash.Proof.aj ℝ q6 q293 q294)
                     have q296 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q293 q294) (Cash.Proof.leaf ⟨13157, 0, 244395⟩ q54)
                     let q299 := Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps
                     let q300 := Cash.Proof.leaf ⟨1, 0, 0⟩ q299
                     let q301 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨262144, 0, 0⟩ q82)) 1 Cash.Proof.eps
                     let q302 := Cash.Proof.leaf ⟨1, 0, 0⟩ q301
                     let q303 := Cash.Proof.node q300 (Cash.Proof.node q55 q302)
                     have q304 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨262144, 0, 0⟩ q82)
                     have q305 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q2 q2 _ q113 (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ q6 q42)) (@Cash.Proof.normAtom ℝ q6 (log q2⁻¹))
                     have q306 := @Cash.Proof.cLeaf ℝ q6 q299 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q307 := @Cash.Proof.cLeaf ℝ q6 q301 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     let q308 := Cash.Proof.leaf ⟨1, 0, 0⟩ q54
                     have q309 := Cash.Proof.left1 _ _ _ _ _ q307 (@Cash.Proof.azr ℝ q6 q308)
                     have q310 := Cash.Proof.both _ _ _ _ _ _ _ q306 q309 (@Cash.Proof.azl ℝ q6 q308)
                     have q311 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q304 q305 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q53) q222 (@Cash.Proof.ajs ℝ q6 q302 q300) q310
                     have q312 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨262144, 0, 0⟩) (⟨262144, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q44) rfl
                     have q315 := @Cash.Proof.cLeaf ℝ q6 q299 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q316 := @Cash.Proof.cLeaf ℝ q6 q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q317 := @Cash.Proof.cLeaf ℝ q6 q301 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q318 := @Cash.Proof.both ℝ _ q55 q302 q308 (Cash.Proof.leaf ⟨0, 1, 0⟩ q301) Cash.Proof.z Cash.Proof.z Cash.Proof.z q316 q317 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q319 := Cash.Proof.both _ _ _ _ _ _ _ q315 q318 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q323 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13157, 0, 244395⟩) (⟨13157, 0, 244395⟩) (@Cash.Proof.epsR ℝ q6 q299) rfl
                     have q324 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨13157, 0, 244395⟩) (⟨0, 13157, 244395⟩) (@Cash.Proof.epsR ℝ q6 q54) rfl
                     have q325 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13157, 0, 244395⟩) (⟨13157, 0, 244395⟩) (@Cash.Proof.epsR ℝ q6 q301) rfl
                     let q326 := Cash.Proof.leaf ⟨0, 13157, 244395⟩ q54
                     let q327 := Cash.Proof.leaf ⟨13157, 0, 244395⟩ q301
                     have q328 := Cash.Proof.mulL _ _ _ _ _ _ q324 q325 (@Cash.Proof.aj ℝ q6 q326 q327)
                     let q329 := Cash.Proof.leaf ⟨13157, 0, 244395⟩ q299
                     have q330 := @Cash.Proof.aj ℝ q6 q329 (Cash.Proof.node q326 q327)
                     let q334 := Cash.Proof.leaf ⟨100000000, 0, 0⟩ q177
                     let q335 := Cash.Proof.pre (Cash.L.Lg q334) 1 Cash.Proof.eps
                     let q336 := Cash.Proof.leaf ⟨1, 0, 0⟩ q335
                     let q337 := Cash.Proof.leaf ⟨100000000, 0, 0⟩ q181
                     let q338 := Cash.Proof.pre (Cash.L.Lg q337) 1 Cash.Proof.eps
                     let q339 := Cash.Proof.leaf ⟨0, 1, 0⟩ q338
                     let q340 := Cash.Proof.pre (log ℓ⁻¹) 1 Cash.Proof.eps
                     let q341 := Cash.Proof.node (Cash.Proof.node q336 q339) (Cash.Proof.leaf ⟨0, 1, 0⟩ q340)
                     have q342 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q6 ℓ) (@Cash.Proof.normAtom ℝ q6 ℓ) (@Cash.Proof.normAtom ℝ q6 (ℓ⁻¹))
                     have q343 := Cash.L.linkGiven _ _ _ q342 (@Cash.Proof.normAtom ℝ q6 (log ℓ⁻¹))
                     let q344 := Cash.Proof.leaf ⟨1, 0, 0⟩ q338
                     have q345 := @Cash.Proof.aj ℝ q6 q344 (Cash.Proof.leaf ⟨1, 0, 0⟩ q340)
                     have q346 := @Cash.Proof.cLeaf ℝ q6 q338 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q347 := @Cash.Proof.left1 ℝ _ q336 q339 q344 Cash.Proof.z q336 q346 (@Cash.Proof.azr ℝ q6 q336)
                     have q348 := @Cash.Proof.cLeaf ℝ q6 q340 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q349 := @Cash.Proof.both ℝ _ (Cash.Proof.node q336 q339) (Cash.Proof.leaf ⟨0, 1, 0⟩ q340) q344 (Cash.Proof.leaf ⟨1, 0, 0⟩ q340) q336 Cash.Proof.z q336 q347 q348 (@Cash.Proof.azr ℝ q6 q336)
                     have q350 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q337) q343 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q334) q233 q345 q349
                     have q351 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q177) rfl
                     have q352 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 0⟩) rfl) q351 (@Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true) (Cash.L.refute _ _ q208))
                     have q353 := fun (q333 : Cash.L.D q341 3) => Cash.L.orClash _ _ _ _ q350 q352 q333
                     have q354 := @Cash.L.unpackD ℝ q6 q341 Cash.Proof.Kind.eq (Cash.L.refute _ _ q353)
                     have q355 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨13157, 0, 244395⟩) (⟨0, 13157, 244395⟩) (@Cash.Proof.epsR ℝ q6 q340) rfl
                     have q356 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13157, 0, 244395⟩) (⟨13157, 0, 244395⟩) (@Cash.Proof.epsR ℝ q6 q335) (@Eq.refl Bool true)
                     have q357 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨13157, 0, 244395⟩) (⟨0, 13157, 244395⟩) (@Cash.Proof.epsR ℝ q6 q338) (@Eq.refl Bool true)
                     let q358 := Cash.Proof.leaf ⟨13157, 0, 244395⟩ q335
                     let q359 := Cash.Proof.leaf ⟨0, 13157, 244395⟩ q338
                     have q360 := Cash.Proof.mulL _ _ _ _ _ _ q356 q357 (@Cash.Proof.aj ℝ q6 q358 q359)
                     let q361 := Cash.Proof.leaf ⟨0, 13157, 244395⟩ q340
                     have q362 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q358 q359) q361
                     have q363 := Cash.Proof.heqMul _ _ _ q354 (Cash.Proof.mulL _ _ _ _ _ _ q360 q355 q362)
                     let q364 := Cash.Proof.node q293 q329
                     let q365 := Cash.Proof.node q364 q358
                     have q366 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q364 q358) (@Cash.Proof.aj ℝ q6 q365 q294)
                     let q367 := Cash.Proof.node q365 q294
                     have q368 := Cash.Proof.right0 _ _ _ _ _ q366 (@Cash.Proof.aj ℝ q6 q367 q359)
                     have q369 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q367 q359) (Cash.Proof.node q361 q327)
                     have q370 := Cash.Proof.both _ _ _ _ _ _ _ q368 (@Cash.Proof.ajs ℝ q6 q327 q361) q369
                     let q373 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨100000000, 0, 0⟩ q49)) 1 Cash.Proof.eps
                     let q374 := Cash.Proof.leaf ⟨1, 0, 0⟩ q373
                     let q375 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.node q374 q52) (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩
                       (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                     have q376 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                     have q377 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨8, 0, 0⟩) rfl
                     have q378 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                     have q379 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                     have q380 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                     have q381 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                     have q382 := Cash.L.assemble _ _ _ _ _ _ q7 q7 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q380 q381
                     have q383 := Cash.L.assemble _ _ _ _ _ _ q382 q382 (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) q378 q379
                     have q384 := Cash.L.assemble _ _ _ _ _ _ q383 q383 (@Cash.Proof.hpos ℝ q6 (⟨16, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨16, 0, 0⟩) rfl) q376 q377
                     have q385 := Cash.Proof.mLeaf _ _ _ (⟨390625, 0, 0⟩) (⟨256, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                     have q386 := Cash.L.assemble _ _ _ _ _ _ q8 q384 (@Cash.Proof.hpos ℝ q6 (⟨390625, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨256, 0, 0⟩) rfl) q385 (@Cash.Proof.ajs ℝ _ _ _)
                     have q387 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨100000000, 0, 0⟩ q49)
                     have q388 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                     have q389 := @Cash.Proof.cLeaf ℝ q6 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q390 := @Cash.Proof.left1 ℝ _ q374 q52 (Cash.Proof.leaf ⟨1, 0, 0⟩ q51) Cash.Proof.z q374 q389 (@Cash.Proof.azr ℝ q6 q374)
                     have q391 := Cash.Proof.both _ _ _ _ _ _ _ q390 q388 (@Cash.Proof.azr ℝ q6 q374)
                     have q392 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q393 := Cash.Proof.both _ _ _ _ _ _ _ q391 q392 (@Cash.Proof.azr ℝ q6 q374)
                     have q394 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q386 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q50) q387 q227 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) q393
                     have q395 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q49) rfl
                     have q396 := @Cash.L.weaken ℝ _ q50 1 3 rfl (Cash.L.refute _ _ q76)
                     have q397 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 0⟩) rfl) q395 q396
                     have q398 := fun (q372 : Cash.L.D q375 3) => Cash.L.orClash _ _ _ _ q394 q397 q372
                     have q399 := @Cash.L.unpackD ℝ q6 q375 Cash.Proof.Kind.eq (Cash.L.refute _ _ q398)
                     have q400 := Cash.Proof.mLeaf _ _ _ (⟨0, 8, 0⟩) (⟨13157, 0, 244395⟩) (⟨0, 26314, 61098⟩) q18 rfl
                     have q401 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13157, 0, 244395⟩) (⟨13157, 0, 244395⟩) (@Cash.Proof.epsR ℝ q6 q373) (@Eq.refl Bool true)
                     have q402 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨13157, 0, 244395⟩) (⟨0, 13157, 244395⟩) (@Cash.Proof.epsR ℝ q6 q51) rfl
                     let q403 := Cash.Proof.leaf ⟨13157, 0, 244395⟩ q373
                     let q404 := Cash.Proof.leaf ⟨0, 13157, 244395⟩ q51
                     have q405 := Cash.Proof.mulL _ _ _ _ _ _ q401 q402 (@Cash.Proof.aj ℝ q6 q403 q404)
                     let q406 := Cash.Proof.node q403 q404
                     have q407 := @Cash.Proof.aj ℝ q6 q406 (Cash.Proof.leaf ⟨0, 26314, 61098⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                     have q408 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨13157, 0, 244395⟩) (⟨0, 13157, 244395⟩) q20 rfl
                     have q409 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q406 (Cash.Proof.leaf ⟨0, 26314, 61098⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 13157, 244395⟩
                       (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                     have q410 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q405 q400 q407) q408 q409
                     have q411 := @Cash.Proof.cLeaf ℝ q6 q51 (⟨13157, 0, 244395⟩) (⟨0, 13157, 244395⟩) rfl
                     have q412 := @Cash.Proof.right1 ℝ _ q403 q404 q294 Cash.Proof.z q403 q411 (@Cash.Proof.azr ℝ q6 q403)
                     let q413 := Cash.Proof.node q365 q403
                     have q414 := @Cash.Proof.left1 ℝ _ q365 q294 q406 q403 q413 q412 (@Cash.Proof.aj ℝ q6 q365 q403)
                     have q415 := @Cash.Proof.aj ℝ q6 q359 (Cash.Proof.leaf ⟨0, 26314, 61098⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                     let q416 := Cash.Proof.node q359 (Cash.Proof.leaf ⟨0, 26314, 61098⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                     have q417 := Cash.Proof.both _ _ _ _ _ _ _ q414 q415 (@Cash.Proof.aj ℝ q6 q413 q416)
                     have q418 := @Cash.Proof.aj ℝ q6 q327 (Cash.Proof.leaf ⟨0, 13157, 244395⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                     let q419 := Cash.Proof.node q327 (Cash.Proof.leaf ⟨0, 13157, 244395⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                     have q420 := Cash.Proof.left1 _ _ _ _ _ q418 (@Cash.Proof.aj ℝ q6 q361 q419)
                     let q421 := Cash.Proof.node q361 q419
                     have q422 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q413 q416) q421
                     have q424 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨49791748735309316967, 0, 12219799999999⟩ Cash.Proof.eps) q413
                     have q425 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 718343079993, 122197⟩) (⟨0, 26314, 61098⟩) (⟨0, 718343132621, 122197⟩) rfl
                     have q426 := @Cash.Proof.aj ℝ q6 q359 (Cash.Proof.leaf ⟨0, 718343132621, 122197⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                     let q427 := Cash.Proof.node (Cash.Proof.leaf ⟨49791748735309316967, 0, 12219799999999⟩ Cash.Proof.eps) q413
                     let q428 := Cash.Proof.node q359 (Cash.Proof.leaf ⟨0, 718343132621, 122197⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                     have q429 := Cash.Proof.both _ _ _ _ _ _ _ q424 (Cash.Proof.right1 _ _ _ _ _ q425 q426) (@Cash.Proof.aj ℝ q6 q427 q428)
                     have q430 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q427 q428) q421
                     let q433 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨8, 0, 0⟩ q95)) 1 Cash.Proof.eps
                     let q434 := Cash.Proof.leaf ⟨1, 0, 0⟩ q433
                     let q435 := Cash.Proof.pre (Cash.L.Lg q96) 1 Cash.Proof.eps
                     let q436 := Cash.Proof.node (Cash.Proof.node q434 (Cash.Proof.leaf ⟨0, 1, 0⟩ q435)) (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                     have q437 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨8, 0, 0⟩ q95)
                     have q438 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                     have q439 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                     have q440 := Cash.L.assemble _ _ _ _ _ _ q382 q7 (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q438 q439
                     let q441 := Cash.Proof.leaf ⟨1, 0, 0⟩ q435
                     have q442 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q441
                     have q443 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                     have q444 := @Cash.Proof.cLeaf ℝ q6 q435 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q445 := Cash.Proof.left1 _ _ _ _ _ q444 (@Cash.Proof.azr ℝ q6 q434)
                     have q446 := Cash.Proof.both _ _ _ _ _ _ _ q445 q443 (@Cash.Proof.azr ℝ q6 q434)
                     have q447 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q440 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q96) q437 q215 q442 q446
                     have q448 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q95) rfl
                     have q449 := @Cash.L.weaken ℝ _ q96 1 3 rfl (Cash.L.refute _ _ q105)
                     have q450 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl) q448 q449
                     have q451 := fun (q432 : Cash.L.D q436 3) => Cash.L.orClash _ _ _ _ q447 q450 q432
                     have q452 := @Cash.L.unpackD ℝ q6 q436 Cash.Proof.Kind.eq (Cash.L.refute _ _ q451)
                     have q453 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨0, 39471, 122197⟩) (⟨118413, 0, 122197⟩) q18 rfl
                     have q454 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 39471, 122197⟩) (⟨0, 39471, 122197⟩) (@Cash.Proof.epsR ℝ q6 q433) (@Eq.refl Bool true)
                     have q455 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 39471, 122197⟩) (⟨39471, 0, 122197⟩) (@Cash.Proof.epsR ℝ q6 q435) rfl
                     let q456 := Cash.Proof.leaf ⟨0, 39471, 122197⟩ q433
                     let q457 := Cash.Proof.leaf ⟨39471, 0, 122197⟩ q435
                     have q458 := Cash.Proof.mulL _ _ _ _ _ _ q454 q455 (@Cash.Proof.aj ℝ q6 q456 q457)
                     have q459 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q456 q457) (Cash.Proof.leaf ⟨118413, 0, 122197⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                     have q460 := Cash.Proof.heqMul _ _ _ q452 (Cash.Proof.mulL _ _ _ _ _ _ q458 q453 q459)
                     let q461 := Cash.Proof.pre (log ℓ) 1 Cash.Proof.eps
                     have q462 := @Cash.Proof.cLeaf ℝ q6 q461 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q463 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log ℓ)) q462
                     have q464 := @Cash.Proof.cLeaf ℝ q6 q340 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q465 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log ℓ⁻¹)) q464
                     have q466 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q461) (Cash.Proof.leaf ⟨0, 1, 0⟩ q340)
                     have q467 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q463 q465 q466) (And.right (And.right (Cash.L.Rules.inv ℓ)))
                     have q468 := @Cash.Proof.cLeaf ℝ q6 q461 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q469 := Cash.Proof.both _ _ _ _ _ _ _ q468 q348 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     let q470 := Cash.Proof.leaf ⟨1, 0, 0⟩ q461
                     have q471 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q470 (Cash.Proof.leaf ⟨1, 0, 0⟩ q340)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q469 (Cash.L.packD _ _ q467))
                     have q472 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13157, 0, 244395⟩) (⟨13157, 0, 244395⟩) (@Cash.Proof.epsR ℝ q6 q461) rfl
                     have q473 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13157, 0, 244395⟩) (⟨13157, 0, 244395⟩) (@Cash.Proof.epsR ℝ q6 q340) rfl
                     have q474 := Cash.Proof.mulL _ _ _ _ _ _ q472 q473 (@Cash.Proof.aj ℝ _ _ _)
                     have q475 := @Cash.Proof.aj ℝ q6 q456 (Cash.Proof.leaf ⟨13157, 0, 244395⟩ q461)
                     let q476 := Cash.Proof.node q456 (Cash.Proof.leaf ⟨13157, 0, 244395⟩ q461)
                     have q477 := Cash.Proof.left0 _ _ _ _ _ q475 (@Cash.Proof.aj ℝ q6 q476 q457)
                     let q478 := Cash.Proof.node q476 q457
                     have q479 := @Cash.Proof.aj ℝ q6 q478 (Cash.Proof.leaf ⟨118413, 0, 122197⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                     let q480 := Cash.Proof.leaf ⟨13157, 0, 244395⟩ q340
                     have q481 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q478 (Cash.Proof.leaf ⟨118413, 0, 122197⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q480
                     have q482 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q477 q479) q481
                     have q483 := Cash.Proof.hadd _ _ _ _ _ q460 (Cash.Proof.heqMul _ _ _ q471 q474) q482
                     let q485 := Cash.Proof.leaf ⟨0, 1, 0⟩ q260
                     let q486 := Cash.Proof.node q336 (Cash.Proof.node q485 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                     have q487 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                     have q488 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) q7 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q487 q29
                     have q489 := @Cash.Proof.aj ℝ q6 q336 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                     have q490 := @Cash.Proof.cLeaf ℝ q6 q335 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q491 := @Cash.Proof.left1 ℝ _ q270 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q270 q24 (@Cash.Proof.azr ℝ q6 q270)
                     have q492 := Cash.Proof.both _ _ _ _ _ _ _ q490 q491 (@Cash.Proof.azl ℝ q6 q270)
                     have q493 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q334) q488 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q258) q237 q489 q492
                     have q495 := fun (q484 : Cash.L.D q486 3) => Cash.L.orClash _ _ _ _ q493 (@Cash.L.posScaleD ℝ _ _ q258 _ 3 (@Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 0⟩) rfl) q209 (@Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true)
                       (Cash.L.refute _ _ q208))) (@Cash.L.negD ℝ _ q486 _ 3 (@Cash.Proof.both ℝ _ q336 _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q335 _ _ (@Eq.refl Bool true)) (@Cash.Proof.both ℝ _ q485 _ q270 _ _ _ _ q261 q29
                       (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q484)
                     have q496 := @Cash.L.unpackD ℝ q6 q486 Cash.Proof.Kind.eq (Cash.L.refute _ _ q495)
                     have q497 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 13157, 244395⟩) (⟨0, 13157, 244395⟩) (@Cash.Proof.epsR ℝ q6 q335) rfl
                     have q498 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 13157, 244395⟩) (⟨13157, 0, 244395⟩) (@Cash.Proof.epsR ℝ q6 q260) rfl
                     have q499 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 13157, 244395⟩) (⟨13157, 0, 244395⟩) q18 rfl
                     have q500 := Cash.Proof.mulL _ _ _ _ _ _ q498 q499 (@Cash.Proof.aj ℝ _ _ _)
                     let q501 := Cash.Proof.leaf ⟨0, 13157, 244395⟩ q335
                     let q502 := Cash.Proof.leaf ⟨13157, 0, 244395⟩ q260
                     have q503 := @Cash.Proof.aj ℝ q6 q501 (Cash.Proof.node q502 (Cash.Proof.leaf ⟨13157, 0, 244395⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                     have q504 := Cash.Proof.heqMul _ _ _ q496 (Cash.Proof.mulL _ _ _ _ _ _ q497 q500 q503)
                     let q506 := Cash.Proof.pre (Cash.L.Lg q83) 1 Cash.Proof.eps
                     let q507 := Cash.Proof.leaf ⟨1, 0, 0⟩ q506
                     let q508 := Cash.Proof.node q374 (Cash.Proof.node q507 q339)
                     have q509 := @Cash.Proof.cLeaf ℝ q6 q373 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q510 := @Cash.Proof.cLeaf ℝ q6 q506 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q511 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q506) q344 q507 Cash.Proof.z q344 q510 (@Cash.Proof.azl ℝ q6 q344)
                     have q512 := Cash.Proof.both _ _ _ _ _ _ _ q509 q511 (@Cash.Proof.azl ℝ q6 q344)
                     have q513 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q387 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q83) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q337) q231 (@Cash.Proof.aj ℝ q6 q374 q507) q512
                     have q514 := @Cash.Proof.cLeaf ℝ q6 q373 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q515 := @Cash.Proof.cLeaf ℝ q6 q506 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q516 := @Cash.Proof.both ℝ _ q507 q339 (Cash.Proof.leaf ⟨0, 1, 0⟩ q506) q344 Cash.Proof.z Cash.Proof.z Cash.Proof.z q515 q346 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q517 := Cash.Proof.both _ _ _ _ _ _ _ q514 q516 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q518 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q181) rfl
                     have q519 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 0⟩) rfl) q518 (@Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true) (Cash.L.refute _ _ q185))
                     have q521 := fun (q505 : Cash.L.D q508 3) => Cash.L.orClash _ _ _ _ q513 q519 (Cash.L.negD _ _ _ q517 q505)
                     have q522 := @Cash.L.unpackD ℝ q6 q508 Cash.Proof.Kind.eq (Cash.L.refute _ _ q521)
                     have q523 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 13157, 244395⟩) (⟨0, 13157, 244395⟩) (@Cash.Proof.epsR ℝ q6 q373) rfl
                     have q524 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 13157, 244395⟩) (⟨0, 13157, 244395⟩) (@Cash.Proof.epsR ℝ q6 q506) (@Eq.refl Bool true)
                     have q525 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 13157, 244395⟩) (⟨13157, 0, 244395⟩) (@Cash.Proof.epsR ℝ q6 q338) rfl
                     let q526 := Cash.Proof.leaf ⟨0, 13157, 244395⟩ q506
                     let q527 := Cash.Proof.leaf ⟨13157, 0, 244395⟩ q338
                     have q528 := Cash.Proof.mulL _ _ _ _ _ _ q524 q525 (@Cash.Proof.aj ℝ q6 q526 q527)
                     let q529 := Cash.Proof.leaf ⟨0, 13157, 244395⟩ q373
                     have q530 := @Cash.Proof.aj ℝ q6 q529 (Cash.Proof.node q526 q527)
                     have q531 := Cash.Proof.heqMul _ _ _ q522 (Cash.Proof.mulL _ _ _ _ _ _ q523 q528 q530)
                     have q532 := Cash.Proof.hadd _ _ _ _ _ q504 q531 (@Cash.Proof.both ℝ _ q501 _ q529 _ _ _ _ (@Cash.Proof.aj ℝ _ q501 q529) (@Cash.Proof.both ℝ _ q502 _ q526 q527 _ _ _ (@Cash.Proof.aj ℝ _ q502 q526)
                       (@Cash.Proof.ajs ℝ _ _ q527) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                     let q534 := Cash.Proof.pre (Cash.L.Lg q91) 1 Cash.Proof.eps
                     let q535 := Cash.Proof.leaf ⟨1, 0, 0⟩ q534
                     let q536 := Cash.Proof.pre (Cash.L.Lg q87) 1 Cash.Proof.eps
                     let q537 := Cash.Proof.node q441 (Cash.Proof.node q535 (Cash.Proof.leaf ⟨0, 1, 0⟩ q536))
                     have q538 := @Cash.Proof.cLeaf ℝ q6 q534 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q539 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q536)
                     have q540 := Cash.Proof.both _ _ _ _ _ _ _ q444 (Cash.Proof.left0 _ _ _ _ _ q538 q539) q539
                     have q541 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q91) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q96) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q87) q89
                       (@Cash.Proof.ajs ℝ q6 q535 q441) q540
                     have q542 := @Cash.L.weaken ℝ _ q87 1 3 rfl (Cash.L.refute _ _ q109)
                     have q543 := @Cash.Proof.cLeaf ℝ q6 q435 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q544 := @Cash.Proof.cLeaf ℝ q6 q534 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q545 := @Cash.Proof.cLeaf ℝ q6 q536 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q546 := @Cash.Proof.both ℝ _ q535 (Cash.Proof.leaf ⟨0, 1, 0⟩ q536) (Cash.Proof.leaf ⟨0, 1, 0⟩ q534) (Cash.Proof.leaf ⟨1, 0, 0⟩ q536) Cash.Proof.z Cash.Proof.z Cash.Proof.z q544 q545
                       (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q547 := Cash.Proof.both _ _ _ _ _ _ _ q543 q546 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q549 := fun (q533 : Cash.L.D q537 3) => Cash.L.orClash _ _ _ _ q541 q542 (Cash.L.negD _ _ _ q547 q533)
                     have q550 := @Cash.L.unpackD ℝ q6 q537 Cash.Proof.Kind.eq (Cash.L.refute _ _ q549)
                     have q551 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 13157, 122197⟩) (⟨0, 13157, 122197⟩) (@Cash.Proof.epsR ℝ q6 q435) rfl
                     have q552 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 13157, 122197⟩) (⟨0, 13157, 122197⟩) (@Cash.Proof.epsR ℝ q6 q534) rfl
                     have q553 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 13157, 122197⟩) (⟨13157, 0, 122197⟩) (@Cash.Proof.epsR ℝ q6 q536) (@Eq.refl Bool true)
                     let q554 := Cash.Proof.leaf ⟨0, 13157, 122197⟩ q534
                     let q555 := Cash.Proof.leaf ⟨13157, 0, 122197⟩ q536
                     have q556 := Cash.Proof.mulL _ _ _ _ _ _ q552 q553 (@Cash.Proof.aj ℝ q6 q554 q555)
                     let q557 := Cash.Proof.leaf ⟨0, 13157, 122197⟩ q435
                     let q558 := Cash.Proof.node q554 q555
                     have q559 := Cash.Proof.mulL _ _ _ _ _ _ q551 q556 (@Cash.Proof.aj ℝ q6 q557 q558)
                     let q560 := Cash.Proof.node q502 q526
                     let q561 := Cash.Proof.node q560 q557
                     let q562 := Cash.Proof.node q527 (Cash.Proof.leaf ⟨13157, 0, 244395⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                     have q563 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q560 q557) (@Cash.Proof.aj ℝ q6 q561 q562)
                     let q564 := Cash.Proof.node q501 q529
                     let q565 := Cash.Proof.node q561 q562
                     have q566 := Cash.Proof.left1 _ _ _ _ _ q563 (@Cash.Proof.aj ℝ q6 q564 q565)
                     have q567 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q564 q565) q558
                     have q568 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q532 (Cash.Proof.heqMul _ _ _ q550 q559) (Cash.Proof.right0 _ _ _ _ _ q566 q567)
                     have q569 := @Cash.Proof.aLeaf ℝ q6 q435 (⟨39471, 0, 122197⟩) (⟨0, 13157, 122197⟩) (⟨13157, 0, 61098⟩) rfl
                     let q570 := Cash.Proof.leaf ⟨13157, 0, 61098⟩ q435
                     have q571 := Cash.Proof.right1 _ _ _ _ _ q569 (@Cash.Proof.aj ℝ q6 q560 q570)
                     let q572 := Cash.Proof.node q560 q570
                     have q573 := Cash.Proof.left1 _ _ _ _ _ q571 (@Cash.Proof.aj ℝ q6 q476 q572)
                     have q574 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨118413, 0, 122197⟩) (⟨13157, 0, 244395⟩) (⟨249983, 0, 244395⟩) rfl
                     have q575 := @Cash.Proof.aj ℝ q6 q527 (Cash.Proof.leaf ⟨249983, 0, 244395⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                     let q576 := Cash.Proof.node q476 q572
                     let q577 := Cash.Proof.node q527 (Cash.Proof.leaf ⟨249983, 0, 244395⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                     have q578 := Cash.Proof.both _ _ _ _ _ _ _ q573 (Cash.Proof.right1 _ _ _ _ _ q574 q575) (@Cash.Proof.aj ℝ q6 q576 q577)
                     let q579 := Cash.Proof.node q576 q577
                     have q580 := Cash.Proof.right1 _ _ _ _ _ q578 (@Cash.Proof.aj ℝ q6 q564 q579)
                     let q581 := Cash.Proof.node q555 q480
                     have q582 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q480 q555) (@Cash.Proof.aj ℝ q6 q554 q581)
                     have q583 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q564 q579) (Cash.Proof.node q554 q581)
                     have q584 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q483 q568 (Cash.Proof.both _ _ _ _ _ _ _ q580 q582 q583)
                     let q586 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre g 3 Cash.Proof.eps))) 1 Cash.Proof.eps
                     let q587 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre g 2 Cash.Proof.eps))) 1 Cash.Proof.eps
                     let q588 := Cash.Proof.leaf ⟨1, 0, 0⟩ q587
                     let q589 := Cash.Proof.node (Cash.Proof.node q434 (Cash.Proof.leaf ⟨0, 1, 0⟩ q586)) q588
                     have q590 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre g 2 Cash.Proof.eps))
                     have q591 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre g 3 Cash.Proof.eps))
                     have q592 := @Cash.Proof.cLeaf ℝ q6 q587 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q593 := @Cash.Proof.cLeaf ℝ q6 q433 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     let q594 := Cash.Proof.leaf ⟨1, 0, 0⟩ q586
                     have q595 := Cash.Proof.left0 _ _ _ _ _ q593 (@Cash.Proof.azl ℝ q6 q594)
                     have q596 := Cash.Proof.both _ _ _ _ _ _ _ q595 q592 (@Cash.Proof.azr ℝ q6 q594)
                     have q597 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q590 q437 q591 q219 (@Cash.Proof.ajs ℝ q6 q588 q434) q596
                     have q598 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre g 3 Cash.Proof.eps)
                     have q599 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) q598 rfl
                     have q600 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨512, 0, 0⟩) rfl) q599 q542
                     have q601 := @Cash.Proof.cLeaf ℝ q6 q587 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q602 := @Cash.Proof.cLeaf ℝ q6 q433 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q603 := @Cash.Proof.cLeaf ℝ q6 q586 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q604 := @Cash.Proof.both ℝ _ q434 (Cash.Proof.leaf ⟨0, 1, 0⟩ q586) (Cash.Proof.leaf ⟨0, 1, 0⟩ q433) q594 Cash.Proof.z Cash.Proof.z Cash.Proof.z q602 q603 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q605 := Cash.Proof.both _ _ _ _ _ _ _ q604 q601 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q607 := fun (q585 : Cash.L.D q589 3) => Cash.L.orClash _ _ _ _ q597 q600 (Cash.L.negD _ _ _ q605 q585)
                     have q608 := @Cash.L.unpackD ℝ q6 q589 Cash.Proof.Kind.eq (Cash.L.refute _ _ q607)
                     have q609 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13157, 0, 122197⟩) (⟨13157, 0, 122197⟩) (@Cash.Proof.epsR ℝ q6 q587) rfl
                     have q610 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13157, 0, 122197⟩) (⟨13157, 0, 122197⟩) (@Cash.Proof.epsR ℝ q6 q433) rfl
                     have q611 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨13157, 0, 122197⟩) (⟨0, 13157, 122197⟩) (@Cash.Proof.epsR ℝ q6 q586) rfl
                     let q612 := Cash.Proof.leaf ⟨13157, 0, 122197⟩ q433
                     let q613 := Cash.Proof.leaf ⟨0, 13157, 122197⟩ q586
                     have q614 := Cash.Proof.mulL _ _ _ _ _ _ q610 q611 (@Cash.Proof.aj ℝ q6 q612 q613)
                     let q615 := Cash.Proof.leaf ⟨13157, 0, 122197⟩ q587
                     have q616 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q612 q613) q615
                     have q617 := Cash.Proof.heqMul _ _ _ q608 (Cash.Proof.mulL _ _ _ _ _ _ q614 q609 q616)
                     let q619 := Cash.Proof.pre (log q2) 1 Cash.Proof.eps
                     let q620 := Cash.Proof.leaf ⟨1, 0, 0⟩ q619
                     let q621 := Cash.Proof.pre (Cash.L.Lg q151) 1 Cash.Proof.eps
                     let q622 := Cash.Proof.pre (log (q t)⁻¹) 1 Cash.Proof.eps
                     let q623 := Cash.Proof.leaf ⟨1, 0, 0⟩ q622
                     let q624 := Cash.Proof.node q620 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q621) q623)
                     have q625 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ q6 (log q2))
                     have q626 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (q t)) (@Cash.Proof.normAtom ℝ q6 (q t)) (@Cash.Proof.normAtom ℝ q6 ((q t)⁻¹))) (@Cash.Proof.normAtom ℝ q6 (log (q t)⁻¹))
                     have q627 := @Cash.Proof.cLeaf ℝ q6 q619 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q628 := @Cash.Proof.cLeaf ℝ q6 q622 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     let q629 := Cash.Proof.leaf ⟨1, 0, 0⟩ q621
                     have q630 := Cash.Proof.left1 _ _ _ _ _ q628 (@Cash.Proof.azr ℝ q6 q629)
                     have q631 := Cash.Proof.both _ _ _ _ _ _ _ q627 q630 (@Cash.Proof.azl ℝ q6 q629)
                     have q632 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q625 q626 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q151) q212 (@Cash.Proof.aj ℝ q6 q620 q623) q631
                     have q634 := @Cash.Proof.cLeaf ℝ q6 q619 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q635 := @Cash.Proof.cLeaf ℝ q6 q621 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q636 := @Cash.Proof.cLeaf ℝ q6 q622 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q637 := Cash.Proof.both _ _ _ _ _ _ _ q635 q636 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q638 := Cash.Proof.both _ _ _ _ _ _ _ q634 q637 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q642 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13157, 0, 244395⟩) (⟨13157, 0, 244395⟩) (@Cash.Proof.epsR ℝ q6 q619) rfl
                     have q643 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨13157, 0, 244395⟩) (⟨0, 13157, 244395⟩) (@Cash.Proof.epsR ℝ q6 q621) rfl
                     have q644 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13157, 0, 244395⟩) (⟨13157, 0, 244395⟩) (@Cash.Proof.epsR ℝ q6 q622) rfl
                     have q645 := Cash.Proof.mulL _ _ _ _ _ _ q643 q644 (@Cash.Proof.aj ℝ _ _ _)
                     let q646 := Cash.Proof.leaf ⟨13157, 0, 244395⟩ q619
                     let q647 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 13157, 244395⟩ q621) (Cash.Proof.leaf ⟨13157, 0, 244395⟩ q622)
                     have q648 := Cash.Proof.mulL _ _ _ _ _ _ q642 q645 (@Cash.Proof.aj ℝ q6 q646 q647)
                     let q650 := Cash.Proof.leaf ⟨64, 0, 0⟩ q137
                     let q651 := Cash.Proof.pre (Cash.L.Lg q650) 1 Cash.Proof.eps
                     have q652 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 ℓ) (@Cash.Proof.normAtom ℝ q6 (log ℓ))
                     have q653 := @Cash.Proof.cLeaf ℝ q6 q195 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q654 := Cash.Proof.left0 _ _ _ _ _ q653 (@Cash.Proof.azl ℝ q6 q650)
                     have q655 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q137) rfl
                     have q656 := @Cash.L.topD ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q137)
                     have q657 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨64, 0, 0⟩) rfl) q655 q656
                     have q658 := @Cash.Proof.cLeaf ℝ q6 q137 (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) rfl
                     have q659 := Cash.Proof.both _ _ _ _ _ _ _ q196 q658 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q660 := @Cash.Proof.cLeaf ℝ q6 q137 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
                     have q661 := Cash.Proof.both _ _ _ _ _ _ _ q653 q660 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q662 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q137) rfl
                     have q663 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 64) (@Cash.Proof.normAtom ℝ q6 (q t)) q662
                     have q664 := @Cash.Proof.ajs ℝ q6 q650 (Cash.Proof.leaf ⟨0, 1, 0⟩ q195)
                     have q665 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q663 q197 q664) eq
                     have q666 := Cash.L.negD _ _ 6 q659 (Cash.L.negD _ _ 5 q661 (Cash.L.packD _ _ q665))
                     let q667 := Cash.Proof.leaf ⟨1, 0, 0⟩ q651
                     have q668 := Cash.Proof.left0 _ _ _ _ _ q468 (@Cash.Proof.azl ℝ q6 q667)
                     have q669 := @Cash.Proof.cLeaf ℝ q6 q651 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q670 := Cash.Proof.both _ _ _ _ _ _ _ q462 q669 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q672 := fun (q649 : Cash.L.D (Cash.Proof.node q470 (Cash.Proof.leaf ⟨0, 1, 0⟩ q651)) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q650) q652 q654 q668 _ 1 5 2 q657
                       (Cash.L.packD _ _ q203) q666 (Cash.L.negD _ _ _ q670 q649) (@Eq.refl Bool true)
                     have q673 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q461) q667) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q670 (Cash.L.refute _ _ q672))
                     have q674 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨13157, 0, 244395⟩) (⟨0, 13157, 244395⟩) (@Cash.Proof.epsR ℝ q6 q461) rfl
                     have q675 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13157, 0, 244395⟩) (⟨13157, 0, 244395⟩) (@Cash.Proof.epsR ℝ q6 q651) rfl
                     have q676 := Cash.Proof.mulL _ _ _ _ _ _ q674 q675 (@Cash.Proof.aj ℝ _ _ _)
                     have q677 := Cash.Proof.hmul _ _ _ _ _ q673 (@Cash.Proof.hpos ℝ q6 (⟨13157, 0, 244395⟩) rfl) q676
                     have q680 := @Cash.Proof.aLeaf ℝ q6 q433 (⟨0, 39471, 122197⟩) (⟨13157, 0, 122197⟩) (⟨0, 13157, 61098⟩) rfl
                     have q681 := @Cash.Proof.cLeaf ℝ q6 q461 (⟨13157, 0, 244395⟩) (⟨0, 13157, 244395⟩) rfl
                     let q682 := Cash.Proof.leaf ⟨0, 13157, 61098⟩ q433
                     have q683 := Cash.Proof.both _ _ _ _ _ _ _ q680 q681 (@Cash.Proof.azr ℝ q6 q682)
                     have q684 := Cash.Proof.left0 _ _ _ _ _ q683 (@Cash.Proof.aj ℝ q6 q682 q572)
                     let q685 := Cash.Proof.node q527 q646
                     have q686 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q527 q646) (@Cash.Proof.aj ℝ q6 q613 q685)
                     let q687 := Cash.Proof.node q613 q685
                     have q688 := @Cash.Proof.aj ℝ q6 q687 (Cash.Proof.leaf ⟨249983, 0, 244395⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                     let q689 := Cash.Proof.node q682 q572
                     let q690 := Cash.Proof.node q687 (Cash.Proof.leaf ⟨249983, 0, 244395⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                     have q691 := Cash.Proof.both _ _ _ _ _ _ _ q684 (Cash.Proof.left0 _ _ _ _ _ q686 q688) (@Cash.Proof.aj ℝ q6 q689 q690)
                     have q692 := @Cash.Proof.aj ℝ q6 q564 (Cash.Proof.node q689 q690)
                     let q693 := Cash.Proof.leaf ⟨13157, 0, 244395⟩ q651
                     let q694 := Cash.Proof.node q555 q693
                     have q695 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q555 q693) (@Cash.Proof.aj ℝ q6 q694 q480)
                     let q696 := Cash.Proof.node q554 q615
                     let q697 := Cash.Proof.node q694 q480
                     have q698 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q554 q615) q695 (@Cash.Proof.aj ℝ q6 q696 q697)
                     have q699 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q696 q697) q647
                     have q700 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q691 q692) (Cash.Proof.right0 _ _ _ _ _ q698 q699) (@Cash.Proof.aj ℝ _ _ _)
                     have q702 := @Cash.Proof.cLeaf ℝ q6 q335 (⟨13157, 0, 244395⟩) (⟨0, 13157, 244395⟩) rfl
                     have q703 := @Cash.Proof.left1 ℝ _ q364 q358 q501 Cash.Proof.z q364 q702 (@Cash.Proof.azr ℝ q6 q364)
                     have q704 := @Cash.Proof.cLeaf ℝ q6 q373 (⟨13157, 0, 244395⟩) (⟨0, 13157, 244395⟩) rfl
                     have q705 := @Cash.Proof.both ℝ _ q365 q403 q501 q529 q364 Cash.Proof.z q364 q703 q704 (@Cash.Proof.azr ℝ q6 q364)
                     have q706 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨49791748735309316967, 0, 12219799999999⟩ Cash.Proof.eps) q364
                     have q707 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 718343132621, 122197⟩) (⟨249983, 0, 244395⟩) (⟨0, 1436686015259, 244395⟩) rfl
                     have q708 := @Cash.Proof.cLeaf ℝ q6 q338 (⟨0, 13157, 244395⟩) (⟨13157, 0, 244395⟩) rfl
                     have q709 := @Cash.Proof.right0 ℝ _ q527 q646 q359 Cash.Proof.z q646 q708 (@Cash.Proof.azl ℝ q6 q646)
                     let q710 := Cash.Proof.node q613 q646
                     have q711 := @Cash.Proof.right1 ℝ _ q613 q685 q359 q646 q710 q709 (@Cash.Proof.aj ℝ q6 q613 q646)
                     have q712 := @Cash.Proof.aj ℝ q6 q710 (Cash.Proof.leaf ⟨0, 1436686015259, 244395⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                     have q713 := @Cash.Proof.aj ℝ q6 q689 (Cash.Proof.node q710 (Cash.Proof.leaf ⟨0, 1436686015259, 244395⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                     have q714 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q711 q707 q712) q713
                     have q715 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q705 q706) q714 (@Cash.Proof.aj ℝ _ _ _)
                     have q716 := @Cash.Proof.cLeaf ℝ q6 q340 (⟨0, 13157, 244395⟩) (⟨13157, 0, 244395⟩) rfl
                     have q717 := @Cash.Proof.right1 ℝ _ q694 q480 q361 Cash.Proof.z q694 q716 (@Cash.Proof.azr ℝ q6 q694)
                     have q718 := @Cash.Proof.right1 ℝ _ q696 q697 q361 q694 (Cash.Proof.node q696 q694) q717 (@Cash.Proof.aj ℝ q6 q696 q694)
                     have q719 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q696 q694) (Cash.Proof.node q419 q647)
                     have q720 := Cash.Proof.both _ _ _ _ _ _ _ q718 (@Cash.Proof.aj ℝ q6 q419 q647) q719
                     have q721 := Cash.Proof.both _ _ _ _ _ _ _ q715 q720 (@Cash.Proof.aj ℝ _ _ _)
                     have q723 := @Cash.Proof.aLeaf ℝ q6 q435 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                     have q724 := @Cash.Proof.cLeaf ℝ q6 q435 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                     have q725 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q435) q535 (Cash.Proof.leaf ⟨2, 0, 0⟩ q435) Cash.Proof.z q535 q724 (@Cash.Proof.azl ℝ q6 q535)
                     have q726 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q96) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q91) q93 q723 q725
                     have q727 := Cash.Proof.both _ _ _ _ _ _ _ q724 q544 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q728 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q435) rfl
                     have q729 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q534) rfl
                     have q730 := Cash.Proof.mulL _ _ _ _ _ _ q728 q729 (@Cash.Proof.aj ℝ _ q441 _)
                     have q731 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q730 (Cash.L.negD _ _ 4 q727 (Cash.L.packD _ _ q726))
                     have q732 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q441 (Cash.Proof.leaf ⟨0, 1, 1⟩ q534)) Cash.Proof.Kind.eq q731
                     have q733 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 13157, 61098⟩) (⟨0, 13157, 61098⟩) (@Cash.Proof.epsR ℝ q6 q435) rfl
                     have q734 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 13157, 61098⟩) (⟨13157, 0, 122197⟩) (@Cash.Proof.epsR ℝ q6 q534) rfl
                     have q735 := Cash.Proof.mulL _ _ _ _ _ _ q733 q734 (@Cash.Proof.aj ℝ _ _ _)
                     have q736 := @Cash.Proof.aLeaf ℝ q6 q433 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                     have q737 := @Cash.Proof.cLeaf ℝ q6 q433 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                     have q738 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q433) q588 (Cash.Proof.leaf ⟨2, 0, 0⟩ q433) Cash.Proof.z q588 q737 (@Cash.Proof.azl ℝ q6 q588)
                     have q739 := Cash.L.sqLinked _ _ _ _ _ _ q437 q590 q217 q736 q738
                     have q740 := Cash.Proof.both _ _ _ _ _ _ _ q737 q601 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q741 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q433) rfl
                     have q742 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q587) rfl
                     let q743 := Cash.Proof.leaf ⟨0, 1, 1⟩ q587
                     have q744 := Cash.Proof.mulL _ _ _ _ _ _ q741 q742 (@Cash.Proof.aj ℝ q6 q434 q743)
                     have q745 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q744 (Cash.L.negD _ _ 4 q740 (Cash.L.packD _ _ q739))
                     have q746 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q434 q743) Cash.Proof.Kind.eq q745
                     have q747 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13157, 0, 61098⟩) (⟨13157, 0, 61098⟩) (@Cash.Proof.epsR ℝ q6 q433) rfl
                     have q748 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨13157, 0, 61098⟩) (⟨0, 13157, 122197⟩) (@Cash.Proof.epsR ℝ q6 q587) rfl
                     let q749 := Cash.Proof.leaf ⟨13157, 0, 61098⟩ q433
                     let q750 := Cash.Proof.leaf ⟨0, 13157, 122197⟩ q587
                     have q751 := Cash.Proof.mulL _ _ _ _ _ _ q747 q748 (@Cash.Proof.aj ℝ q6 q749 q750)
                     have q752 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q732 q735) (Cash.Proof.heqMul _ _ _ q746 q751) (@Cash.Proof.both ℝ _ _ _ q749 q750 _ _ _ (@Cash.Proof.ajs ℝ _ _ q749) (@Cash.Proof.aj ℝ _ _ q750)
                       (@Cash.Proof.aj ℝ _ _ _))
                     have q753 := @Cash.Proof.aLeaf ℝ q6 q536 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                     have q754 := @Cash.Proof.cLeaf ℝ q6 q536 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                     have q755 := @Cash.Proof.left1 ℝ _ q507 (Cash.Proof.leaf ⟨0, 2, 0⟩ q536) (Cash.Proof.leaf ⟨2, 0, 0⟩ q536) Cash.Proof.z q507 q754 (@Cash.Proof.azr ℝ q6 q507)
                     have q756 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q87) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q83) q85 q753 q755
                     have q757 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13157, 0, 244395⟩) (⟨13157, 0, 244395⟩) (@Cash.Proof.epsR ℝ q6 q506) rfl
                     have q758 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨13157, 0, 244395⟩) (⟨0, 13157, 122197⟩) (@Cash.Proof.epsR ℝ q6 q536) rfl
                     let q759 := Cash.Proof.leaf ⟨13157, 0, 244395⟩ q506
                     let q760 := Cash.Proof.leaf ⟨0, 13157, 122197⟩ q536
                     have q761 := Cash.Proof.mulL _ _ _ _ _ _ q757 q758 (@Cash.Proof.aj ℝ q6 q759 q760)
                     have q762 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q756)) q761
                     let q764 := Cash.Proof.pre (log (q t)) 1 Cash.Proof.eps
                     let q765 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 5⟩ q764)) (Cash.Proof.leaf
                       ⟨0, 1, 5⟩ q651)
                     have q766 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                     have q767 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                     have q768 := Cash.L.assemble _ _ _ _ _ _ q440 q440 (@Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl) q766 q767
                     have q769 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 (q t)) (@Cash.Proof.normAtom ℝ q6 (log (q t)))
                     have q770 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨6, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q764)
                     have q771 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                     have q772 := @Cash.Proof.cLeaf ℝ q6 q764 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q773 := Cash.Proof.both _ _ _ _ _ _ _ q771 q772 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q774 := Cash.Proof.left0 _ _ _ _ _ q773 (@Cash.Proof.azl ℝ q6 q667)
                     have q775 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q768 q769 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q650) q662 q770 q774
                     have q776 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨64, 0, 0⟩) rfl) q655 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q146))
                     have q777 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q651) rfl
                     have q778 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) q18 rfl
                     have q779 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨6, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q764) rfl
                     have q780 := Cash.Proof.mulL _ _ _ _ _ _ q778 q779 (@Cash.Proof.aj ℝ _ _ _)
                     have q781 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q764)) q667
                     have q782 := @Cash.Proof.cLeaf ℝ q6 q651 (⟨0, 1, 5⟩) (⟨1, 0, 5⟩) rfl
                     have q783 := @Cash.Proof.cLeaf ℝ q6 q764 (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
                     have q784 := Cash.Proof.both _ _ _ _ _ _ _ q24 q783 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q785 := Cash.Proof.both _ _ _ _ _ _ _ q784 q782 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q787 := fun (q763 : Cash.L.D q765 3) => have q786 := (Cash.L.posScaleD _ _ _ 3 (@Cash.Proof.hpos ℝ q6 (⟨6, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q780 q777 q781) (Cash.L.negD _ _ _ q785 q763) :);
                       (Cash.L.orClash _ _ _ _ q775 q776 q786 :)
                     have q788 := @Cash.L.unpackD ℝ q6 q765 Cash.Proof.Kind.eq (Cash.L.refute _ _ q787)
                     have q789 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨39471, 0, 122197⟩) (⟨0, 13157, 244395⟩) (@Cash.Proof.epsR ℝ q6 q651) rfl
                     have q790 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨39471, 0, 122197⟩) (⟨39471, 0, 122197⟩) q18 rfl
                     have q791 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨39471, 0, 122197⟩) (⟨13157, 0, 244395⟩) (@Cash.Proof.epsR ℝ q6 q764) rfl
                     have q792 := Cash.Proof.mulL _ _ _ _ _ _ q790 q791 (@Cash.Proof.aj ℝ _ _ _)
                     let q793 := Cash.Proof.node (Cash.Proof.leaf ⟨39471, 0, 122197⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨13157, 0, 244395⟩ q764)
                     let q794 := Cash.Proof.leaf ⟨0, 13157, 244395⟩ q651
                     have q795 := Cash.Proof.mulL _ _ _ _ _ _ q792 q789 (@Cash.Proof.aj ℝ q6 q793 q794)
                     have q796 := Cash.Proof.hadd _ _ _ _ _ q762 (Cash.Proof.heqMul _ _ _ q788 q795) (@Cash.Proof.both ℝ _ q759 q760 q793 q794 _ _ _ (@Cash.Proof.aj ℝ _ q759 q793) (@Cash.Proof.aj ℝ _ q760 q794) (@Cash.Proof.aj ℝ _ _ _))
                     have q797 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ _ q620 _ (@Cash.Proof.normAtom ℝ q6 (log q2)) q634) (@Cash.Proof.normNeg ℝ _ _ q300 _
                       (@Cash.Proof.normAtom ℝ q6 (log q2⁻¹)) q315) (@Cash.Proof.ajs ℝ _ _ _)) (And.right (And.right (Cash.L.Rules.inv q2)))
                     have q798 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ q300 q620 _ _ _ q306 q627 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (Cash.L.packD _ _ q797)
                     have q799 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q300 q620) Cash.Proof.Kind.eq q798
                     have q800 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 13157, 244395⟩) (⟨0, 13157, 244395⟩) (@Cash.Proof.epsR ℝ q6 q299) rfl
                     have q801 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 13157, 244395⟩) (⟨0, 13157, 244395⟩) (@Cash.Proof.epsR ℝ q6 q619) rfl
                     have q802 := Cash.Proof.mulL _ _ _ _ _ _ q800 q801 (@Cash.Proof.aj ℝ _ _ _)
                     have q807 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨13157, 0, 244395⟩) (⟨0, 13157, 244395⟩) (@Cash.Proof.epsR ℝ q6 q260) rfl
                     have q808 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13157, 0, 244395⟩) (⟨13157, 0, 244395⟩) (@Cash.Proof.epsR ℝ q6 q262) rfl
                     have q809 := Cash.Proof.mulL _ _ _ _ _ _ q807 q808 (@Cash.Proof.aj ℝ _ _ _)
                     let q812 := Cash.Proof.leaf ⟨0, 13157, 244395⟩ q260
                     let q813 := Cash.Proof.leaf ⟨0, 13157, 244395⟩ q619
                     let q814 := Cash.Proof.node q812 q759
                     let q815 := Cash.Proof.node q813 q793
                     have q816 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q759 q812) (@Cash.Proof.ajs ℝ q6 q793 q813) (@Cash.Proof.aj ℝ q6 q814 q815)
                     let q817 := Cash.Proof.leaf ⟨0, 13157, 244395⟩ q299
                     let q818 := Cash.Proof.node q814 q815
                     have q819 := Cash.Proof.right1 _ _ _ _ _ q816 (@Cash.Proof.aj ℝ q6 q817 q818)
                     let q820 := Cash.Proof.node q760 q794
                     let q821 := Cash.Proof.leaf ⟨13157, 0, 244395⟩ q262
                     have q822 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q817 q818) (Cash.Proof.node q820 q821)
                     have q823 := Cash.Proof.both _ _ _ _ _ _ _ q819 (@Cash.Proof.aj ℝ q6 q820 q821) q822
                     let q825 := Cash.Proof.leaf ⟨0, 13157, 61098⟩ q435
                     let q826 := Cash.Proof.node q814 q825
                     have q827 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q825 q814) (@Cash.Proof.aj ℝ q6 q749 q826)
                     let q828 := Cash.Proof.node q749 q826
                     have q829 := Cash.Proof.right0 _ _ _ _ _ q827 (@Cash.Proof.aj ℝ q6 q828 q815)
                     let q830 := Cash.Proof.node q828 q815
                     have q831 := Cash.Proof.right1 _ _ _ _ _ q829 (@Cash.Proof.aj ℝ q6 q817 q830)
                     let q832 := Cash.Proof.node (Cash.Proof.leaf ⟨13157, 0, 122197⟩ q534) q750
                     let q833 := Cash.Proof.node q832 q820
                     have q834 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q832 q820) (@Cash.Proof.aj ℝ q6 q833 q821)
                     have q835 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q817 q830) (Cash.Proof.node q833 q821)
                     let q838 := Cash.Proof.node q48 (Cash.Proof.node q271 q629)
                     have q839 := @Cash.Proof.cLeaf ℝ q6 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q840 := @Cash.Proof.left1 ℝ _ q263 (Cash.Proof.leaf ⟨0, 1, 0⟩ q621) q629 Cash.Proof.z q263 q635 (@Cash.Proof.azr ℝ q6 q263)
                     have q841 := Cash.Proof.both _ _ _ _ _ _ _ q839 q840 (@Cash.Proof.azl ℝ q6 q263)
                     have q842 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q151) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q46) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q257) q226
                       (@Cash.Proof.ajs ℝ q6 q629 q48) q841
                     have q843 := @Cash.Proof.cLeaf ℝ q6 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q844 := @Cash.Proof.cLeaf ℝ q6 q621 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q845 := Cash.Proof.both _ _ _ _ _ _ _ q268 q844 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q846 := Cash.Proof.both _ _ _ _ _ _ _ q843 q845 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q850 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13157, 0, 244395⟩) (⟨13157, 0, 244395⟩) (@Cash.Proof.epsR ℝ q6 q47) rfl
                     have q851 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨13157, 0, 244395⟩) (⟨0, 13157, 244395⟩) (@Cash.Proof.epsR ℝ q6 q262) rfl
                     have q852 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13157, 0, 244395⟩) (⟨13157, 0, 244395⟩) (@Cash.Proof.epsR ℝ q6 q621) rfl
                     have q853 := Cash.Proof.mulL _ _ _ _ _ _ q851 q852 (@Cash.Proof.aj ℝ _ _ _)
                     let q854 := Cash.Proof.leaf ⟨13157, 0, 244395⟩ q47
                     let q855 := Cash.Proof.leaf ⟨0, 13157, 244395⟩ q262
                     let q856 := Cash.Proof.leaf ⟨13157, 0, 244395⟩ q621
                     have q857 := @Cash.Proof.aj ℝ q6 q854 (Cash.Proof.node q855 q856)
                     have q859 := @Cash.Proof.aLeaf ℝ q6 q586 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                     have q860 := @Cash.Proof.cLeaf ℝ q6 q586 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                     have q861 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q586) q302 (Cash.Proof.leaf ⟨2, 0, 0⟩ q586) Cash.Proof.z q302 q860 (@Cash.Proof.azl ℝ q6 q302)
                     have q862 := Cash.L.sqLinked _ _ _ _ _ _ q591 q304 q220 q859 q861
                     have q863 := Cash.Proof.both _ _ _ _ _ _ _ q860 q317 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q864 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q586) rfl
                     have q865 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q301) rfl
                     have q866 := Cash.Proof.mulL _ _ _ _ _ _ q864 q865 (@Cash.Proof.aj ℝ _ q594 _)
                     have q867 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q866 (Cash.L.negD _ _ 4 q863 (Cash.L.packD _ _ q862))
                     have q868 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q594 (Cash.Proof.leaf ⟨0, 1, 1⟩ q301)) Cash.Proof.Kind.eq q867
                     have q869 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13157, 0, 122197⟩) (⟨13157, 0, 122197⟩) (@Cash.Proof.epsR ℝ q6 q586) rfl
                     have q870 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨13157, 0, 122197⟩) (⟨0, 13157, 244395⟩) (@Cash.Proof.epsR ℝ q6 q301) rfl
                     have q871 := Cash.Proof.mulL _ _ _ _ _ _ q869 q870 (@Cash.Proof.aj ℝ _ _ _)
                     have q872 := @Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
                     have q873 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                     have q874 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                     have q875 := Cash.L.log2Lower _ _ q7 (Cash.Proof.left0 _ _ _ _ _ q873 q874)
                     have q876 := Cash.Proof.both _ _ _ _ _ _ _ q873 q24 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q877 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                     have q878 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q18 rfl
                     have q879 := Cash.Proof.mulL _ _ _ _ _ _ q877 q878 (@Cash.Proof.aj ℝ _ _ _)
                     have q880 := Cash.L.posScaleD _ _ _ 2 q872 q879 (Cash.L.negD _ _ 1 q876 (Cash.L.packD _ _ q875))
                     have q881 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                     have q882 := Cash.Proof.both _ _ _ _ _ _ _ q68 q881 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q883 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q882 q880)
                     have q884 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨49791748735309316967, 0, 12219799999999⟩) (⟨0, 49791748735309316967, 12219799999999⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                     have q885 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨49791748735309316967, 0, 12219799999999⟩) (⟨1436686180713, 0, 244395⟩) q18 rfl
                     have q886 := Cash.Proof.mulL _ _ _ _ _ _ q884 q885 (@Cash.Proof.aj ℝ _ _ _)
                     have q887 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q868 q871) (Cash.Proof.hmul _ _ _ _ _ q883 q37 q886) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _
                       (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                     have q889 := @Cash.Proof.cLeaf ℝ q6 q764 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q890 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log (q t))) q889
                     have q891 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log (q t)⁻¹)) q636
                     have q892 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q764) (Cash.Proof.leaf ⟨0, 1, 0⟩ q622)
                     have q893 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q890 q891 q892) (And.right (And.right (Cash.L.Rules.inv (q t))))
                     have q894 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ _ q623 _ _ _ q772 q628 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (Cash.L.packD _ _ q893)
                     have q895 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q764) q623) Cash.Proof.Kind.eq q894
                     have q896 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 13157, 244395⟩) (⟨0, 13157, 244395⟩) (@Cash.Proof.epsR ℝ q6 q764) rfl
                     have q897 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 13157, 244395⟩) (⟨0, 13157, 244395⟩) (@Cash.Proof.epsR ℝ q6 q622) rfl
                     have q898 := Cash.Proof.mulL _ _ _ _ _ _ q896 q897 (@Cash.Proof.aj ℝ _ _ _)
                     let q899 := Cash.Proof.leaf ⟨0, 13157, 244395⟩ q764
                     have q900 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1436686180713, 0, 244395⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q899
                     let q901 := Cash.Proof.leaf ⟨13157, 0, 122197⟩ q586
                     let q902 := Cash.Proof.node (Cash.Proof.leaf ⟨1436686180713, 0, 244395⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q899
                     have q903 := Cash.Proof.left1 _ _ _ _ _ q900 (@Cash.Proof.aj ℝ q6 q901 q902)
                     let q904 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 49791748735309316967, 12219799999999⟩ Cash.Proof.eps) q854
                     let q905 := Cash.Proof.node q901 q902
                     have q906 := Cash.Proof.left1 _ _ _ _ _ q903 (@Cash.Proof.aj ℝ q6 q904 q905)
                     let q907 := Cash.Proof.leaf ⟨0, 13157, 244395⟩ q622
                     let q908 := Cash.Proof.leaf ⟨0, 13157, 244395⟩ q301
                     let q909 := Cash.Proof.node q855 q908
                     let q910 := Cash.Proof.node q856 q907
                     have q911 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q856 q907) (@Cash.Proof.aj ℝ q6 q909 q910)
                     have q912 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q904 q905) (Cash.Proof.node q909 q910)
                     have q914 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨39471, 0, 122197⟩) (⟨1436686180713, 0, 244395⟩) (⟨1436686259655, 0, 244395⟩) rfl
                     have q915 := @Cash.Proof.cLeaf ℝ q6 q764 (⟨13157, 0, 244395⟩) (⟨0, 13157, 244395⟩) rfl
                     have q916 := Cash.Proof.both _ _ _ _ _ _ _ q914 q915 (@Cash.Proof.azr ℝ _ _)
                     let q917 := Cash.Proof.node q901 q813
                     have q918 := @Cash.Proof.aj ℝ q6 q917 (Cash.Proof.leaf ⟨1436686259655, 0, 244395⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                     have q919 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q813 q901) q916 q918
                     let q920 := Cash.Proof.node q917 (Cash.Proof.leaf ⟨1436686259655, 0, 244395⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                     have q921 := Cash.Proof.left1 _ _ _ _ _ q919 (@Cash.Proof.aj ℝ q6 q828 q920)
                     let q922 := Cash.Proof.node q854 q817
                     have q923 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 49791748735309316967, 12219799999999⟩ Cash.Proof.eps) q922
                     have q924 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q817 q854) q923
                     have q925 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 49791748735309316967, 12219799999999⟩ Cash.Proof.eps) q922) (Cash.Proof.node q828 q920)
                     have q926 := @Cash.Proof.cLeaf ℝ q6 q262 (⟨13157, 0, 244395⟩) (⟨0, 13157, 244395⟩) rfl
                     have q927 := @Cash.Proof.right0 ℝ _ q855 q908 q821 Cash.Proof.z q908 q926 (@Cash.Proof.azl ℝ q6 q908)
                     have q928 := @Cash.Proof.right0 ℝ _ q909 q910 q821 q908 (Cash.Proof.node q908 q910) q927 (@Cash.Proof.aj ℝ q6 q908 q910)
                     have q929 := @Cash.Proof.aj ℝ q6 q833 (Cash.Proof.node q908 q910)
                     have q930 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q924 q921 q925) (Cash.Proof.left1 _ _ _ _ _ q928 q929) (@Cash.Proof.aj ℝ _ _ _)
                     have q932 := @Cash.Proof.cLeaf ℝ q6 q433 (⟨0, 13157, 61098⟩) (⟨13157, 0, 61098⟩) rfl
                     have q933 := @Cash.Proof.cLeaf ℝ q6 q260 (⟨13157, 0, 244395⟩) (⟨0, 13157, 244395⟩) rfl
                     have q934 := @Cash.Proof.cLeaf ℝ q6 q506 (⟨0, 13157, 244395⟩) (⟨13157, 0, 244395⟩) rfl
                     have q935 := @Cash.Proof.both ℝ _ q502 q526 q812 q759 Cash.Proof.z Cash.Proof.z Cash.Proof.z q933 q934 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q936 := @Cash.Proof.cLeaf ℝ q6 q435 (⟨13157, 0, 61098⟩) (⟨0, 13157, 61098⟩) rfl
                     have q937 := @Cash.Proof.both ℝ _ q560 q570 q814 q825 Cash.Proof.z Cash.Proof.z Cash.Proof.z q935 q936 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q938 := @Cash.Proof.both ℝ _ q682 q572 q749 q826 Cash.Proof.z Cash.Proof.z Cash.Proof.z q932 q937 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q939 := @Cash.Proof.cLeaf ℝ q6 q586 (⟨0, 13157, 122197⟩) (⟨13157, 0, 122197⟩) rfl
                     have q940 := @Cash.Proof.cLeaf ℝ q6 q619 (⟨13157, 0, 244395⟩) (⟨0, 13157, 244395⟩) rfl
                     have q941 := Cash.Proof.both _ _ _ _ _ _ _ q939 q940 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q942 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1436686015259, 244395⟩) (⟨1436686259655, 0, 244395⟩) (⟨1, 0, 0⟩) rfl
                     have q943 := @Cash.Proof.both ℝ _ q710 (Cash.Proof.leaf ⟨0, 1436686015259, 244395⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q917 (Cash.Proof.leaf
                       ⟨1436686259655, 0, 244395⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q941 q942 q874
                     have q944 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨49791748735309316967, 0, 12219799999999⟩) (⟨0, 49791748735309316967, 12219799999999⟩) rfl
                     have q945 := @Cash.Proof.cLeaf ℝ q6 q47 (⟨0, 13157, 244395⟩) (⟨13157, 0, 244395⟩) rfl
                     have q946 := @Cash.Proof.cLeaf ℝ q6 q299 (⟨13157, 0, 244395⟩) (⟨0, 13157, 244395⟩) rfl
                     have q947 := @Cash.Proof.both ℝ _ q293 q329 q854 q817 Cash.Proof.z Cash.Proof.z Cash.Proof.z q945 q946 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q948 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨49791748735309316967, 0, 12219799999999⟩ Cash.Proof.eps) q364 (Cash.Proof.leaf
                       ⟨0, 49791748735309316967, 12219799999999⟩ Cash.Proof.eps) q922 Cash.Proof.z Cash.Proof.z Cash.Proof.z q944 q947 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q949 := Cash.Proof.both _ _ _ _ _ _ _ q948 (Cash.Proof.both _ _ _ _ _ _ _ q938 q943 q874) q874
                     have q950 := @Cash.Proof.cLeaf ℝ q6 q536 (⟨13157, 0, 122197⟩) (⟨0, 13157, 122197⟩) rfl
                     have q951 := @Cash.Proof.cLeaf ℝ q6 q651 (⟨13157, 0, 244395⟩) (⟨0, 13157, 244395⟩) rfl
                     have q952 := @Cash.Proof.both ℝ _ q555 q693 q760 q794 Cash.Proof.z Cash.Proof.z Cash.Proof.z q950 q951 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q953 := @Cash.Proof.cLeaf ℝ q6 q534 (⟨0, 13157, 122197⟩) (⟨13157, 0, 122197⟩) rfl
                     have q954 := @Cash.Proof.cLeaf ℝ q6 q587 (⟨13157, 0, 122197⟩) (⟨0, 13157, 122197⟩) rfl
                     have q955 := Cash.Proof.both _ _ _ _ _ _ _ q953 q954 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q956 := Cash.Proof.both _ _ _ _ _ _ _ q955 q952 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q957 := @Cash.Proof.cLeaf ℝ q6 q301 (⟨13157, 0, 244395⟩) (⟨0, 13157, 244395⟩) rfl
                     have q958 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 13157, 244395⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                     have q959 := @Cash.Proof.cLeaf ℝ q6 q621 (⟨0, 13157, 244395⟩) (⟨13157, 0, 244395⟩) rfl
                     have q960 := @Cash.Proof.cLeaf ℝ q6 q622 (⟨13157, 0, 244395⟩) (⟨0, 13157, 244395⟩) rfl
                     have q961 := Cash.Proof.both _ _ _ _ _ _ _ q959 q960 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                     have q962 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨0, 13157, 244395⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                     have q963 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q957 q958) q961 q962
                     have q964 := Cash.Proof.both _ _ _ _ _ _ _ q949 (Cash.Proof.both _ _ _ _ _ _ _ q956 q963 q958) q22
                     have q967 := fun (q1 : (¬q2 / q t * (D * ((8 * g) ^ 6 / q2)) ≤ 100000000 * D * g ^ 6 / ℓ / 2 :)) => have q242 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q241 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                       have q249 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 49999999⟩) rfl) q248 (Cash.L.negD _ _ 1 q245 (Cash.L.packD _ _ q242)) :); have q256 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q6
                       (⟨50000000, 0, 0⟩) rfl) q255 (Cash.L.negD _ _ _ q252 q249) :); have q274 := (fun (q173 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q174) 6) => have q266 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6
                       (⟨262144, 0, 0⟩) rfl) q265 q173 :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q257) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q258) q259 q264 _ _ _ 7 q266 q210 q256
                       (Cash.L.negD _ _ _ q269 (@Cash.L.topD ℝ q6 q272)) (@Eq.refl Bool true) :) :); have q276 := (fun (q150 : Cash.L.D q151 6) => Cash.L.Product.conflict _ _ _ q154 _ _ _ q150 (Cash.L.refute _ _ q172)
                       (Cash.L.refute _ _ q274) rfl :); have q278 := (fun (q128 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q122) 6) => Cash.L.Product.conflict _ _ _ q212 _ _ _ q128 (Cash.L.refute _ _ q149) (Cash.L.refute _ _ q276)
                       (@Eq.refl Bool true) :); have q280 := (fun (q121 : q2 ≤ 0) => have q127 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q126 q121 :); have q279 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q127)
                       (Cash.L.negD _ _ _ q123 (Cash.L.refute _ _ q278)) :); (Cash.L.botD _ q279 :) :); have q281 := (fun (q112 : Cash.L.D q113 6) => have q120 := (fun (q115 : 0 < q42) =>
                       have q118 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q117 q115 :); have q119 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q118) q112 :); (Cash.L.botD _ q119 :) :); (Or.elim (And.left q114) q120 q280 :) :);
                       have q283 := (fun (q77 : Cash.L.D q78 6) => Cash.L.Product.conflict _ _ _ q80 _ _ _ (Cash.L.refute _ _ q111) (Cash.L.refute _ _ q281) q77 rfl :); have q285 := (fun (q61 : Cash.L.D q62 6) =>
                       Cash.L.Product.conflict _ _ _ q63 _ _ _ (Cash.L.refute _ _ q76) (Cash.L.refute _ _ q283) q61 rfl :); have q286 := (@Cash.L.weaken ℝ _ q62 1 3 rfl (Cash.L.refute _ _ q285) :); have q287 := (Cash.L.posScaleD _ _ _ _
                       (@Cash.Proof.hpos ℝ q6 (⟨262144, 0, 0⟩) rfl) q60 q286 :); have q288 := (fun (q41 : Cash.L.D q56 3) => Cash.L.orClash _ _ _ _ q59 q287 q41 :); have q289 := (@Cash.L.unpackD ℝ q6 q56 Cash.Proof.Kind.eq
                       (Cash.L.refute _ _ q288) :); have q297 := (Cash.Proof.heqMul _ _ _ q289 (Cash.Proof.mulL _ _ _ _ _ _ q295 q290 q296) :); have q313 := (@Cash.L.weaken ℝ _ q78 1 3 rfl (Cash.L.refute _ _ q283) :);
                       have q314 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨262144, 0, 0⟩) rfl) q312 q313 :); have q321 := (fun (q298 : Cash.L.D q303 3) => Cash.L.orClash _ _ _ _ q311 q314 (Cash.L.negD _ _ _ q319 q298) :);
                       have q322 := (@Cash.L.unpackD ℝ q6 q303 Cash.Proof.Kind.eq (Cash.L.refute _ _ q321) :); have q331 := (Cash.Proof.heqMul _ _ _ q322 (Cash.Proof.mulL _ _ _ _ _ _ q323 q328 q330) :);
                       have q332 := (Cash.Proof.hadd _ _ _ _ _ q297 q331 (@Cash.Proof.both ℝ _ _ _ q329 _ _ q327 _ (@Cash.Proof.left0 ℝ _ q293 q294 q329 _ _ (@Cash.Proof.aj ℝ _ q293 q329) (@Cash.Proof.aj ℝ _ _ q294))
                       (@Cash.Proof.right0 ℝ _ q326 q327 _ _ q327 (@Cash.Proof.cLeaf ℝ _ q54 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q327)) (@Cash.Proof.aj ℝ _ _ q327)) :);
                       have q371 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q332 q363 q370 :); have q423 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q371 (Cash.Proof.heqMul _ _ _ q399 q410)
                       (Cash.Proof.both _ _ _ _ _ _ _ q417 q420 q422) :); have q431 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ (Cash.Proof.hmul _ _ _ _ _ q36 q37 q40) q423 (Cash.Proof.right0 _ _ _ _ _ q429 q430) :);
                       have q633 := (@Cash.L.weaken ℝ _ q151 1 3 rfl (Cash.L.refute _ _ q276) :); have q640 := (fun (q618 : Cash.L.D q624 3) => Cash.L.orClash _ _ _ _ q632 q633 (Cash.L.negD _ _ _ q638 q618) :);
                       have q641 := (@Cash.L.unpackD ℝ q6 q624 Cash.Proof.Kind.eq (Cash.L.refute _ _ q640) :); have q678 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q641 q648) q677
                       (@Cash.Proof.both ℝ _ q646 q647 _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q646 _) (@Cash.Proof.ajs ℝ _ q647 _) (@Cash.Proof.aj ℝ _ _ _)) :); have q679 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q617 q678
                       (@Cash.Proof.both ℝ _ _ q615 _ _ _ _ _ (@Cash.Proof.both ℝ _ q612 q613 _ q646 _ _ _ (@Cash.Proof.aj ℝ _ q612 _) (@Cash.Proof.aj ℝ _ q613 q646) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.right0 ℝ _ _ q647 q615 _ _
                       (@Cash.Proof.aj ℝ _ q615 _) (@Cash.Proof.aj ℝ _ _ q647)) (@Cash.Proof.aj ℝ _ _ _)) :); have q701 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q584 q679 q700 :);
                       have q722 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q431 q701 q721 :); have q805 := (fun (q803 : Cash.L.D q272 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                       (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q257) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q258) q259 q264 _ _ _ 6 (@Cash.L.posScaleD ℝ _ _ q257 _ 7 (@Cash.Proof.hpos ℝ q6 (⟨262144, 0, 0⟩) rfl) q265
                       (@Cash.L.topD ℝ _ _)) q210 q256 (@Cash.L.negD ℝ _ q272 _ 5 q269 q803) rfl :); have q806 := (@Cash.L.unpackD ℝ q6 (Cash.Proof.node q485 q263) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q269 (Cash.L.refute _ _ q805)) :);
                       have q810 := (Cash.Proof.hmul _ _ _ _ _ q806 (@Cash.Proof.hpos ℝ q6 (⟨13157, 0, 244395⟩) rfl) q809 :); have q811 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q799 q802) q810
                       (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                       have q824 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q796 q811 q823 :); have q836 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q752 q824
                       (Cash.Proof.both _ _ _ _ _ _ _ q831 q834 q835) :); have q848 := (fun (q837 : Cash.L.D q838 3) => Cash.L.orClash _ _ _ _ q842 (@Cash.L.posScaleD ℝ _ _ q257 _ 3 (@Cash.Proof.hpos ℝ q6 (⟨262144, 0, 0⟩) rfl) q265
                       (@Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true) (Cash.L.refute _ _ q274))) (Cash.L.negD _ _ _ q846 q837) :); have q849 := (@Cash.L.unpackD ℝ q6 q838 Cash.Proof.Kind.eq (Cash.L.refute _ _ q848) :);
                       have q858 := (Cash.Proof.heqMul _ _ _ q849 (Cash.Proof.mulL _ _ _ _ _ _ q850 q853 q857) :); have q888 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q858 q887 (@Cash.Proof.both ℝ _ q854 _ _ _ _ _ _
                       (@Cash.Proof.right0 ℝ _ _ _ q854 _ _ (@Cash.Proof.ajs ℝ _ q854 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.left0 ℝ _ q855 q856 _ _ _ (@Cash.Proof.aj ℝ _ q855 _) (@Cash.Proof.aj ℝ _ _ q856)) (@Cash.Proof.aj ℝ _ _ _)) :);
                       have q913 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q888 (Cash.Proof.heqMul _ _ _ q895 q898) (Cash.Proof.both _ _ _ _ _ _ _ q906 q911 q912) :);
                       have q931 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q836 q913 q930 :); have q965 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q722 q931 q964 :);
                       have q966 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q27 q965 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q29 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :);
                       (Cash.Proof.hfalse q966 :)
                     exact Classical.byContradiction q967)
    have n : 13*g ≤ paint D * g^6 / ℓ / 2 := by unfold paint; (set_option backward.isDefEq.respectTransparency false in
                                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 11)
                                                               have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99999998)
                                                               have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                               let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                               let q6 := Cash.Proof.pre (log ℓ) 1 Cash.Proof.eps
                                                               have q7 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                                               have q10 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 ℓ) (@Cash.Proof.normAtom ℝ q5 (log ℓ))
                                                               have q11 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               let q12 := Cash.Proof.pre ℓ 1 Cash.Proof.eps
                                                               have q13 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)
                                                               have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q15 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)
                                                               have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 ℓ) q14 q15
                                                               have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 l
                                                               have q18 := @Cash.L.topD ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                               have q19 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q20 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q21 := Cash.Proof.both _ _ _ _ _ _ _ q19 q20 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q22 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 ℓ) q22
                                                               have q24 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
                                                               have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q23 q24
                                                               have q26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 r
                                                               have q28 := fun (q8 : Cash.L.D q9 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q10 (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q11 q13)
                                                                 (@Cash.Proof.azr ℝ q5 q9) 1 _ 6 _ (Cash.L.packD _ _ q17) q18 (Cash.L.negD _ _ 5 q21 (Cash.L.packD _ _ q26)) q8 rfl
                                                               have q29 := @Cash.L.unpackD ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q7 (Cash.L.refute _ _ q28))
                                                               have q30 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                                                               have q31 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                               have q32 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q33 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                               have q34 := Cash.L.log2Upper _ _ q31 (Cash.Proof.left1 _ _ _ _ _ q32 q33)
                                                               have q35 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                               have q36 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                               have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q36 rfl
                                                               have q38 := Cash.Proof.mulL _ _ _ _ _ _ q35 q37 (@Cash.Proof.aj ℝ _ _ _)
                                                               have q39 := Cash.L.posScaleD _ _ _ 1 q30 q38 (Cash.L.packD _ _ q34)
                                                               have q40 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q39
                                                               have q41 := @Cash.Proof.hpos ℝ q5 (⟨21605987752059686333486667, 0, 20557812499999999⟩) rfl
                                                               have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨21605987752059686333486667, 0, 20557812499999999⟩) (⟨21605987752059686333486667, 0, 20557812499999999⟩)
                                                                 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                               have q43 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨21605987752059686333486667, 0, 20557812499999999⟩) (⟨0, 311708509588846293, 205578124⟩) q36 rfl
                                                               have q44 := Cash.Proof.mulL _ _ _ _ _ _ q42 q43 (@Cash.Proof.aj ℝ _ _ _)
                                                               let q46 := Cash.Proof.pre D 1 (Cash.Proof.pre g 6 Cash.Proof.eps)
                                                               let q47 := Cash.Proof.leaf ⟨100000000, 0, 0⟩ q46
                                                               let q48 := Cash.Proof.pre (Cash.L.Lg q47) 1 Cash.Proof.eps
                                                               let q49 := Cash.Proof.leaf ⟨1, 0, 0⟩ q48
                                                               let q50 := Cash.Proof.pre ℓ⁻¹ 1 Cash.Proof.eps
                                                               let q51 := Cash.Proof.pre D 1 (Cash.Proof.pre g 6 q50)
                                                               let q52 := Cash.Proof.leaf ⟨100000000, 0, 0⟩ q51
                                                               let q53 := Cash.Proof.pre (Cash.L.Lg q52) 1 Cash.Proof.eps
                                                               let q54 := Cash.Proof.leaf ⟨0, 1, 0⟩ q53
                                                               let q55 := Cash.Proof.pre (log ℓ⁻¹) 1 Cash.Proof.eps
                                                               let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
                                                               let q57 := Cash.Proof.node q49 (Cash.Proof.node q54 q56)
                                                               have q58 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q5 ℓ) (@Cash.Proof.normAtom ℝ q5 ℓ) (@Cash.Proof.normAtom ℝ q5 (ℓ⁻¹))
                                                               have q59 := Cash.L.linkGiven _ _ _ q58 (@Cash.Proof.normAtom ℝ q5 (log ℓ⁻¹))
                                                               have q60 := Cash.Proof.preL g _ _ _ 6 (@Cash.Proof.epsL ℝ q5 q50)
                                                               have q61 := Cash.Proof.mLeaf _ _ _ (⟨100000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) (Cash.Proof.preL D _ _ _ 1 q60) rfl
                                                               have q62 := @Cash.Proof.cLeaf ℝ q5 q48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q63 := @Cash.Proof.cLeaf ℝ q5 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q53
                                                               have q65 := Cash.Proof.left1 _ _ _ _ _ q63 (@Cash.Proof.azr ℝ q5 q64)
                                                               have q66 := Cash.Proof.both _ _ _ _ _ _ _ q62 q65 (@Cash.Proof.azl ℝ q5 q64)
                                                               have q67 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q47) q59 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q52) q61
                                                                 (@Cash.Proof.aj ℝ q5 q49 q56) q66
                                                               have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q51) rfl
                                                               let q70 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
                                                               have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL D _ _ _ 1 q60) rfl
                                                               have q73 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre g 6 Cash.Proof.eps)
                                                               have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL D _ _ _ 1 q73) rfl
                                                               let q76 := Cash.Proof.pre D 1 Cash.Proof.eps
                                                               let q77 := Cash.Proof.leaf ⟨1, 0, 0⟩ q76
                                                               have q78 := Cash.Proof.left0 _ _ _ _ _ q11 (@Cash.Proof.azl ℝ q5 q77)
                                                               have q79 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
                                                               have q80 := @Cash.Proof.cLeaf ℝ q5 q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q81 := Cash.Proof.both _ _ _ _ _ _ _ q19 q80 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q82 := @Cash.Proof.cLeaf ℝ q5 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q83 := Cash.Proof.both _ _ _ _ _ _ _ q11 q82 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q84 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ D _ q77 _ _ (@Cash.Proof.normAtom ℝ _ D) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                 (@Cash.Proof.normOne ℝ q5) q19) (@Cash.Proof.ajs ℝ _ q77 _)) d
                                                               have q85 := Cash.L.negD _ _ 6 q81 (Cash.L.negD _ _ 5 q83 (Cash.L.packD _ _ q84))
                                                               have q87 := fun (q75 : Cash.L.D q77 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q77) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q78
                                                                 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q75 q79 q85 (@Cash.L.topD ℝ _ _) rfl
                                                               let q89 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 6 Cash.Proof.eps)
                                                               have q90 := Cash.Proof.preB g _ _ _ 3 3 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                               have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q90 rfl
                                                               let q93 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 3 Cash.Proof.eps)
                                                               have q94 := Cash.Proof.preB g _ _ _ 2 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                               have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 rfl
                                                               let q97 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 2 Cash.Proof.eps)
                                                               have q98 := Cash.Proof.preB g _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                               have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q98 rfl
                                                               let q101 := Cash.Proof.pre g 1 Cash.Proof.eps
                                                               let q102 := Cash.Proof.leaf ⟨1, 0, 0⟩ q101
                                                               have q103 := Cash.Proof.left0 _ _ _ _ _ q11 (@Cash.Proof.azl ℝ q5 q102)
                                                               have q104 := @Cash.Proof.cLeaf ℝ q5 q101 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q105 := Cash.Proof.both _ _ _ _ _ _ _ q19 q104 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q106 := @Cash.Proof.cLeaf ℝ q5 q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q107 := Cash.Proof.both _ _ _ _ _ _ _ q11 q106 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q108 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ g _ q102 _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                 (@Cash.Proof.normOne ℝ q5) q19) (@Cash.Proof.ajs ℝ _ q102 _)) h
                                                               have q109 := Cash.L.negD _ _ 6 q105 (Cash.L.negD _ _ 5 q107 (Cash.L.packD _ _ q108))
                                                               have q111 := fun (q100 : Cash.L.D q102 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q102)
                                                                 (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q103 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q100 q79 q109 (@Cash.L.topD ℝ _ _) rfl
                                                               have q113 := fun (q96 : Cash.L.D q97 6) => Cash.L.Product.conflict _ _ _ q99 _ _ _ (Cash.L.refute _ _ q111) (Cash.L.refute _ _ q111) q96 rfl
                                                               have q115 := fun (q92 : Cash.L.D q93 6) => Cash.L.Product.conflict _ _ _ q95 _ _ _ (Cash.L.refute _ _ q113) (Cash.L.refute _ _ q111) q92 rfl
                                                               have q117 := fun (q88 : Cash.L.D q89 6) => Cash.L.Product.conflict _ _ _ q91 _ _ _ (Cash.L.refute _ _ q115) (Cash.L.refute _ _ q115) q88 rfl
                                                               have q119 := fun (q72 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q46) 6) => Cash.L.Product.conflict _ _ _ q74 _ _ _ (Cash.L.refute _ _ q87) (Cash.L.refute _ _ q117) q72 rfl
                                                               have q121 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 ℓ))
                                                               have q123 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q124 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q50)
                                                               have q125 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (ℓ⁻¹)) q123 q124
                                                               have q130 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
                                                               have q131 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q23 q130
                                                               have q134 := fun (q129 : ℓ ≤ 0) => have q132 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q131 q129 :); have q133 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q132)
                                                                 (Cash.L.negD _ _ 1 q22 (Cash.L.packD _ _ q17)) :); (Cash.L.botD _ q133 :)
                                                               have q135 := fun (q120 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q50) 6) => have q128 := (fun (q122 : 0 < ℓ⁻¹) =>
                                                                 have q126 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q125 q122 :); have q127 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q126) q120 :); (Cash.L.botD _ q127 :) :);
                                                                 (Or.elim (And.left q121) q128 q134 :)
                                                               have q137 := fun (q69 : Cash.L.D q70 6) => Cash.L.Product.conflict _ _ _ q71 _ _ _ (Cash.L.refute _ _ q119) (Cash.L.refute _ _ q135) q69 rfl
                                                               have q138 := @Cash.L.weaken ℝ _ q70 1 3 rfl (Cash.L.refute _ _ q137)
                                                               have q139 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 0⟩) rfl) q68 q138
                                                               have q140 := @Cash.Proof.cLeaf ℝ q5 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q141 := @Cash.Proof.cLeaf ℝ q5 q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q142 := @Cash.Proof.cLeaf ℝ q5 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q143 := @Cash.Proof.both ℝ _ q54 q56 q64 (Cash.Proof.leaf ⟨0, 1, 0⟩ q55) Cash.Proof.z Cash.Proof.z Cash.Proof.z q141 q142 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q144 := Cash.Proof.both _ _ _ _ _ _ _ q140 q143 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q146 := fun (q45 : Cash.L.D q57 3) => Cash.L.orClash _ _ _ _ q67 q139 (Cash.L.negD _ _ _ q144 q45)
                                                               have q147 := @Cash.L.unpackD ℝ q5 q57 Cash.Proof.Kind.eq (Cash.L.refute _ _ q146)
                                                               have q148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q48) rfl
                                                               have q149 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q53) (@Eq.refl Bool true)
                                                               have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q55) rfl
                                                               have q151 := @Cash.Proof.aj ℝ q5 q64 (Cash.Proof.leaf ⟨0, 1, 0⟩ q55)
                                                               let q152 := Cash.Proof.leaf ⟨0, 1, 0⟩ q48
                                                               have q153 := @Cash.Proof.aj ℝ q5 q152 (Cash.Proof.node q64 (Cash.Proof.leaf ⟨0, 1, 0⟩ q55))
                                                               have q154 := Cash.Proof.mulL _ _ _ _ _ _ q148 (Cash.Proof.mulL _ _ _ _ _ _ q149 q150 q151) q153
                                                               have q155 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q40 q41 q44) (Cash.Proof.heqMul _ _ _ q147 q154) (@Cash.Proof.both ℝ _ _ _ q152 _ _ _ _
                                                                 (@Cash.Proof.aj ℝ _ _ q152) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                               let q157 := Cash.Proof.pre (Cash.L.Lg q77) 1 Cash.Proof.eps
                                                               let q158 := Cash.Proof.leaf ⟨1, 0, 0⟩ q157
                                                               let q159 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨100000000, 0, 0⟩ q76)) 1 Cash.Proof.eps
                                                               let q160 := Cash.Proof.leaf ⟨0, 1, 0⟩ q159
                                                               let q161 := Cash.Proof.node q158 (Cash.Proof.node q160 (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
                                                               have q162 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                               have q163 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨8, 0, 0⟩) rfl
                                                               have q164 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                               have q165 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                                               have q166 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                               have q167 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                               have q168 := Cash.L.assemble _ _ _ _ _ _ q31 q31 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q166 q167
                                                               have q169 := Cash.L.assemble _ _ _ _ _ _ q168 q168 (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q164 q165
                                                               have q170 := Cash.L.assemble _ _ _ _ _ _ q169 q169 (@Cash.Proof.hpos ℝ q5 (⟨16, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨16, 0, 0⟩) rfl) q162 q163
                                                               have q171 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)
                                                               have q172 := Cash.Proof.mLeaf _ _ _ (⟨256, 0, 0⟩) (⟨390625, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                               have q173 := Cash.L.assemble _ _ _ _ _ _ q170 q171 (@Cash.Proof.hpos ℝ q5 (⟨256, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨390625, 0, 0⟩) rfl) q172 (@Cash.Proof.aj ℝ _ _ _)
                                                               have q174 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨100000000, 0, 0⟩ q76)
                                                               have q175 := Cash.Proof.mLeaf _ _ _ (⟨100000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q76) rfl
                                                               have q176 := @Cash.Proof.cLeaf ℝ q5 q157 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q177 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                                               have q178 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q179 := Cash.Proof.both _ _ _ _ _ _ _ q177 q178 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               let q180 := Cash.Proof.leaf ⟨1, 0, 0⟩ q159
                                                               have q181 := Cash.Proof.left1 _ _ _ _ _ q179 (@Cash.Proof.azr ℝ q5 q180)
                                                               have q182 := Cash.Proof.both _ _ _ _ _ _ _ q176 q181 (@Cash.Proof.azl ℝ q5 q180)
                                                               have q183 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q173 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q77) q174 q175 (@Cash.Proof.ajs ℝ _ _ q158) q182
                                                               have q184 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q76) rfl
                                                               have q185 := @Cash.L.weaken ℝ _ q77 1 3 rfl (Cash.L.refute _ _ q87)
                                                               have q186 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 0⟩) rfl) q184 q185
                                                               have q187 := @Cash.Proof.cLeaf ℝ q5 q157 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q188 := @Cash.Proof.cLeaf ℝ q5 q159 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q189 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                                               have q190 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q191 := Cash.Proof.both _ _ _ _ _ _ _ q189 q190 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q192 := Cash.Proof.both _ _ _ _ _ _ _ q188 q191 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q193 := Cash.Proof.both _ _ _ _ _ _ _ q187 q192 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q195 := fun (q156 : Cash.L.D q161 3) => Cash.L.orClash _ _ _ _ q183 q186 (Cash.L.negD _ _ _ q193 q156)
                                                               have q196 := @Cash.L.unpackD ℝ q5 q161 Cash.Proof.Kind.eq (Cash.L.refute _ _ q195)
                                                               have q197 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q157) (@Eq.refl Bool true)
                                                               have q198 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q159) rfl
                                                               have q199 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 8, 0⟩) q36 rfl
                                                               have q200 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                               have q201 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q200 (@Eq.refl Bool true)
                                                               have q202 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               have q203 := @Cash.Proof.aj ℝ q5 q180 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                               have q204 := Cash.Proof.mulL _ _ _ _ _ _ q198 (Cash.Proof.mulL _ _ _ _ _ _ q199 q201 q202) q203
                                                               let q205 := Cash.Proof.leaf ⟨0, 1, 0⟩ q157
                                                               have q206 := @Cash.Proof.aj ℝ q5 q205 (Cash.Proof.node q180 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
                                                               have q207 := Cash.Proof.heqMul _ _ _ q196 (Cash.Proof.mulL _ _ _ _ _ _ q197 q204 q206)
                                                               have q208 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ _ q9 _ (@Cash.Proof.normAtom ℝ q5 (log ℓ)) q7)
                                                                 (@Cash.Proof.normNeg ℝ _ _ q56 _ (@Cash.Proof.normAtom ℝ q5 (log ℓ⁻¹)) q142) (@Cash.Proof.aj ℝ _ _ _)) (And.right (And.right (Cash.L.Rules.inv ℓ)))
                                                               have q209 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q210 := Cash.Proof.both _ _ _ _ _ _ _ q209 q63 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q211 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q9 q56) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q210 (Cash.L.packD _ _ q208))
                                                               have q212 := Cash.Proof.hadd _ _ _ _ _ q207 q211 (@Cash.Proof.both ℝ _ q205 _ q9 q56 _ _ _ (@Cash.Proof.aj ℝ _ q205 q9) (@Cash.Proof.aj ℝ _ _ q56) (@Cash.Proof.aj ℝ _ _ _))
                                                               let q214 := Cash.Proof.pre (Cash.L.Lg q89) 1 Cash.Proof.eps
                                                               let q215 := Cash.Proof.leaf ⟨1, 0, 0⟩ q214
                                                               let q216 := Cash.Proof.node (Cash.Proof.node q215 q152) q180
                                                               have q217 := Cash.Proof.mLeaf _ _ _ (⟨100000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) (Cash.Proof.preL D _ _ _ 1 q73) rfl
                                                               have q218 := @Cash.Proof.cLeaf ℝ q5 q214 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               let q219 := Cash.Proof.leaf ⟨0, 1, 0⟩ q214
                                                               have q220 := @Cash.Proof.left0 ℝ _ q219 q49 q215 Cash.Proof.z q49 q218 (@Cash.Proof.azl ℝ q5 q49)
                                                               have q221 := Cash.Proof.both _ _ _ _ _ _ _ q220 q188 (@Cash.Proof.azr ℝ q5 q49)
                                                               have q222 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q174 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q89) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q47) q217
                                                                 (@Cash.Proof.ajs ℝ q5 q180 q215) q221
                                                               have q223 := @Cash.Proof.cLeaf ℝ q5 q214 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q224 := @Cash.Proof.both ℝ _ q215 q152 q219 q49 Cash.Proof.z Cash.Proof.z Cash.Proof.z q223 q62 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q225 := @Cash.Proof.cLeaf ℝ q5 q159 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q226 := @Cash.Proof.both ℝ _ (Cash.Proof.node q215 q152) q180 (Cash.Proof.node q219 q49) q160 Cash.Proof.z Cash.Proof.z Cash.Proof.z q224 q225
                                                                 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q227 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q46) rfl
                                                               have q228 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 0⟩) rfl) q227 (@Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true) (Cash.L.refute _ _ q119))
                                                               have q230 := fun (q213 : Cash.L.D q216 3) => Cash.L.orClash _ _ _ _ q222 q228 (Cash.L.negD _ _ _ q226 q213)
                                                               have q231 := @Cash.L.unpackD ℝ q5 q216 Cash.Proof.Kind.eq (Cash.L.refute _ _ q230)
                                                               have q232 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q159) rfl
                                                               have q233 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q214) (@Eq.refl Bool true)
                                                               have q234 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q48) rfl
                                                               have q235 := @Cash.Proof.mulL ℝ _ q215 q152 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q219 q49 (Cash.Proof.node q219 q49) q233 q234 (@Cash.Proof.aj ℝ q5 q219 q49)
                                                               have q236 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q219 q49) q160
                                                               have q237 := Cash.Proof.heqMul _ _ _ q231 (Cash.Proof.mulL _ _ _ _ _ _ q235 q232 q236)
                                                               let q239 := Cash.Proof.leaf ⟨13, 0, 0⟩ q101
                                                               let q240 := Cash.Proof.pre (Cash.L.Lg q239) 1 Cash.Proof.eps
                                                               let q241 := Cash.Proof.leaf ⟨1, 0, 0⟩ q240
                                                               let q242 := Cash.Proof.pre (Cash.L.Lg q102) 1 Cash.Proof.eps
                                                               let q243 := Cash.Proof.leaf ⟨0, 1, 0⟩ q242
                                                               let q244 := Cash.Proof.node (Cash.Proof.node q241 q243) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨13, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               have q245 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨13, 0, 0⟩ Cash.Proof.eps)
                                                               have q246 := Cash.Proof.mLeaf _ _ _ (⟨13, 0, 0⟩) (⟨1, 0, 0⟩) (⟨13, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q101) rfl
                                                               let q247 := Cash.Proof.leaf ⟨1, 0, 0⟩ q242
                                                               have q248 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨13, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q247
                                                               have q249 := @Cash.Proof.cLeaf ℝ q5 q242 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q250 := Cash.Proof.left1 _ _ _ _ _ q249 (@Cash.Proof.azr ℝ q5 q241)
                                                               have q251 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨13, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q252 := Cash.Proof.both _ _ _ _ _ _ _ q250 q251 (@Cash.Proof.azr ℝ q5 q241)
                                                               have q253 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q245 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q102) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q239) q246 q248 q252
                                                               have q254 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13, 0, 0⟩) (⟨13, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q101) rfl
                                                               have q255 := @Cash.L.weaken ℝ _ q102 1 3 rfl (Cash.L.refute _ _ q111)
                                                               have q256 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨13, 0, 0⟩) rfl) q254 q255
                                                               have q257 := fun (q238 : Cash.L.D q244 3) => Cash.L.orClash _ _ _ _ q253 q256 q238
                                                               have q258 := @Cash.L.unpackD ℝ q5 q244 Cash.Proof.Kind.eq (Cash.L.refute _ _ q257)
                                                               have q259 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨13, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                               have q260 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q259 rfl
                                                               have q261 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q240) (@Eq.refl Bool true)
                                                               have q262 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q242) rfl
                                                               let q263 := Cash.Proof.leaf ⟨0, 1, 0⟩ q240
                                                               have q264 := Cash.Proof.mulL _ _ _ _ _ _ q261 q262 (@Cash.Proof.aj ℝ q5 q263 q247)
                                                               have q265 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q263 q247) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                 ⟨13, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               have q266 := Cash.Proof.heqMul _ _ _ q258 (Cash.Proof.mulL _ _ _ _ _ _ q264 q260 q265)
                                                               let q267 := Cash.Proof.pre (Cash.L.Lg q93) 1 Cash.Proof.eps
                                                               have q268 := @Cash.Proof.aLeaf ℝ q5 q267 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                               have q269 := @Cash.Proof.cLeaf ℝ q5 q267 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                               let q270 := Cash.Proof.leaf ⟨0, 2, 0⟩ q267
                                                               let q271 := Cash.Proof.leaf ⟨2, 0, 0⟩ q267
                                                               have q272 := @Cash.Proof.left1 ℝ _ q215 q270 q271 Cash.Proof.z q215 q269 (@Cash.Proof.azr ℝ q5 q215)
                                                               have q273 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q93) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q89) q91 q268 q272
                                                               let q274 := Cash.Proof.node q263 q270
                                                               have q275 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q263 q270) (@Cash.Proof.aj ℝ q5 q274 q247)
                                                               let q276 := Cash.Proof.node q274 q247
                                                               have q277 := Cash.Proof.right1 _ _ _ _ _ q275 (@Cash.Proof.aj ℝ q5 q215 q276)
                                                               have q278 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q215 q276) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                 ⟨13, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               have q279 := Cash.Proof.hadd _ _ _ _ _ q266 (Cash.L.unpackD _ _ (Cash.L.packD _ _ q273)) (Cash.Proof.left0 _ _ _ _ _ q277 q278)
                                                               have q280 := @Cash.Proof.aLeaf ℝ q5 q242 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                               have q281 := @Cash.Proof.cLeaf ℝ q5 q242 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                               let q282 := Cash.Proof.pre (Cash.L.Lg q97) 1 Cash.Proof.eps
                                                               let q283 := Cash.Proof.leaf ⟨1, 0, 0⟩ q282
                                                               have q284 := Cash.Proof.left0 _ _ _ _ _ q281 (@Cash.Proof.azl ℝ q5 q283)
                                                               have q285 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q102) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q97) q99 q280 q284
                                                               have q286 := @Cash.Proof.cLeaf ℝ q5 q282 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q287 := Cash.Proof.both _ _ _ _ _ _ _ q281 q286 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q288 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q242) rfl
                                                               have q289 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q282) rfl
                                                               have q290 := Cash.Proof.mulL _ _ _ _ _ _ q288 q289 (@Cash.Proof.aj ℝ _ q247 _)
                                                               have q291 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q290 (Cash.L.negD _ _ 4 q287 (Cash.L.packD _ _ q285))
                                                               have q292 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q247 (Cash.Proof.leaf ⟨0, 1, 1⟩ q282)) Cash.Proof.Kind.eq q291
                                                               have q293 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q5 q242) rfl
                                                               have q294 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q282) rfl
                                                               have q295 := Cash.Proof.mulL _ _ _ _ _ _ q293 q294 (@Cash.Proof.aj ℝ _ _ _)
                                                               have q296 := @Cash.Proof.aLeaf ℝ q5 q242 (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 3, 0⟩) rfl
                                                               let q297 := Cash.Proof.leaf ⟨0, 3, 0⟩ q242
                                                               have q298 := Cash.Proof.left1 _ _ _ _ _ q296 (@Cash.Proof.aj ℝ q5 q274 q297)
                                                               let q299 := Cash.Proof.node q274 q297
                                                               have q300 := Cash.Proof.left1 _ _ _ _ _ q298 (@Cash.Proof.aj ℝ q5 q215 q299)
                                                               let q301 := Cash.Proof.leaf ⟨2, 0, 0⟩ q282
                                                               have q302 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨13, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q301
                                                               have q303 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q215 q299) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                 ⟨13, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q301)
                                                               have q304 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q279 (Cash.Proof.heqMul _ _ _ q292 q295) (Cash.Proof.both _ _ _ _ _ _ _ q300 q302 q303)
                                                               have q305 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q237 q304 (@Cash.Proof.both ℝ _ _ q160 _ _ _ _ _ (@Cash.Proof.both ℝ _ q219 q49 q215 q299 _ _ _ q218
                                                                 (@Cash.Proof.aj ℝ _ q49 q299) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ q160 _) (@Cash.Proof.aj ℝ _ _ _))
                                                               let q306 := Cash.Proof.node q205 q9
                                                               let q307 := Cash.Proof.node q49 q299
                                                               have q308 := @Cash.Proof.azl ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                               let q309 := Cash.Proof.node q56 q301
                                                               have q310 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨13, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q309
                                                               have q311 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q56 q301) q310
                                                               let q312 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨13, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q309
                                                               have q313 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q312
                                                               have q314 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q225 q308) q311 q313
                                                               have q315 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q306 q307) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q312)
                                                               have q316 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q306 q307) q314 q315
                                                               have q317 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q212 q305 q316
                                                               have q318 := @Cash.Proof.right0 ℝ _ q49 q299 q152 Cash.Proof.z q299 q62 (@Cash.Proof.azl ℝ q5 q299)
                                                               have q319 := @Cash.Proof.right1 ℝ _ q306 q307 q152 q299 (Cash.Proof.node q306 q299) q318 (@Cash.Proof.aj ℝ q5 q306 q299)
                                                               have q320 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨21605987752059686333486667, 0, 20557812499999999⟩ Cash.Proof.eps) (Cash.Proof.node q306 q299)
                                                               have q321 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 311708509588846293, 205578124⟩) (⟨0, 8, 0⟩)
                                                                 (⟨0, 311708511233471293, 205578124⟩) rfl
                                                               have q322 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 311708511233471293, 205578124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               have q323 := @Cash.Proof.aj ℝ q5 q64 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨13, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               have q324 := @Cash.Proof.right0 ℝ _ q56 q301 (Cash.Proof.leaf ⟨0, 1, 0⟩ q55) Cash.Proof.z q301 q63 (@Cash.Proof.azl ℝ q5 q301)
                                                               let q325 := Cash.Proof.node q64 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨13, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               have q326 := Cash.Proof.both _ _ _ _ _ _ _ q323 q324 (@Cash.Proof.aj ℝ q5 q325 q301)
                                                               have q327 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 311708511233471293, 205578124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                                 (Cash.Proof.node q325 q301)
                                                               have q328 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q321 q322) q326 q327
                                                               have q329 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q319 q320) q328 (@Cash.Proof.aj ℝ _ _ _)
                                                               have q330 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q155 q317 q329
                                                               have q333 := fun (q331 : Cash.L.D q158 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q77)
                                                                 (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q78 (@Cash.Proof.azr ℝ q5 q158) _ 1 5 _ (@Cash.L.topD ℝ q5 q77) q79 q85 q331 rfl
                                                               have q334 := @Cash.L.unpackD ℝ q5 q158 Cash.Proof.Kind.ge (Cash.L.refute _ _ q333)
                                                               have q335 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨13, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                               have q336 := Cash.Proof.mLeaf _ _ _ (⟨62500, 0, 0⟩) (⟨1, 0, 0⟩) (⟨62500, 0, 0⟩) q335 rfl
                                                               have q337 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                               have q338 := Cash.Proof.mLeaf _ _ _ (⟨231278, 0, 0⟩) (⟨1, 0, 0⟩) (⟨231278, 0, 0⟩) q337 rfl
                                                               have q339 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨13, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 62500, 0⟩) (⟨62500, 0, 0⟩) rfl
                                                               have q340 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨231278, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               have q341 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q245 q31 (@Cash.Proof.hpos ℝ q5 (⟨13, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q336 q338
                                                                 (Cash.Proof.left1 _ _ _ _ _ q339 q340) (@Eq.refl Bool true)
                                                               have q342 := Cash.Proof.mLeaf _ _ _ (⟨231278, 0, 0⟩) (⟨1, 0, 231277⟩) (⟨1, 0, 0⟩) q36 rfl
                                                               have q343 := Cash.Proof.mLeaf _ _ _ (⟨0, 62500, 0⟩) (⟨1, 0, 231277⟩) (⟨0, 31250, 115638⟩) q259 rfl
                                                               have q344 := Cash.Proof.mulL _ _ _ _ _ _ q342 q343 (@Cash.Proof.aj ℝ _ _ _)
                                                               have q345 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 231277⟩) rfl) q344 (Cash.L.packD _ _ q341)
                                                               have q346 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                 (Cash.Proof.leaf ⟨0, 31250, 115638⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨13, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q345
                                                               have q347 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨115639, 0, 31249⟩) (⟨115639, 0, 31249⟩) q36 rfl
                                                               have q348 := Cash.Proof.mLeaf _ _ _ (⟨0, 31250, 115638⟩) (⟨115639, 0, 31249⟩) (⟨0, 1, 0⟩) q259 rfl
                                                               have q349 := Cash.Proof.mulL _ _ _ _ _ _ q347 q348 (@Cash.Proof.aj ℝ _ _ _)
                                                               have q350 := Cash.Proof.hmul _ _ _ _ _ q346 (@Cash.Proof.hpos ℝ q5 (⟨115639, 0, 31249⟩) rfl) q349
                                                               have q351 := Cash.Proof.mLeaf _ _ _ (⟨244396, 0, 0⟩) (⟨1, 0, 0⟩) (⟨244396, 0, 0⟩) q337 rfl
                                                               have q352 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                               have q353 := Cash.Proof.mLeaf _ _ _ (⟨13157, 0, 0⟩) (⟨1, 0, 0⟩) (⟨13157, 0, 0⟩) q352 (@Eq.refl Bool true)
                                                               have q354 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 244396, 0⟩) (⟨244396, 0, 0⟩) rfl
                                                               have q355 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨13157, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               have q356 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q31 q171 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨390625, 0, 0⟩) rfl) q351 q353
                                                                 (Cash.Proof.left0 _ _ _ _ _ q354 q355) (@Eq.refl Bool true)
                                                               have q357 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨13157, 0, 0⟩) (⟨0, 13157, 0⟩) rfl
                                                               have q358 := Cash.Proof.both _ _ _ _ _ _ _ q354 q357 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q359 := Cash.Proof.mLeaf _ _ _ (⟨244396, 0, 0⟩) (⟨1, 0, 244395⟩) (⟨1, 0, 0⟩) q36 rfl
                                                               have q360 := Cash.Proof.mLeaf _ _ _ (⟨0, 13157, 0⟩) (⟨1, 0, 244395⟩) (⟨0, 13157, 244395⟩) q200 rfl
                                                               have q361 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                                 ⟨0, 13157, 244395⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               have q362 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 244395⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q359 q360 q361) (Cash.L.negD _ _ 1 q358 (Cash.L.packD _ _ q356))
                                                               have q363 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q364 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 13157, 244395⟩) (⟨13157, 0, 244395⟩) rfl
                                                               have q365 := Cash.Proof.both _ _ _ _ _ _ _ q363 q364 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q366 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                 (Cash.Proof.leaf ⟨13157, 0, 244395⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt
                                                                 (Cash.L.negD _ _ _ q365 q362)
                                                               have q367 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨244396, 0, 13156⟩) (⟨0, 244396, 13156⟩) q36 rfl
                                                               have q368 := Cash.Proof.mLeaf _ _ _ (⟨13157, 0, 244395⟩) (⟨244396, 0, 13156⟩) (⟨1, 0, 0⟩) q200 rfl
                                                               have q369 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 244396, 13156⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                                 ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               have q370 := Cash.Proof.hmul _ _ _ _ _ q366 (@Cash.Proof.hpos ℝ q5 (⟨244396, 0, 13156⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q367 q368 q369)
                                                               have q371 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨115639, 0, 31249⟩) (⟨0, 244396, 13156⟩)
                                                                 (⟨0, 6115912677, 411156249⟩) rfl
                                                               have q372 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 6115912677, 411156249⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               have q373 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6115912677, 411156249⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                                 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨13, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               have q374 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q371 q372) q373
                                                               have q375 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q350 q370 q374
                                                               have q376 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q334 q375 (@Cash.Proof.aj ℝ _ q158 _)
                                                               have q379 := fun (q377 : Cash.L.D q247 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q102)
                                                                 (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q103 (@Cash.Proof.azr ℝ q5 q247) _ 1 5 _ (@Cash.L.topD ℝ q5 q102) q79 q109 q377 rfl
                                                               have q380 := @Cash.L.unpackD ℝ q5 q247 Cash.Proof.Kind.ge (Cash.L.refute _ _ q379)
                                                               have q381 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q242) rfl
                                                               have q382 := Cash.Proof.hmul _ _ _ _ _ q380 (@Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl) q381
                                                               let q384 := Cash.Proof.leaf ⟨50000000, 0, 0⟩ q51
                                                               let q385 := Cash.Proof.pre (Cash.L.Lg q384) 1 Cash.Proof.eps
                                                               let q386 := Cash.Proof.node q54 (Cash.Proof.leaf ⟨1, 0, 0⟩ q385)
                                                               let q387 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q386
                                                               have q388 := Cash.Proof.mLeaf _ _ _ (⟨100000000, 0, 0⟩) (⟨1, 0, 1⟩) (⟨50000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q51) rfl
                                                               have q389 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q52) (@Cash.L.ratio ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q31
                                                                 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                 (@Eq.refl Bool true)) q32) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q384) q388 (@Cash.Proof.ajs ℝ _ q64 _) (@Cash.Proof.both ℝ _ _ q386 _ q64 _ _ _ q363
                                                                 (@Cash.Proof.left0 ℝ _ q54 _ q64 _ _ q141 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _))
                                                               have q390 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50000000, 0, 0⟩) (⟨50000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q51) rfl
                                                               have q391 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 0⟩) rfl) q390 q138
                                                               have q393 := fun (q383 : Cash.L.D q387 3) => @Cash.L.orClash ℝ _ q384 q387 Cash.Proof.Kind.eq Cash.Proof.Kind.eq q389 q391 q383
                                                               have q394 := @Cash.L.unpackD ℝ q5 q387 Cash.Proof.Kind.eq (Cash.L.refute _ _ q393)
                                                               have q395 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q382 q394 (@Cash.Proof.aj ℝ _ _ q387)
                                                               have q396 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                                                               have q397 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                               have q398 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               have q399 := Cash.L.log2Lower _ _ q31 (Cash.Proof.left0 _ _ _ _ _ q397 q398)
                                                               have q400 := Cash.Proof.both _ _ _ _ _ _ _ q397 q363 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q401 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                               have q402 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q36 rfl
                                                               have q403 := Cash.Proof.mulL _ _ _ _ _ _ q401 q402 (@Cash.Proof.aj ℝ _ _ _)
                                                               have q404 := Cash.L.posScaleD _ _ _ 2 q396 q403 (Cash.L.negD _ _ 1 q400 (Cash.L.packD _ _ q399))
                                                               have q405 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
                                                                 (⟨50000000, 0, 34657358⟩) rfl
                                                               have q406 := Cash.Proof.both _ _ _ _ _ _ _ q19 q405 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q407 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q406 q404)
                                                               have q408 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨21605987752059686333486667, 0, 20557812499999999⟩) (⟨0, 21605987752059686333486667, 20557812499999999⟩)
                                                                 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                               have q409 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨21605987752059686333486667, 0, 20557812499999999⟩) (⟨623417028171699013, 0, 411156249⟩) q36 rfl
                                                               have q410 := Cash.Proof.mulL _ _ _ _ _ _ q408 q409 (@Cash.Proof.aj ℝ _ _ _)
                                                               let q411 := Cash.Proof.leaf ⟨5, 0, 0⟩ q242
                                                               have q412 := @Cash.Proof.ajs ℝ q5 q411 (Cash.Proof.leaf ⟨0, 21605987752059686333486667, 20557812499999999⟩ Cash.Proof.eps)
                                                               have q413 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨623417028171699013, 0, 411156249⟩)
                                                                 (⟨623417028582855263, 0, 411156249⟩) rfl
                                                               have q414 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨623417028582855263, 0, 411156249⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q386
                                                               have q415 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 21605987752059686333486667, 20557812499999999⟩ Cash.Proof.eps) q411) (Cash.Proof.node (Cash.Proof.leaf
                                                                 ⟨623417028582855263, 0, 411156249⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q386)
                                                               have q416 := Cash.Proof.both _ _ _ _ _ _ _ q412 (Cash.Proof.left0 _ _ _ _ _ q413 q414) q415
                                                               have q417 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q395 (Cash.Proof.hmul _ _ _ _ _ q407 q41 q410) q416
                                                               let q419 := Cash.Proof.node q241 (Cash.Proof.leaf ⟨0, 1, 0⟩ q385)
                                                               have q420 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨13, 0, 0⟩) rfl) q254 (@Cash.L.topD ℝ q5 q102)
                                                               have q421 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 0⟩) rfl) q390 (Cash.L.refute _ _ q137)
                                                               have q422 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 13) (@Cash.Proof.normAtom ℝ q5 g) q246
                                                               have q423 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 100000000) (@Cash.Proof.normAtom ℝ q5 D) q175
                                                               have q424 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q5 g)
                                                               have q425 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q424 q99) (@Cash.Proof.normAtom ℝ q5 g) q95
                                                               have q426 := Cash.Proof.normMul _ _ _ _ _ q423 (Cash.Proof.powDouble _ _ _ _ q425 q91) q217
                                                               have q427 := Cash.Proof.normMul _ _ _ _ _ q426 (@Cash.Proof.normAtom ℝ q5 (ℓ⁻¹)) q61
                                                               have q428 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                               have q429 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 2) q428
                                                               have q430 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ ℓ) q427) q429 q388
                                                               have q431 := @Cash.Proof.cLeaf ℝ q5 q51 (⟨50000000, 0, 0⟩) (⟨0, 50000000, 0⟩) rfl
                                                               have q432 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) q430) q431
                                                               have q433 := Cash.Proof.normSub _ _ _ _ _ q422 q432 (@Cash.Proof.ajs ℝ _ q239 _)
                                                               have q435 := @Cash.Proof.cLeaf ℝ q5 q51 (⟨0, 50000000, 0⟩) (⟨50000000, 0, 0⟩) rfl
                                                               have q436 := @Cash.Proof.cLeaf ℝ q5 q101 (⟨13, 0, 0⟩) (⟨0, 13, 0⟩) rfl
                                                               have q437 := Cash.Proof.both _ _ _ _ _ _ _ q435 q436 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q438 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 0⟩) (⟨1, 0, 49999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q51) rfl
                                                               have q439 := Cash.Proof.mLeaf _ _ _ (⟨0, 13, 0⟩) (⟨1, 0, 49999999⟩) (⟨0, 13, 49999999⟩) (@Cash.Proof.epsR ℝ q5 q101) rfl
                                                               have q440 := @Cash.Proof.aj ℝ q5 q70 (Cash.Proof.leaf ⟨0, 13, 49999999⟩ q101)
                                                               have q442 := @Cash.Proof.cLeaf ℝ q5 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q443 := @Cash.Proof.cLeaf ℝ q5 q101 (⟨0, 13, 49999999⟩) (⟨13, 0, 49999999⟩) rfl
                                                               have q444 := Cash.Proof.both _ _ _ _ _ _ _ q442 q443 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q445 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 0⟩) (⟨0, 50000000, 0⟩) (@Cash.Proof.epsR ℝ q5 q51) rfl
                                                               have q446 := Cash.Proof.mLeaf _ _ _ (⟨13, 0, 49999999⟩) (⟨50000000, 0, 0⟩) (⟨13, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q101) rfl
                                                               have q447 := Cash.Proof.mulL _ _ _ _ _ _ q445 q446 (@Cash.Proof.aj ℝ _ _ q239)
                                                               have q449 := Cash.Proof.left0 _ _ _ _ _ q435 (@Cash.Proof.azl ℝ q5 q239)
                                                               have q450 := @Cash.Proof.cLeaf ℝ q5 q385 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q451 := Cash.Proof.left1 _ _ _ _ _ q450 (@Cash.Proof.azr ℝ q5 q241)
                                                               let q456 := Cash.Proof.leaf ⟨1, 0, 0⟩ q267
                                                               let q457 := Cash.Proof.node (Cash.Proof.node q456 q243) (Cash.Proof.leaf ⟨0, 1, 0⟩ q282)
                                                               have q458 := @Cash.Proof.left1 ℝ _ q456 q243 q247 Cash.Proof.z q456 q249 (@Cash.Proof.azr ℝ q5 q456)
                                                               have q459 := @Cash.Proof.cLeaf ℝ q5 q282 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q460 := @Cash.Proof.both ℝ _ (Cash.Proof.node q456 q243) (Cash.Proof.leaf ⟨0, 1, 0⟩ q282) q247 q283 q456 Cash.Proof.z q456 q458 q459 (@Cash.Proof.azr ℝ q5 q456)
                                                               have q461 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q97) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q102)
                                                                 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q93) q95 (@Cash.Proof.ajs ℝ q5 q283 q247) q460
                                                               have q462 := @Cash.L.weaken ℝ _ q93 1 3 rfl (Cash.L.refute _ _ q115)
                                                               have q463 := fun (q455 : Cash.L.D q457 3) => Cash.L.orClash _ _ _ _ q461 q462 q455
                                                               have q464 := @Cash.L.unpackD ℝ q5 q457 Cash.Proof.Kind.eq (Cash.L.refute _ _ q463)
                                                               have q465 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q282) rfl
                                                               have q466 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q267) (@Eq.refl Bool true)
                                                               have q467 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q242) rfl
                                                               let q468 := Cash.Proof.leaf ⟨0, 2, 0⟩ q242
                                                               have q469 := Cash.Proof.mulL _ _ _ _ _ _ q466 q467 (@Cash.Proof.aj ℝ q5 q271 q468)
                                                               let q470 := Cash.Proof.leaf ⟨0, 2, 0⟩ q282
                                                               have q471 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q271 q468) q470
                                                               have q472 := Cash.Proof.heqMul _ _ _ q464 (Cash.Proof.mulL _ _ _ _ _ _ q469 q465 q471)
                                                               have q474 := @Cash.Proof.cLeaf ℝ q5 q385 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q475 := Cash.Proof.left1 _ _ _ _ _ q474 (@Cash.Proof.azr ℝ q5 q54)
                                                               have q476 := Cash.Proof.right0 _ _ _ _ _ q475 (@Cash.Proof.aj ℝ q5 q54 q470)
                                                               let q477 := Cash.Proof.node q54 q470
                                                               have q478 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨623417028582855263, 0, 411156249⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q477
                                                               have q479 := @Cash.Proof.aLeaf ℝ q5 q242 (⟨5, 0, 0⟩) (⟨0, 2, 0⟩) (⟨3, 0, 0⟩) rfl
                                                               let q480 := Cash.Proof.node q241 q271
                                                               let q481 := Cash.Proof.leaf ⟨3, 0, 0⟩ q242
                                                               have q482 := Cash.Proof.right1 _ _ _ _ _ q479 (@Cash.Proof.aj ℝ q5 q480 q481)
                                                               let q483 := Cash.Proof.node q480 q481
                                                               have q484 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 21605987752059686333486667, 20557812499999999⟩ Cash.Proof.eps) q483
                                                               have q485 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 21605987752059686333486667, 20557812499999999⟩ Cash.Proof.eps) q483) (Cash.Proof.node (Cash.Proof.leaf
                                                                 ⟨623417028582855263, 0, 411156249⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q477)
                                                               have q486 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q482 q484) (Cash.Proof.left1 _ _ _ _ _ q476 q478) q485
                                                               let q488 := Cash.Proof.node q158 q483
                                                               have q489 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 21605987752059686333486667, 20557812499999999⟩ Cash.Proof.eps) q488
                                                               have q490 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q158 q483) q489
                                                               have q491 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6115912677, 411156249⟩)
                                                                 (⟨623417028582855263, 0, 411156249⟩) (⟨311708511233471293, 0, 205578124⟩) rfl
                                                               have q492 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨311708511233471293, 0, 205578124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               have q493 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨13, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q54
                                                               let q494 := Cash.Proof.node q54 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨13, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               have q495 := Cash.Proof.right0 _ _ _ _ _ q493 (@Cash.Proof.aj ℝ q5 q494 q470)
                                                               let q496 := Cash.Proof.node q494 q470
                                                               have q497 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨311708511233471293, 0, 205578124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q496
                                                               have q498 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q491 q492) q495 q497
                                                               have q499 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 21605987752059686333486667, 20557812499999999⟩ Cash.Proof.eps) q488) (Cash.Proof.node (Cash.Proof.node
                                                                 (Cash.Proof.leaf ⟨311708511233471293, 0, 205578124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨390625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q496)
                                                               have q501 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨21605987752059686333486667, 0, 20557812499999999⟩) (⟨0, 21605987752059686333486667, 20557812499999999⟩) rfl
                                                               have q502 := Cash.Proof.left0 _ _ _ _ _ q176 (@Cash.Proof.azl ℝ q5 q9)
                                                               have q503 := @Cash.Proof.cLeaf ℝ q5 q240 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q504 := @Cash.Proof.both ℝ _ q263 q270 q241 q271 Cash.Proof.z Cash.Proof.z Cash.Proof.z q503 q269 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q505 := @Cash.Proof.cLeaf ℝ q5 q242 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                                               have q506 := @Cash.Proof.both ℝ _ q274 q297 q480 q481 Cash.Proof.z Cash.Proof.z Cash.Proof.z q504 q505 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q507 := @Cash.Proof.both ℝ _ q306 q299 q158 q483 q9 Cash.Proof.z q9 q502 q506 (@Cash.Proof.azr ℝ q5 q9)
                                                               have q508 := Cash.Proof.both _ _ _ _ _ _ _ q501 q507 (@Cash.Proof.azl ℝ q5 q9)
                                                               have q509 := @Cash.Proof.cLeaf ℝ q5 q282 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                               have q510 := @Cash.Proof.cLeaf ℝ q5 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q511 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨13, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q512 := @Cash.Proof.both ℝ _ q64 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨13, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q54 (Cash.Proof.leaf
                                                                 ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨13, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z Cash.Proof.z Cash.Proof.z q510 q511
                                                                 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q513 := Cash.Proof.both _ _ _ _ _ _ _ q512 q509 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q514 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 311708511233471293, 205578124⟩)
                                                                 (⟨311708511233471293, 0, 205578124⟩) rfl
                                                               have q515 := Cash.Proof.both _ _ _ _ _ _ _ q514 q178 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q516 := Cash.Proof.both _ _ _ _ _ _ _ q515 q513 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                               have q517 := Cash.Proof.both _ _ _ _ _ _ _ q508 q516 (@Cash.Proof.azr ℝ q5 q9)
                                                               have q520 := fun (q1 : (¬13 * g ≤ 100000000 * D * g ^ 6 / ℓ / 2 :)) => have q434 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q433 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                                 have q441 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 49999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q438 q439 q440) (Cash.L.negD _ _ 1 q437
                                                                 (Cash.L.packD _ _ q434)) :); have q448 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 0⟩) rfl) q447 (Cash.L.negD _ _ _ q444 q441) :); have q453 := (fun
                                                                 (q418 : Cash.L.D q419 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q239)
                                                                 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q384) q449 q451 _ _ _ _ q420 q421 q448 q418 (@Eq.refl Bool true) :); have q454 := (@Cash.L.unpackD ℝ q5 q419 Cash.Proof.Kind.gt
                                                                 (Cash.L.refute _ _ q453) :); have q473 := (Cash.Proof.hadd _ _ _ _ _ q454 q472 (@Cash.Proof.both ℝ _ q241 _ _ q470 _ _ _ (@Cash.Proof.right0 ℝ _ q271 q468 q241 _ _
                                                                 (@Cash.Proof.aj ℝ _ q241 q271) (@Cash.Proof.aj ℝ _ _ q468)) (@Cash.Proof.aj ℝ _ _ q470) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                                 have q487 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q417 q473 q486 :);
                                                                 have q500 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q376 q487 (Cash.Proof.both _ _ _ _ _ _ _ q490 q498 q499) :);
                                                                 have q518 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q330 q500 q517 :); have q519 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q29 q518 q209 :);
                                                                 (Cash.Proof.hfalse q519 :)
                                                               exact Classical.byContradiction q520)
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
     have q6 := fun (q1 : (¬Nat.cast t.L / q t * (D * ((8 * g) ^ 6 / Nat.cast t.L)) + (12 * g + 1) ≤ paint D * g ^ 6 / ℓ :)) =>
       have q4 : ((paint D * g ^ 6 / ℓ :) : ℝ) < (Nat.cast t.L / q t * (D * ((8 * g) ^ 6 / Nat.cast t.L)) + (12 * g + 1) :) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination m + q4 + n + h : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q6)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
   let q3 := Nat.cast t.L / q t
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
   have q9 := fun (q1 : (¬w + 12 * g + 1 + (q3 * (p t * (rdLog K / 2)) + (q3 * (D * (p t * log (3 / p t))) + q3 * (D * ((8 * g) ^ 6 / Nat.cast t.L)))) ≤ w + (Nat.cast t.m * (discFactor t.m * (rdLog K / 2)) + Nat.cast t.m * (paint D * log
     (2 / ℓ))) + paint D * g ^ 6 / ℓ :)) => have q7 : ((w + (Nat.cast t.m * (discFactor t.m * (rdLog K / 2)) + Nat.cast t.m * (paint D * log
                                              (2 / ℓ))) + paint D * g ^ 6 / ℓ :) : ℝ) < (w + 12 * g + 1 + (q3 * (p t * (rdLog K / 2)) + (q3 * (D * (p t * log (3 / p t))) + q3 * (D * ((8 * g) ^ 6 / Nat.cast t.L)))) :) := ((not_le.mp q1) :);
     (lt_irrefl _ (by linear_combination rd + tail + lg + q7 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q9)

end Wing

/-- Fresh mask for payload. -/
structure Mask (ι : K →+* F) (D : ℝ) (b : Band) (ℓ : ℝ) (m : ℕ) (w g : ℝ)
    (x : Batch P K) : Prop where
  sealed : Sealed ι b m (w+12*g) x
  entropy :
    dimℚ K * (w + 12*g - rdLog K/2 - m*exp (-g)/10) - m*b.ell ≤ x.e
  height : x.h ≤ m * b.mu * load K D ℓ m w g

set_option maxHeartbeats 4000000 in
theorem Cut.mask [Laws P] {ι : K →+* F} {D : ℝ}
    (cut : Cut P ι D) (d : 1 ≤ D)
    (b : Band) (short : b.b ≤ (3/2)*b.a)
    (ℓ : ℝ) (l : 0 < ℓ) (r : ℓ ≤ 1) (be : ℓ ≤ 16*b.ell)
    {m : ℕ} (pos : 0 < m) {w g : ℝ} (wide : HR.rad K ≤ exp w) (h : 1 ≤ g) :
    ∃ x : Batch P K, Mask ι (paint D) b ℓ m w g x := by
  obtain ⟨L,dy,lo,hi,bnd⟩ := dyad m pos
  obtain ⟨t,n,rfl,rfl,rfl⟩ := Wing.make b short pos dy lo hi
  obtain ⟨x,f,e,c⟩ := cut t n (8*g) (by (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                         have q5 := fun (q1 : ¬1 ≤ 8 * g) => have q3 : ((8 * g) : ℝ) < 1 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 + 8 * h : (0 : ℝ) < 0) :)
                                         exact Classical.byContradiction q5)) (w+12*g)
    (by (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1 qi2 _
         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
         let q3 := rexp (w + 12 * g)
         have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
         let q5 := rexp (-(8 * g))
         let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
         let q8 := q3⁻¹
         let q9 := Cash.Proof.pre q8 1 Cash.Proof.eps
         let q10 := Cash.Proof.pre (HR.rad K) 1 q9
         let q11 := Cash.Proof.leaf ⟨4, 0, 0⟩ q10
         let q12 := Cash.Proof.pre (Cash.L.Lg q11) 1 Cash.Proof.eps
         let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
         let q14 := log q5
         let q15 := Cash.Proof.pre q14 1 Cash.Proof.eps
         let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
         let q17 := Cash.Proof.node q13 q16
         have q18 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
           (And.left (Cash.L.Rules.exp (-(8 * g))))
         let q19 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
         have q20 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q19) rfl
         have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 4) (@Cash.Proof.normAtom ℝ q7 (HR.rad K)) q20
         have q22 := Cash.Proof.preL (HR.rad K) _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q9)
         have q23 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q22 rfl
         have q24 := Cash.Proof.normMul _ _ _ _ _ q21 (@Cash.Proof.normAtom ℝ q7 q8) q23
         have q25 := Eq.trans (@Cash.Rules.div_rule ℝ q7 (4 * HR.rad K) q3) q24
         let q26 := Cash.Proof.pre q5 1 Cash.Proof.eps
         have q27 := @Cash.Proof.cLeaf ℝ q7 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q27
         let q29 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
         have q30 := Cash.Proof.normSub _ _ _ _ _ q25 q28 (@Cash.Proof.aj ℝ q7 q11 q29)
         have q32 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q10) rfl
         have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q7 q26) (@Eq.refl Bool true)
         let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
         let q35 := Cash.Proof.leaf ⟨0, 1, 3⟩ q26
         have q36 := Cash.Proof.mulL _ _ _ _ _ _ q32 q33 (@Cash.Proof.aj ℝ q7 q34 q35)
         have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q10) rfl
         have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q26) rfl
         have q40 := @Cash.Proof.mulL ℝ _ q34 q35 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q11 q29 (Cash.Proof.node q11 q29) q38 q39 (@Cash.Proof.aj ℝ q7 q11 q29)
         have q42 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) (@Cash.Proof.normAtom ℝ q7 q14)
         have q43 := @Cash.Proof.cLeaf ℝ q7 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q44 := @Cash.Proof.left1 ℝ _ q11 q29 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) Cash.Proof.z q11 q43 (@Cash.Proof.azr ℝ q7 q11)
         have q45 := @Cash.Proof.cLeaf ℝ q7 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
         have q47 := @Cash.Proof.left1 ℝ _ q13 q16 q46 Cash.Proof.z q13 q45 (@Cash.Proof.azr ℝ q7 q13)
         have q48 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) q38 (@Cash.L.topD ℝ q7 q34)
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
         have q63 := @Cash.Proof.hpos ℝ q7 (⟨4529206799632879, 0, 24999999⟩) rfl
         have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4529206799632879, 0, 24999999⟩) (⟨4529206799632879, 0, 24999999⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
         have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨4529206799632879, 0, 24999999⟩) (⟨0, 261370564, 0⟩) q58 rfl
         have q66 := Cash.Proof.mulL _ _ _ _ _ _ q64 q65 (@Cash.Proof.aj ℝ _ _ _)
         let q68 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ q19)) 1 Cash.Proof.eps
         let q69 := Cash.Proof.leaf ⟨1, 0, 0⟩ q68
         let q70 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
         let q71 := Cash.Proof.pre (Cash.L.Lg q70) 1 Cash.Proof.eps
         let q72 := Cash.Proof.leaf ⟨0, 1, 0⟩ q71
         let q73 := Cash.Proof.node q69 (Cash.Proof.node q72 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
         have q74 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨4, 0, 0⟩ q19)
         have q75 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
         have q76 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have q77 := Cash.L.assemble _ _ _ _ _ _ q53 q53 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q75 q76
         let q78 := Cash.Proof.leaf ⟨1, 0, 0⟩ q71
         have q79 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q78
         have q80 := @Cash.Proof.cLeaf ℝ q7 q71 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q81 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have q82 := Cash.Proof.both _ _ _ _ _ _ _ q80 q81 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
         have q83 := Cash.Proof.left1 _ _ _ _ _ q82 (@Cash.Proof.azr ℝ q7 q69)
         have q84 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q77 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q70) q74 q20 q79 q83
         have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q19) rfl
         have q87 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q88 := Cash.Proof.left0 _ _ _ _ _ q87 (@Cash.Proof.azl ℝ q7 q70)
         have q89 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl)
         have q90 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q91 := @Cash.Proof.cLeaf ℝ q7 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q92 := Cash.Proof.both _ _ _ _ _ _ _ q90 q91 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
         have q93 := @Cash.Proof.cLeaf ℝ q7 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q94 := Cash.Proof.both _ _ _ _ _ _ _ q87 q93 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
         have q95 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q70 _ _ (@Cash.Proof.normAtom ℝ q7 (HR.rad K)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q90) (@Cash.Proof.ajs ℝ _ q70 _))
           (@HR.one_le_rad _ _ qi2)
         have q96 := Cash.L.negD _ _ 6 q92 (Cash.L.negD _ _ 5 q94 (Cash.L.packD _ _ q95))
         have q98 := fun (q86 : Cash.L.D q70 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q70) (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) q88 (@Cash.Proof.azr ℝ q7 q78) _ 1 5 _ q86 q89 q96
           (@Cash.L.topD ℝ q7 q78) rfl
         have q99 := @Cash.L.weaken ℝ _ q70 1 3 rfl (Cash.L.refute _ _ q98)
         have q100 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) q85 q99
         have q101 := fun (q67 : Cash.L.D q73 3) => Cash.L.orClash _ _ _ _ q84 q100 q67
         have q102 := @Cash.L.unpackD ℝ q7 q73 Cash.Proof.Kind.eq (Cash.L.refute _ _ q101)
         have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q68) (@Eq.refl Bool true)
         have q104 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q71) rfl
         have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q58 rfl
         have q106 := Cash.Proof.mulL _ _ _ _ _ _ q104 q105 (@Cash.Proof.aj ℝ _ q78 _)
         let q107 := Cash.Proof.leaf ⟨0, 1, 0⟩ q68
         have q108 := @Cash.Proof.aj ℝ q7 q107 (Cash.Proof.node q78 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
         have q109 := Cash.Proof.heqMul _ _ _ q102 (Cash.Proof.mulL _ _ _ _ _ _ q103 q106 q108)
         have q110 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨4529206799632879, 0, 24999999⟩ Cash.Proof.eps) q107
         have q111 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 261370564, 0⟩) (⟨2, 0, 0⟩) (⟨0, 261370562, 0⟩) rfl
         have q112 := @Cash.Proof.aj ℝ q7 q78 (Cash.Proof.leaf ⟨0, 261370562, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
         let q113 := Cash.Proof.node (Cash.Proof.leaf ⟨4529206799632879, 0, 24999999⟩ Cash.Proof.eps) q107
         let q114 := Cash.Proof.node q78 (Cash.Proof.leaf ⟨0, 261370562, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
         have q115 := Cash.Proof.both _ _ _ _ _ _ _ q110 (Cash.Proof.right1 _ _ _ _ _ q111 q112) (@Cash.Proof.aj ℝ q7 q113 q114)
         have q116 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q62 q63 q66) q109 q115
         let q117 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
         have q118 := @Cash.Proof.cLeaf ℝ q7 q117 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q119 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (log q3)) q118
         let q120 := log q3⁻¹
         let q121 := Cash.Proof.pre q120 1 Cash.Proof.eps
         have q122 := @Cash.Proof.cLeaf ℝ q7 q121 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q123 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q120) q122
         let q124 := Cash.Proof.leaf ⟨0, 1, 0⟩ q117
         let q125 := Cash.Proof.leaf ⟨0, 1, 0⟩ q121
         have q126 := Cash.Proof.normSub _ _ _ _ _ q119 q123 (@Cash.Proof.ajs ℝ q7 q124 q125)
         have q127 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q126 (And.right (And.right (Cash.L.Rules.inv q3)))
         have q128 := @Cash.Proof.cLeaf ℝ q7 q121 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q129 := @Cash.Proof.cLeaf ℝ q7 q117 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         let q130 := Cash.Proof.leaf ⟨1, 0, 0⟩ q121
         let q131 := Cash.Proof.leaf ⟨1, 0, 0⟩ q117
         have q132 := @Cash.Proof.both ℝ _ q125 q124 q130 q131 Cash.Proof.z Cash.Proof.z Cash.Proof.z q128 q129 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
         have q133 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q130 q131) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q132 (Cash.L.packD _ _ q127))
         have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q121) (@Eq.refl Bool true)
         have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q117) rfl
         have q136 := @Cash.Proof.mulL ℝ _ q130 q131 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q125 q124 (Cash.Proof.node q125 q124) q134 q135 (@Cash.Proof.aj ℝ q7 q125 q124)
         let q137 := Cash.Proof.pre g 1 Cash.Proof.eps
         have q138 := @Cash.Proof.cLeaf ℝ q7 q137 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q139 := Cash.Proof.both _ _ _ _ _ _ _ q90 q138 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
         have q140 := @Cash.Proof.cLeaf ℝ q7 q137 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q141 := Cash.Proof.both _ _ _ _ _ _ _ q87 q140 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
         have q142 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q90) (@Cash.Proof.ajs ℝ _ _ _)) h
         have q143 := Cash.L.negD _ _ 6 q139 (Cash.L.negD _ _ 5 q141 (Cash.L.packD _ _ q142))
         let q144 := Cash.Proof.leaf ⟨1, 0, 0⟩ q137
         have q145 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q144) Cash.Proof.Kind.ge q143
         have q146 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
         have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q137) rfl
         let q148 := Cash.Proof.leaf ⟨4, 0, 0⟩ q137
         have q149 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 4, 0⟩ Cash.Proof.eps) q148
         have q150 := Cash.Proof.hmul _ _ _ _ _ q145 (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q146 q147 q149)
         have q151 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q133 q136) q150 (@Cash.Proof.left0 ℝ _ q125 q124 _ _ _ (@Cash.Proof.right1 ℝ _ _ q148 q125 _ _ (@Cash.Proof.aj ℝ _ q125 q148)
           (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q124))
         let q153 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
         let q154 := Cash.Proof.node q130 q153
         let q155 := Cash.Proof.node q69 q154
         have q156 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q3 q3 _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ q7 q8)) (@Cash.Proof.normAtom ℝ q7 q120)
         have q157 := @Cash.Proof.cLeaf ℝ q7 q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q158 := @Cash.Proof.left0 ℝ _ q125 q13 q130 Cash.Proof.z q13 q128 (@Cash.Proof.azl ℝ q7 q13)
         let q159 := Cash.Proof.node q125 q13
         have q160 := @Cash.Proof.both ℝ _ q107 q159 q69 q130 Cash.Proof.z q13 q13 q157 q158 (@Cash.Proof.azl ℝ q7 q13)
         have q161 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q74 q156 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q11) q23 (@Cash.Proof.aj ℝ q7 q69 q130) q160
         have q163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
         have q165 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 q3))
         let q171 := Cash.Proof.pre q3 1 Cash.Proof.eps
         have q172 := @Cash.Proof.cLeaf ℝ q7 q171 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q173 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) q172
         have q174 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q171)
         have q175 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q173 q174
         have q177 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z))
           (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (w + 12 * g)))
         have q179 := fun (q170 : q3 ≤ 0) => have q176 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q175 q170 :); have q178 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q176) (Cash.L.negD _ _ 1 q172 (Cash.L.packD _ _ q177)) :);
           (Cash.L.botD _ q178 :)
         have q180 := fun (q164 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) 6) => have q169 := (fun (q166 : 0 < q8) => have q167 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q8 _ _ _ _
           (@Cash.Proof.normAtom ℝ q7 q8) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q166 :); have q168 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q167) q164 :);
           (Cash.L.botD _ q168 :) :); (Or.elim (And.left q165) q169 q179 :)
         have q182 := fun (q162 : Cash.L.D q34 6) => Cash.L.Product.conflict _ _ _ q163 _ _ _ (Cash.L.refute _ _ q98) (Cash.L.refute _ _ q180) q162 rfl
         have q183 := @Cash.L.weaken ℝ _ q34 1 3 rfl (Cash.L.refute _ _ q182)
         have q184 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) q38 q183
         have q185 := @Cash.Proof.cLeaf ℝ q7 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q186 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q187 := Cash.Proof.both _ _ _ _ _ _ _ q122 q186 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
         have q188 := @Cash.Proof.both ℝ _ q69 q154 q107 q159 Cash.Proof.z Cash.Proof.z Cash.Proof.z q185 q187 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
         have q190 := fun (q152 : Cash.L.D q155 3) => have q189 := (@Cash.L.negD ℝ _ q155 (Cash.Proof.node q107 q159) 3 q188 q152 :); (Cash.L.orClash _ _ _ _ q161 q184 q189 :)
         have q191 := @Cash.L.unpackD ℝ q7 q155 Cash.Proof.Kind.eq (Cash.L.refute _ _ q190)
         let q193 := Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps
         let q194 := Cash.Proof.leaf ⟨0, 1, 0⟩ q193
         have q195 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q196 := Cash.Proof.left1 _ _ _ _ _ q195 (@Cash.Proof.azr ℝ q7 q70)
         have q197 := @Cash.L.topD ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps))
         have q198 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q199 := Cash.Proof.both _ _ _ _ _ _ _ q91 q198 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
         have q200 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ q70 _ (@Cash.Proof.normAtom ℝ q7 (HR.rad K)) q93) (@Cash.Proof.ajs ℝ _ _ _)) wide
         have q201 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp w)) (@Cash.Proof.normAtom ℝ q7 (log (rexp w)))
         have q202 := @Cash.Proof.cLeaf ℝ q7 q193 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         let q203 := Cash.Proof.leaf ⟨1, 0, 0⟩ q193
         have q204 := @Cash.Proof.left1 ℝ _ q78 q194 q203 Cash.Proof.z q78 q202 (@Cash.Proof.azr ℝ q7 q78)
         have q206 := fun (q192 : Cash.L.D (Cash.Proof.node q78 q194) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q70) q201 q196 q204 _ _ 6 _ (Cash.L.refute _ _ q98) q197 (Cash.L.negD _ _ 5 q199
           (Cash.L.packD _ _ q200)) q192 (@Eq.refl Bool true)
         have q207 := @Cash.Proof.cLeaf ℝ q7 q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q208 := Cash.Proof.both _ _ _ _ _ _ _ q207 q202 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
         have q209 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q72 q203) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q208 (Cash.L.refute _ _ q206))
         have q210 := @Cash.Proof.hpos ℝ q7 (⟨50000000, 0, 34657358⟩) rfl
         have q211 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
         have q212 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
         have q213 := Cash.L.log2Lower _ _ q53 (Cash.Proof.left0 _ _ _ _ _ q211 q212)
         have q214 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q215 := Cash.Proof.both _ _ _ _ _ _ _ q211 q214 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
         have q216 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
         have q217 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q58 rfl
         have q218 := Cash.Proof.mulL _ _ _ _ _ _ q216 q217 (@Cash.Proof.aj ℝ _ _ _)
         have q219 := Cash.L.posScaleD _ _ _ 2 q210 q218 (Cash.L.negD _ _ 1 q215 (Cash.L.packD _ _ q213))
         have q220 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
         have q221 := Cash.Proof.both _ _ _ _ _ _ _ q90 q220 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
         have q222 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q221 q219)
         have q223 := @Cash.Proof.hpos ℝ q7 (⟨4529206699632879, 0, 24999999⟩) rfl
         have q224 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4529206699632879, 0, 24999999⟩) (⟨0, 4529206699632879, 24999999⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
         have q225 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨4529206699632879, 0, 24999999⟩) (⟨261370562, 0, 0⟩) q58 rfl
         have q226 := Cash.Proof.mulL _ _ _ _ _ _ q224 q225 (@Cash.Proof.aj ℝ _ _ _)
         have q227 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q209 (Cash.Proof.hmul _ _ _ _ _ q222 q223 q226) (@Cash.Proof.left0 ℝ _ q72 q203 _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q72 _ _ (@Cash.Proof.aj ℝ _ q72 _) (@Cash.Proof.aj ℝ _ _ _))
           (@Cash.Proof.aj ℝ _ _ q203))
         have q228 := @Cash.Proof.ajs ℝ q7 q69 (Cash.Proof.leaf ⟨0, 4529206699632879, 24999999⟩ Cash.Proof.eps)
         let q229 := Cash.Proof.node q72 (Cash.Proof.leaf ⟨261370562, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
         let q230 := Cash.Proof.node q153 q229
         have q231 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q153 q229) (@Cash.Proof.aj ℝ q7 q130 q230)
         let q232 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 4529206699632879, 24999999⟩ Cash.Proof.eps) q69
         let q233 := Cash.Proof.node q130 q230
         have q234 := Cash.Proof.both _ _ _ _ _ _ _ q228 q231 (@Cash.Proof.aj ℝ q7 q232 q233)
         have q235 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q232 q233) q203
         have q236 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q191 q227 (Cash.Proof.right0 _ _ _ _ _ q234 q235)
         have q237 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨0, 4, 0⟩) (⟨0, 4529206699632879, 24999999⟩) (⟨0, 4529206799632879, 24999999⟩) rfl
         have q238 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 4529206799632879, 24999999⟩ Cash.Proof.eps) q69
         have q239 := Cash.Proof.left0 _ _ _ _ _ q128 (@Cash.Proof.azl ℝ q7 q148)
         let q240 := Cash.Proof.node q148 q230
         have q241 := @Cash.Proof.right0 ℝ _ q130 q230 (Cash.Proof.node q125 q148) q148 q240 q239 (@Cash.Proof.aj ℝ q7 q148 q230)
         let q242 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 4529206799632879, 24999999⟩ Cash.Proof.eps) q69
         have q243 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q237 q238) q241 (@Cash.Proof.aj ℝ q7 q242 q240)
         let q244 := Cash.Proof.node q242 q240
         let q245 := Cash.Proof.node q203 q124
         have q246 := Cash.Proof.both _ _ _ _ _ _ _ q243 (@Cash.Proof.ajs ℝ q7 q124 q203) (@Cash.Proof.aj ℝ q7 q244 q245)
         have q247 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q151 q236 q246
         have q248 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨4529206799632879, 0, 24999999⟩) (⟨0, 4529206799632879, 24999999⟩) rfl
         have q249 := Cash.Proof.both _ _ _ _ _ _ _ q248 q157 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
         have q250 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 261370562, 0⟩) (⟨261370562, 0, 0⟩) rfl
         have q251 := Cash.Proof.both _ _ _ _ _ _ _ q207 q250 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
         have q252 := Cash.Proof.right1 _ _ _ _ _ q251 (@Cash.Proof.azr ℝ q7 q153)
         let q253 := Cash.Proof.node q148 q153
         have q254 := @Cash.Proof.right1 ℝ _ q148 q230 q114 q153 q253 q252 (@Cash.Proof.aj ℝ q7 q148 q153)
         have q255 := @Cash.Proof.both ℝ _ q113 q114 q242 q240 Cash.Proof.z q253 q253 q249 q254 (@Cash.Proof.azl ℝ q7 q253)
         have q256 := @Cash.Proof.right0 ℝ _ q244 q245 (Cash.Proof.node q113 q114) q253 (Cash.Proof.node q253 q245) q255 (@Cash.Proof.aj ℝ q7 q253 q245)
         have q257 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q116 q247 q256
         let q258 := Cash.Proof.pre w 1 Cash.Proof.eps
         have q259 := @Cash.Proof.cLeaf ℝ q7 q258 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q260 := Cash.Proof.both _ _ _ _ _ _ _ q202 q259 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
         have q261 := @Cash.Proof.cLeaf ℝ q7 q193 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q262 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (log (rexp w))) q261
         let q263 := Cash.Proof.leaf ⟨1, 0, 0⟩ q258
         let q264 := Cash.Proof.node q194 q263
         have q265 := @Cash.Proof.normSub ℝ _ w (log (rexp w)) q263 q194 q264 (@Cash.Proof.normAtom ℝ q7 w) q262 (@Cash.Proof.ajs ℝ q7 q263 q194)
         have q266 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q265 (And.right (Cash.L.Rules.exp w))
         let q267 := Cash.Proof.leaf ⟨0, 1, 0⟩ q258
         let q268 := Cash.Proof.node q203 q267
         have q269 := @Cash.L.negD ℝ _ q264 q268 4 q260 (Cash.L.packD _ _ q266)
         have q270 := @Cash.L.unpackD ℝ q7 q268 Cash.Proof.Kind.eq q269
         have q271 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q193) rfl
         have q272 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q258) rfl
         have q273 := Cash.Proof.mulL _ _ _ _ _ _ q271 q272 (@Cash.Proof.aj ℝ q7 q194 q263)
         have q274 := @Cash.Proof.heqMul ℝ _ q268 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q264 q270 q273
         have q275 := Cash.Proof.mLeaf _ _ _ (⟨12, 0, 0⟩) (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q137) rfl
         have q276 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 12) (@Cash.Proof.normAtom ℝ q7 g) q275
         have q277 := @Cash.Proof.ajs ℝ q7 q263 (Cash.Proof.leaf ⟨12, 0, 0⟩ q137)
         have q278 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 w) q276 q277
         have q279 := Cash.Proof.normSub _ _ _ _ _ q278 q119 (@Cash.Proof.left1 ℝ _ _ q263 q124 _ _ (@Cash.Proof.ajs ℝ _ q263 q124) (@Cash.Proof.aj ℝ _ _ _))
         have q280 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q279 (And.right (Cash.L.Rules.exp (w + 12 * g)))
         have q281 := Cash.Proof.mLeaf _ _ _ (⟨12, 0, 0⟩) (⟨1, 0, 11⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q137) rfl
         have q282 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 11⟩) (⟨0, 1, 11⟩) (@Cash.Proof.epsR ℝ q7 q117) rfl
         have q283 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 11⟩) (⟨1, 0, 11⟩) (@Cash.Proof.epsR ℝ q7 q258) rfl
         have q284 := Cash.Proof.mulL _ _ _ _ _ _ q282 q283 (@Cash.Proof.aj ℝ _ _ _)
         let q285 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 11⟩ q117) (Cash.Proof.leaf ⟨1, 0, 11⟩ q258)
         have q286 := Cash.Proof.mulL _ _ _ _ _ _ q281 q284 (@Cash.Proof.aj ℝ q7 q144 q285)
         have q287 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 11⟩) rfl) q286 (Cash.L.packD _ _ q280)
         have q288 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q144 q285) Cash.Proof.Kind.eq q287
         have q289 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 12, 0⟩) (⟨0, 12, 0⟩) (@Cash.Proof.epsR ℝ q7 q137) rfl
         have q290 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 11⟩) (⟨0, 12, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q117) rfl
         have q291 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 11⟩) (⟨0, 12, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q258) rfl
         have q292 := Cash.Proof.mulL _ _ _ _ _ _ q290 q291 (@Cash.Proof.aj ℝ q7 q131 q267)
         let q293 := Cash.Proof.node q131 q267
         have q294 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 12, 0⟩ q137) q293
         have q295 := Cash.Proof.heqMul _ _ _ q288 (Cash.Proof.mulL _ _ _ _ _ _ q289 q292 q294)
         have q296 := @Cash.Proof.right1 ℝ _ q131 q267 q263 Cash.Proof.z q131 q259 (@Cash.Proof.azr ℝ q7 q131)
         let q297 := Cash.Proof.node q194 q131
         have q298 := @Cash.Proof.left1 ℝ _ q194 q263 q293 q131 q297 q296 (@Cash.Proof.aj ℝ q7 q194 q131)
         have q299 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 12, 0⟩ q137) q297
         have q300 := Cash.Proof.hadd _ _ _ _ _ q274 q295 (Cash.Proof.right1 _ _ _ _ _ q298 q299)
         have q301 := @Cash.Proof.cLeaf ℝ q7 q137 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
         have q302 := Cash.Proof.both _ _ _ _ _ _ _ q301 q45 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
         have q303 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q137) rfl
         have q304 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 8) (@Cash.Proof.normAtom ℝ q7 g) q303
         have q305 := @Cash.Proof.cLeaf ℝ q7 q137 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
         have q306 := @Cash.Proof.cLeaf ℝ q7 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q307 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q14) q306
         let q308 := Cash.Proof.leaf ⟨0, 8, 0⟩ q137
         let q309 := Cash.Proof.node q308 q16
         have q310 := @Cash.Proof.normSub ℝ _ (-(8 * g)) q14 q308 q16 q309 (Cash.Proof.normNeg _ _ _ q304 q305) q307 (@Cash.Proof.aj ℝ q7 q308 q16)
         have q311 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q310 (And.right (Cash.L.Rules.exp (-(8 * g))))
         have q312 := @Cash.L.negD ℝ _ q309 (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ q137) q46) 4 q302 (Cash.L.packD _ _ q311)
         have q313 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q137) rfl
         have q314 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR ℝ q7 q15) rfl
         have q315 := Cash.Proof.mulL _ _ _ _ _ _ q313 q314 (@Cash.Proof.aj ℝ _ q144 _)
         have q316 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 7⟩) rfl) q315 q312
         have q317 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q144 (Cash.Proof.leaf ⟨1, 0, 7⟩ q15)) Cash.Proof.Kind.eq q316
         have q318 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q137) rfl
         have q319 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 7⟩) (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q15) rfl
         have q320 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨8, 0, 0⟩ q137) q46
         have q321 := Cash.Proof.heqMul _ _ _ q317 (Cash.Proof.mulL _ _ _ _ _ _ q318 q319 q320)
         have q322 := @Cash.Proof.aLeaf ℝ q7 q137 (⟨0, 12, 0⟩) (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) rfl
         have q323 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 4, 0⟩ q137) (Cash.Proof.node q297 q46)
         have q324 := Cash.Proof.both _ _ _ _ _ _ _ q322 (@Cash.Proof.aj ℝ q7 q297 q46) q323
         have q325 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q300 q321 q324
         have q326 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q257 q325 (@Cash.Proof.both ℝ _ q253 q245 _ _ q153 q46 _ (@Cash.Proof.left0 ℝ _ q148 q153 _ _ q153 (@Cash.Proof.cLeaf ℝ _ q137 _ _ (@Eq.refl Bool true))
           (@Cash.Proof.azl ℝ _ q153)) (@Cash.Proof.right0 ℝ _ q297 q46 q245 _ q46 (@Cash.Proof.both ℝ _ q203 q124 q194 q131 _ _ _ q261 q129 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ q46)) (@Cash.Proof.aj ℝ _ q153 q46))
         have q327 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q328 := Cash.Proof.both _ _ _ _ _ _ _ q327 q45 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
         have q330 := fun (q1 : ¬4 * HR.rad K / q3 ≤ q5) => have q31 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q30 (@Cash.Proof.negLE ℝ _ _ q5 q1) :); have q37 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 3⟩) rfl) q36
           (Cash.L.packD _ _ q31) :); have q41 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) q40 q37 :); have q50 := (fun (q6 : Cash.L.D q17 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
           (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q11) q42 q44 q47 _ 1 _ _ q48 (Cash.L.packD _ _ q18) q41 q6 (@Eq.refl Bool true) :); have q51 := (@Cash.L.unpackD ℝ q7 q17 Cash.Proof.Kind.gt (Cash.L.refute _ _ q50) :);
           have q329 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q51 q326 q328 :); (Cash.Proof.hfalse q329 :)
         exact Classical.byContradiction q330))
  refine ⟨x,f,?_, t.pay x d h l r be bnd (entropy_bound f (by (set_option backward.isDefEq.respectTransparency false in
                                                               rename_i qi1 qi2 _
                                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                               have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
                                                               let q4 := w + 12 * g
                                                               let q5 := rexp q4
                                                               let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                               let q8 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
                                                               let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                                               let q10 := Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps
                                                               let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                                               let q12 := Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps
                                                               let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                                               have q14 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q15 := Cash.Proof.left0 _ _ _ _ _ q14 (@Cash.Proof.azl ℝ q7 q9)
                                                               have q17 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q18 := Cash.Proof.left0 _ _ _ _ _ q17 (@Cash.Proof.azl ℝ q7 q9)
                                                               have q19 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl)
                                                               have q20 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q21 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q22 := Cash.Proof.both _ _ _ _ _ _ _ q20 q21 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                               have q23 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q24 := Cash.Proof.both _ _ _ _ _ _ _ q17 q23 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                               have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q9 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                 (@Cash.Proof.normOne ℝ _) q20) (@Cash.Proof.ajs ℝ _ q9 _)) (@HR.one_le_rad _ _ qi2)
                                                               have q26 := Cash.L.negD _ _ 6 q22 (Cash.L.negD _ _ 5 q24 (Cash.L.packD _ _ q25))
                                                               have q28 := fun (q16 : Cash.L.D q9 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q9) (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) q18
                                                                 (@Cash.Proof.azr ℝ q7 q11) _ 1 5 _ q16 q19 q26 (@Cash.L.topD ℝ q7 q11) rfl
                                                               have q29 := @Cash.L.topD ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps))
                                                               have q30 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q31 := Cash.Proof.both _ _ _ _ _ _ _ q30 q21 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                               have q32 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ q9 _
                                                                 (@Cash.Proof.normAtom ℝ _ _) q23) (@Cash.Proof.aj ℝ _ _ _)) wide
                                                               have q34 := fun (q6 : Cash.L.D (Cash.Proof.node q11 q13) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q9)
                                                                 (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)) q15 (@Cash.Proof.left1 ℝ _ q11 q13 _ _ q11 (@Cash.Proof.cLeaf ℝ _ q12 _ _ rfl)
                                                                 (@Cash.Proof.azr ℝ _ q11)) _ _ 6 _ (Cash.L.refute _ _ q28) q29 (Cash.L.negD _ _ 5 q31 (Cash.L.packD _ _ q32)) q6 rfl
                                                               have q35 := @Cash.Proof.cLeaf ℝ q7 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q36 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                               have q38 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q37
                                                                 (Cash.L.refute _ _ q34))
                                                               have q39 := @Cash.Proof.hpos ℝ q7 (⟨100000000, 0, 69314718⟩) rfl
                                                               have q40 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                               have q41 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q42 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                               have q43 := Cash.L.log2Upper _ _ q40 (Cash.Proof.left1 _ _ _ _ _ q41 q42)
                                                               have q44 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                               have q45 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                               have q46 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q45 rfl
                                                               have q47 := Cash.Proof.mulL _ _ _ _ _ _ q44 q46 (@Cash.Proof.aj ℝ _ _ _)
                                                               have q48 := Cash.L.posScaleD _ _ _ 1 q39 q47 (Cash.L.packD _ _ q43)
                                                               have q49 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q48
                                                               have q50 := @Cash.Proof.hpos ℝ q7 (⟨18392150599632879, 0, 24999999⟩) rfl
                                                               have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨18392150599632879, 0, 24999999⟩) (⟨18392150599632879, 0, 24999999⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                               have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨18392150599632879, 0, 24999999⟩) (⟨0, 1061370564, 0⟩) q45 rfl
                                                               have q53 := Cash.Proof.mulL _ _ _ _ _ _ q51 q52 (@Cash.Proof.aj ℝ _ _ _)
                                                               let q55 := Cash.Proof.leaf ⟨4, 0, 0⟩ q8
                                                               let q56 := Cash.Proof.pre (Cash.L.Lg q55) 1 Cash.Proof.eps
                                                               let q57 := Cash.Proof.leaf ⟨1, 0, 0⟩ q56
                                                               let q58 := log q5
                                                               let q59 := Cash.Proof.pre q58 1 Cash.Proof.eps
                                                               let q60 := Cash.Proof.leaf ⟨0, 1, 0⟩ q59
                                                               let q61 := Cash.Proof.node q57 q60
                                                               have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
                                                               have q63 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) q62 (@Cash.L.topD ℝ q7 q9)
                                                               have q64 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                 (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp q4))
                                                               have q65 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q8) rfl
                                                               have q66 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 4) (@Cash.Proof.normAtom ℝ q7 (HR.rad K)) q65
                                                               let q67 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                                               have q68 := @Cash.Proof.cLeaf ℝ q7 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q69 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q68
                                                               let q70 := Cash.Proof.leaf ⟨0, 1, 0⟩ q67
                                                               have q71 := Cash.Proof.normSub _ _ _ _ _ q66 q69 (@Cash.Proof.aj ℝ q7 q55 q70)
                                                               have q73 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
                                                               have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q7 q67) (@Eq.refl Bool true)
                                                               let q75 := Cash.Proof.leaf ⟨0, 1, 3⟩ q67
                                                               have q76 := Cash.Proof.mulL _ _ _ _ _ _ q73 q74 (@Cash.Proof.aj ℝ q7 q9 q75)
                                                               have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q67) rfl
                                                               have q79 := @Cash.Proof.mulL ℝ _ q9 q75 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q55 q70 (Cash.Proof.node q55 q70) q62 q78 (@Cash.Proof.aj ℝ q7 q55 q70)
                                                               let q86 := Cash.Proof.leaf ⟨0, 1, 0⟩ q56
                                                               let q87 := Cash.Proof.node q11 (Cash.Proof.node q86 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                               have q88 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                               have q89 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                               have q90 := Cash.L.assemble _ _ _ _ _ _ q40 q40 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q88 q89
                                                               have q91 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q11
                                                               have q92 := @Cash.Proof.cLeaf ℝ q7 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q93 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                               have q94 := @Cash.Proof.left1 ℝ _ q57 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                                 ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q57 q93 (@Cash.Proof.azr ℝ q7 q57)
                                                               have q95 := Cash.Proof.both _ _ _ _ _ _ _ q92 q94 (@Cash.Proof.azl ℝ q7 q57)
                                                               have q96 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q90 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q9) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q55) q65 q91 q95
                                                               have q97 := @Cash.L.weaken ℝ _ q9 1 3 rfl (Cash.L.refute _ _ q28)
                                                               have q98 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) q62 q97
                                                               have q99 := @Cash.Proof.cLeaf ℝ q7 q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q100 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                               have q101 := Cash.Proof.both _ _ _ _ _ _ _ q99 q100 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                               have q102 := Cash.Proof.both _ _ _ _ _ _ _ q35 q101 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                               have q104 := fun (q85 : Cash.L.D q87 3) => Cash.L.orClash _ _ _ _ q96 q98 (Cash.L.negD _ _ _ q102 q85)
                                                               have q105 := @Cash.L.unpackD ℝ q7 q87 Cash.Proof.Kind.eq (Cash.L.refute _ _ q104)
                                                               have q106 := @Cash.Proof.hpos ℝ q7 (⟨50000000, 0, 34657358⟩) rfl
                                                               have q107 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                               have q108 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               have q109 := Cash.L.log2Lower _ _ q40 (Cash.Proof.left0 _ _ _ _ _ q107 q108)
                                                               have q110 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q111 := Cash.Proof.both _ _ _ _ _ _ _ q107 q110 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                               have q112 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                               have q113 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q45 rfl
                                                               have q114 := Cash.Proof.mulL _ _ _ _ _ _ q112 q113 (@Cash.Proof.aj ℝ _ _ _)
                                                               have q115 := Cash.L.posScaleD _ _ _ 2 q106 q114 (Cash.L.negD _ _ 1 q111 (Cash.L.packD _ _ q109))
                                                               have q116 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
                                                                 (⟨50000000, 0, 34657358⟩) rfl
                                                               have q117 := Cash.Proof.both _ _ _ _ _ _ _ q20 q116 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                               have q118 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q117 q115)
                                                               have q119 := @Cash.Proof.hpos ℝ q7 (⟨18392150299632879, 0, 24999999⟩) rfl
                                                               have q120 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨18392150299632879, 0, 24999999⟩) (⟨0, 18392150299632879, 24999999⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                               have q121 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨18392150299632879, 0, 24999999⟩) (⟨1061370562, 0, 0⟩) q45 rfl
                                                               have q122 := Cash.Proof.mulL _ _ _ _ _ _ q120 q121 (@Cash.Proof.aj ℝ _ _ _)
                                                               have q123 := @Cash.Proof.ajs ℝ q7 q11 (Cash.Proof.leaf ⟨0, 18392150299632879, 24999999⟩ Cash.Proof.eps)
                                                               have q124 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1061370562, 0, 0⟩)
                                                                 (⟨1061370564, 0, 0⟩) rfl
                                                               have q125 := @Cash.Proof.aj ℝ q7 q86 (Cash.Proof.leaf ⟨1061370564, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               let q126 := Cash.Proof.node q86 (Cash.Proof.leaf ⟨1061370564, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               have q127 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 18392150299632879, 24999999⟩ Cash.Proof.eps) q11) q126
                                                               have q128 := Cash.Proof.both _ _ _ _ _ _ _ q123 (Cash.Proof.left1 _ _ _ _ _ q124 q125) q127
                                                               have q129 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q105 (Cash.Proof.hmul _ _ _ _ _ q118 q119 q122) q128
                                                               let q130 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)
                                                               have q131 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q132 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (log (rexp w))) q131
                                                               have q133 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 w) q132 (@Cash.Proof.aj ℝ q7 q130 q13)
                                                               have q134 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q133 (And.right (Cash.L.Rules.exp w))
                                                               let q135 := Cash.Proof.pre g 1 Cash.Proof.eps
                                                               have q136 := @Cash.Proof.cLeaf ℝ q7 q135 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q137 := Cash.Proof.both _ _ _ _ _ _ _ q20 q136 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                               have q138 := @Cash.Proof.cLeaf ℝ q7 q135 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q139 := Cash.Proof.both _ _ _ _ _ _ _ q17 q138 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                               have q140 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                 (@Cash.Proof.normOne ℝ _) q20) (@Cash.Proof.ajs ℝ _ _ _)) h
                                                               have q141 := Cash.L.negD _ _ 6 q137 (Cash.L.negD _ _ 5 q139 (Cash.L.packD _ _ q140))
                                                               have q142 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q135)) Cash.Proof.Kind.ge q141
                                                               have q143 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨12, 0, 0⟩) (⟨0, 12, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                               have q144 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (⟨12, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q135) rfl
                                                               let q145 := Cash.Proof.leaf ⟨12, 0, 0⟩ q135
                                                               have q146 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 12, 0⟩ Cash.Proof.eps) q145
                                                               have q147 := Cash.Proof.hmul _ _ _ _ _ q142 (@Cash.Proof.hpos ℝ q7 (⟨12, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q143 q144 q146)
                                                               have q148 := Cash.Proof.mLeaf _ _ _ (⟨12, 0, 0⟩) (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q135) rfl
                                                               have q149 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 12) (@Cash.Proof.normAtom ℝ q7 g) q148
                                                               have q150 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 w) q149 (@Cash.Proof.aj ℝ q7 q130 q145)
                                                               have q151 := @Cash.Proof.cLeaf ℝ q7 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               let q152 := Cash.Proof.leaf ⟨1, 0, 0⟩ q59
                                                               have q153 := @Cash.Proof.normNeg ℝ _ q58 q152 q60 (@Cash.Proof.normAtom ℝ q7 q58) q151
                                                               have q154 := @Cash.Proof.aj ℝ q7 q130 (Cash.Proof.node q145 q60)
                                                               have q155 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q145 q60) q154
                                                               have q156 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q150 q153 q155) (And.right (Cash.L.Rules.exp q4))
                                                               have q157 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre w 1 Cash.Proof.eps)
                                                               have q158 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q157 rfl
                                                               have q159 := Cash.Proof.mLeaf _ _ _ (⟨12, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 12, 0⟩) (@Cash.Proof.epsR ℝ q7 q135) rfl
                                                               have q160 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q59) (@Eq.refl Bool true)
                                                               let q161 := Cash.Proof.leaf ⟨0, 12, 0⟩ q135
                                                               let q162 := Cash.Proof.node q161 q152
                                                               have q163 := @Cash.Proof.mulL ℝ _ q145 q60 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q161 q152 q162 q159 q160 (@Cash.Proof.aj ℝ q7 q161 q152)
                                                               have q164 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) q162
                                                               have q165 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q156)) (Cash.Proof.mulL _ _ _ _ _ _ q158 q163 q164)
                                                               have q166 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q147 q165 (@Cash.Proof.both ℝ _ _ q145 _ q162 _ q152 _ (@Cash.Proof.aj ℝ _ _ _)
                                                                 (@Cash.Proof.right0 ℝ _ q161 q152 q145 _ q152 (@Cash.Proof.cLeaf ℝ _ q135 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q152)) (@Cash.Proof.aj ℝ _ _ q152))
                                                               have q167 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q134)) q166 (@Cash.Proof.both ℝ _ q130 q13 _ q152 _ _ _
                                                                 (@Cash.Proof.right1 ℝ _ _ _ q130 _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ q13 q152) (@Cash.Proof.aj ℝ _ _ _))
                                                               have q168 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨0, 18392150299632879, 24999999⟩) (⟨0, 12, 0⟩) (⟨0, 18392150599632879, 24999999⟩) rfl
                                                               have q169 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 18392150599632879, 24999999⟩ Cash.Proof.eps) q11
                                                               let q170 := Cash.Proof.node q13 q152
                                                               have q171 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 18392150599632879, 24999999⟩ Cash.Proof.eps) q11) (Cash.Proof.node q126 q170)
                                                               have q172 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q168 q169) (@Cash.Proof.aj ℝ q7 q126 q170) q171
                                                               have q173 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q129 q167 q172
                                                               have q174 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨18392150599632879, 0, 24999999⟩) (⟨0, 18392150599632879, 24999999⟩) rfl
                                                               have q175 := Cash.Proof.right0 _ _ _ _ _ q174 (@Cash.Proof.azl ℝ q7 q11)
                                                               have q176 := @Cash.Proof.cLeaf ℝ q7 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q177 := @Cash.Proof.right1 ℝ _ q13 q152 q60 Cash.Proof.z q13 q176 (@Cash.Proof.azr ℝ q7 q13)
                                                               have q178 := @Cash.Proof.cLeaf ℝ q7 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q179 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1061370564, 0⟩) (⟨1061370564, 0, 0⟩) rfl
                                                               have q180 := Cash.Proof.both _ _ _ _ _ _ _ q178 q179 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                               have q181 := Cash.Proof.both _ _ _ _ _ _ _ q180 q177 (@Cash.Proof.azl ℝ q7 q13)
                                                               have q182 := Cash.Proof.both _ _ _ _ _ _ _ q175 q181 (@Cash.Proof.aj ℝ q7 q11 q13)
                                                               have q185 := fun (q1 : ¬4 * HR.rad K ≤ q5) => have q72 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q71 (Cash.Proof.negLE _ _ _ q1) :); have q77 := (Cash.L.posScaleD _ _ _ 1
                                                                 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 3⟩) rfl) q76 (Cash.L.packD _ _ q72) :); have q80 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) q79 q77 :);
                                                                 have q82 := (fun (q54 : Cash.L.D q61 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q55) (@Cash.L.linkGiven ℝ _ _ q5 _ _
                                                                 (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normAtom ℝ _ q58)) (@Cash.Proof.left1 ℝ _ q55 _ _ _ q55 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q55))
                                                                 (@Cash.Proof.left1 ℝ _ q57 q60 _ _ q57 (@Cash.Proof.cLeaf ℝ _ q59 _ _ rfl) (@Cash.Proof.azr ℝ _ q57)) _ 1 _ _ q63 (Cash.L.packD _ _ q64) q80 q54 rfl :);
                                                                 have q83 := (@Cash.L.unpackD ℝ q7 q61 Cash.Proof.Kind.gt (Cash.L.refute _ _ q82) :); have q84 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _
                                                                 (Cash.Proof.hmul _ _ _ _ _ q49 q50 q53) q83 (@Cash.Proof.left1 ℝ _ _ _ q61 _ _ (@Cash.Proof.right0 ℝ _ q57 q60 _ _ _ (@Cash.Proof.ajs ℝ _ _ q57) (@Cash.Proof.aj ℝ _ _ q60))
                                                                 (@Cash.Proof.aj ℝ _ _ _)) :); have q183 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q84 q173 q182 :);
                                                                 have q184 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q38 q183 (@Cash.Proof.both ℝ _ _ _ q11 q13 _ _ _ q92 q131 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :);
                                                                 (Cash.Proof.hfalse q184 :)
                                                               exact Classical.byContradiction q185))) c⟩
  have z : t.L * (4 * exp (-(8*g))) ≤ t.m * exp (-g)/10 := by (set_option backward.isDefEq.respectTransparency false in
                                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                               have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                                               let q4 := rexp (-(8 * g))
                                                               let q5 : ℝ := Nat.cast t.m
                                                               let q6 := rexp (-g)
                                                               have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                               let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                               have q9 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
                                                               have q10 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                               have q11 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                               have q12 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q11 rfl
                                                               have q13 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                               have q14 := Cash.Proof.mLeaf _ _ _ (⟨193494, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193494, 0, 0⟩) q13 rfl
                                                               have q15 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 0⟩) (⟨83333, 0, 0⟩) rfl
                                                               have q16 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨193494, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               have q17 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.hpos ℝ q8 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q12 q14 (Cash.Proof.left1 _ _ _ _ _ q15 q16)
                                                                 (@Eq.refl Bool true)
                                                               have q18 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                               have q19 := Cash.Proof.mLeaf _ _ _ (⟨193494, 0, 0⟩) (⟨1, 0, 193493⟩) (⟨1, 0, 0⟩) q18 rfl
                                                               have q20 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                               have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 0⟩) (⟨1, 0, 193493⟩) (⟨0, 83333, 193493⟩) q20 rfl
                                                               have q22 := Cash.Proof.mulL _ _ _ _ _ _ q19 q21 (@Cash.Proof.aj ℝ _ _ _)
                                                               have q23 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 193493⟩) rfl) q22 (Cash.L.packD _ _ q17)
                                                               have q24 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                 (Cash.Proof.leaf ⟨0, 83333, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q23
                                                               have q25 := @Cash.Proof.hpos ℝ q8 (⟨100000000, 0, 69314718⟩) rfl
                                                               have q26 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q27 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                               have q28 := Cash.L.log2Upper _ _ q10 (Cash.Proof.left1 _ _ _ _ _ q26 q27)
                                                               have q29 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                               have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q18 rfl
                                                               have q31 := Cash.Proof.mulL _ _ _ _ _ _ q29 q30 (@Cash.Proof.aj ℝ _ _ _)
                                                               have q32 := Cash.L.posScaleD _ _ _ 1 q25 q31 (Cash.L.packD _ _ q28)
                                                               have q33 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q32
                                                               have q34 := @Cash.Proof.hpos ℝ q8 (⟨378047751841720556027, 0, 4837349999999⟩) rfl
                                                               have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨378047751841720556027, 0, 4837349999999⟩) (⟨378047751841720556027, 0, 4837349999999⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                               have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨378047751841720556027, 0, 4837349999999⟩) (⟨0, 10908152187466, 96746⟩) q18 rfl
                                                               have q37 := Cash.Proof.mulL _ _ _ _ _ _ q35 q36 (@Cash.Proof.aj ℝ _ _ _)
                                                               let q39 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                                               let q40 := Cash.Proof.leaf ⟨2, 0, 0⟩ q39
                                                               let q41 := Cash.Proof.pre (Cash.L.Lg q40) 1 Cash.Proof.eps
                                                               let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
                                                               let q43 : ℝ := Cash.Proof.pre (Nat.cast t.L) 1 Cash.Proof.eps
                                                               let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                                                               let q45 := Cash.Proof.pre (Cash.L.Lg q44) 1 Cash.Proof.eps
                                                               let q46 := Cash.Proof.leaf ⟨0, 1, 0⟩ q45
                                                               let q47 := Cash.Proof.node q42 q46
                                                               let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
                                                               have q51 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q52 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q50 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q50 q51 (@Cash.Proof.azl ℝ q8 q50)
                                                               have q53 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 0⟩) rfl)
                                                               have q54 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q55 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q8) q54
                                                               have q56 := @Cash.Proof.ajs ℝ q8 q50 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                               have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q5) q55 q56
                                                               have q58 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q57 (And.left (mL t))
                                                               have q59 := @Cash.Proof.cLeaf ℝ q8 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q60 := Cash.Proof.both _ _ _ _ _ _ _ q51 q59 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                               have q61 := @Cash.Proof.cLeaf ℝ q8 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q62 := Cash.Proof.both _ _ _ _ _ _ _ q54 q61 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                               have q63 := Cash.L.negD _ _ 6 q62 (Cash.L.negD _ _ 5 q60 (Cash.L.packD _ _ q58))
                                                               let q64 := Cash.Proof.pre (Cash.L.Lg q50) 1 Cash.Proof.eps
                                                               let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ q64
                                                               have q67 := fun (q49 : Cash.L.D q50 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q50) (@Cash.L.linkOne ℝ q8 Cash.L.Rules.realLaw) q52
                                                                 (@Cash.Proof.azr ℝ q8 q65) _ 1 5 _ q49 q53 q63 (@Cash.L.topD ℝ q8 q65) (@Eq.refl Bool true)
                                                               have q68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q5 q44 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ q5 q50 _
                                                                 (@Cash.Proof.normAtom ℝ q8 q5) q59) (@Cash.Proof.aj ℝ _ q44 _)) (And.left (And.right (mL t)))
                                                               have q69 := @Cash.Proof.left1 ℝ _ q44 (Cash.Proof.leaf ⟨0, 1, 0⟩ q39) q50 Cash.Proof.z q44 q61 (@Cash.Proof.azr ℝ q8 q44)
                                                               have q70 := @Cash.Proof.cLeaf ℝ q8 q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               let q71 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
                                                               have q72 := Cash.Proof.left0 _ _ _ _ _ q70 (@Cash.Proof.azl ℝ q8 q71)
                                                               have q73 := @Cash.Proof.cLeaf ℝ q8 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q74 := @Cash.Proof.cLeaf ℝ q8 q45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q75 := @Cash.Proof.both ℝ _ q65 q46 (Cash.Proof.leaf ⟨0, 1, 0⟩ q64) q71 Cash.Proof.z Cash.Proof.z Cash.Proof.z q73 q74 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                               have q76 := Cash.L.negD _ _ _ q75 (@Cash.L.topD ℝ q8 (Cash.Proof.node q65 q46))
                                                               have q78 := fun (q48 : Cash.L.D q44 (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q44)
                                                                 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q50) q69 q72 _ _ 5 7 q48 (Cash.L.refute _ _ q67) (Cash.L.packD _ _ q68) q76 (@Eq.refl Bool true)
                                                               have q79 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q39) rfl
                                                               have q80 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 2) (@Cash.Proof.normAtom ℝ q8 q5) q79
                                                               have q81 := @Cash.Proof.cLeaf ℝ q8 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q82 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (Nat.cast t.L)) q81
                                                               have q83 := @Cash.Proof.ajs ℝ q8 q40 (Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
                                                               have q84 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q80 q82 q83) (And.right (And.right (mL t)))
                                                               have q85 := @Cash.Proof.cLeaf ℝ q8 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q86 := @Cash.Proof.cLeaf ℝ q8 q39 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                               have q87 := Cash.Proof.both _ _ _ _ _ _ _ q85 q86 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                               have q88 := @Cash.Proof.cLeaf ℝ q8 q39 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                               have q89 := Cash.Proof.both _ _ _ _ _ _ _ q81 q88 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                               have q90 := Cash.L.negD _ _ 6 q89 (Cash.L.negD _ _ 5 q87 (Cash.L.packD _ _ q84))
                                                               have q91 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q43) q40 q44 Cash.Proof.z q40 q85 (@Cash.Proof.azl ℝ q8 q40)
                                                               have q92 := @Cash.Proof.left1 ℝ _ q42 q46 q71 Cash.Proof.z q42 q74 (@Cash.Proof.azr ℝ q8 q42)
                                                               have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q39) rfl
                                                               have q94 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q93 (@Cash.L.topD ℝ q8 q50)
                                                               have q96 := fun (q38 : Cash.L.D q47 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q40)
                                                                 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q44) q91 q92 _ _ 5 _ q94 (Cash.L.refute _ _ q78) q90 q38 (@Eq.refl Bool true)
                                                               have q97 := @Cash.L.unpackD ℝ q8 q47 Cash.Proof.Kind.ge (Cash.L.refute _ _ q96)
                                                               have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 193493⟩) (⟨83333, 0, 193493⟩) (@Cash.Proof.epsR ℝ q8 q41) rfl
                                                               have q99 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨83333, 0, 193493⟩) (⟨0, 83333, 193493⟩) (@Cash.Proof.epsR ℝ q8 q45) (@Eq.refl Bool true)
                                                               let q100 := Cash.Proof.leaf ⟨83333, 0, 193493⟩ q41
                                                               let q101 := Cash.Proof.leaf ⟨0, 83333, 193493⟩ q45
                                                               have q102 := Cash.Proof.mulL _ _ _ _ _ _ q98 q99 (@Cash.Proof.aj ℝ q8 q100 q101)
                                                               have q103 := Cash.Proof.hmul _ _ _ _ _ q97 (@Cash.Proof.hpos ℝ q8 (⟨83333, 0, 193493⟩) rfl) q102
                                                               have q104 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q33 q34 q37) q103 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                                 (@Cash.Proof.aj ℝ _ _ _))
                                                               let q105 := Cash.Proof.pre g 1 Cash.Proof.eps
                                                               have q106 := @Cash.Proof.cLeaf ℝ q8 q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q107 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 g) q106
                                                               let q108 := Cash.Proof.pre (log q6) 1 Cash.Proof.eps
                                                               have q109 := @Cash.Proof.cLeaf ℝ q8 q108 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q110 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log q6)) q109
                                                               have q111 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q105) (Cash.Proof.leaf ⟨0, 1, 0⟩ q108)
                                                               have q112 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q107 q110 q111) (And.right (Cash.L.Rules.exp (-g)))
                                                               have q113 := @Cash.Proof.cLeaf ℝ q8 q108 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q114 := @Cash.Proof.cLeaf ℝ q8 q105 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q115 := Cash.Proof.both _ _ _ _ _ _ _ q113 q114 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                               let q116 := Cash.Proof.leaf ⟨1, 0, 0⟩ q108
                                                               have q117 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q116 (Cash.Proof.leaf ⟨1, 0, 0⟩ q105)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q115 (Cash.L.packD _ _ q112))
                                                               have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 193493⟩) (⟨83333, 0, 193493⟩) (@Cash.Proof.epsR ℝ q8 q108) rfl
                                                               have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 193493⟩) (⟨83333, 0, 193493⟩) (@Cash.Proof.epsR ℝ q8 q105) rfl
                                                               have q120 := Cash.Proof.mulL _ _ _ _ _ _ q118 q119 (@Cash.Proof.aj ℝ _ _ _)
                                                               let q122 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                                               let q123 := Cash.Proof.leaf ⟨4, 0, 0⟩ q122
                                                               let q124 := Cash.Proof.pre (Cash.L.Lg q123) 1 Cash.Proof.eps
                                                               let q125 := Cash.Proof.leaf ⟨1, 0, 0⟩ q124
                                                               let q126 := Cash.Proof.pre (log q4) 1 Cash.Proof.eps
                                                               let q127 := Cash.Proof.leaf ⟨0, 1, 0⟩ q126
                                                               let q128 := Cash.Proof.node q125 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q127)
                                                               have q129 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q122) (@Eq.refl Bool true)
                                                               have q130 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                               have q131 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                               have q132 := Cash.L.assemble _ _ _ _ _ _ q10 q10 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q130 q131
                                                               have q133 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q4) (@Cash.Proof.normAtom ℝ q8 (log q4))
                                                               let q134 := Cash.Proof.leaf ⟨1, 0, 0⟩ q126
                                                               have q135 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q134
                                                               have q136 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                               have q137 := @Cash.Proof.cLeaf ℝ q8 q126 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q138 := Cash.Proof.both _ _ _ _ _ _ _ q136 q137 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                               have q139 := Cash.Proof.left1 _ _ _ _ _ q138 (@Cash.Proof.azr ℝ q8 q125)
                                                               have q140 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q132 q133 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q123) q129 q135 q139
                                                               have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q122) (@Eq.refl Bool true)
                                                               have q142 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q4) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                 (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-(8 * g))))
                                                               have q143 := @Cash.L.posScaleD ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q122) q123 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) 3 (@Cash.Proof.hpos ℝ q8 (⟨4, 0, 0⟩) rfl) q141
                                                                 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q142))
                                                               have q144 := fun (q121 : Cash.L.D q128 3) => Cash.L.orClash _ _ _ _ q140 q143 q121
                                                               have q145 := @Cash.L.unpackD ℝ q8 q128 Cash.Proof.Kind.eq (Cash.L.refute _ _ q144)
                                                               have q146 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 83333, 193493⟩) (⟨0, 83333, 193493⟩) (@Cash.Proof.epsR ℝ q8 q124) rfl
                                                               have q147 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 83333, 193493⟩) (⟨83333, 0, 96746⟩) q18 rfl
                                                               have q148 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 83333, 193493⟩) (⟨83333, 0, 193493⟩) (@Cash.Proof.epsR ℝ q8 q126) rfl
                                                               have q149 := Cash.Proof.mulL _ _ _ _ _ _ q147 q148 (@Cash.Proof.aj ℝ _ _ _)
                                                               let q150 := Cash.Proof.leaf ⟨0, 83333, 193493⟩ q124
                                                               let q151 := Cash.Proof.leaf ⟨83333, 0, 193493⟩ q126
                                                               have q152 := @Cash.Proof.aj ℝ q8 q150 (Cash.Proof.node (Cash.Proof.leaf ⟨83333, 0, 96746⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q151)
                                                               have q153 := Cash.Proof.heqMul _ _ _ q145 (Cash.Proof.mulL _ _ _ _ _ _ q146 q149 q152)
                                                               let q155 := Cash.Proof.pre q5 1 (Cash.Proof.pre q6 1 Cash.Proof.eps)
                                                               let q156 := Cash.Proof.leaf ⟨1, 0, 9⟩ q155
                                                               let q157 := Cash.Proof.pre (Cash.L.Lg q156) 1 Cash.Proof.eps
                                                               let q158 := Cash.Proof.leaf ⟨1, 0, 0⟩ q157
                                                               let q159 := Cash.Proof.leaf ⟨1, 0, 0⟩ q155
                                                               let q160 := Cash.Proof.pre (Cash.L.Lg q159) 1 Cash.Proof.eps
                                                               let q161 := Cash.Proof.leaf ⟨0, 1, 0⟩ q160
                                                               let q162 := Cash.Proof.node q158 (Cash.Proof.node q161 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
                                                               have q163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (@Cash.Proof.epsR ℝ q8 q155) rfl
                                                               have q164 := @Cash.Proof.cLeaf ℝ q8 q160 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q165 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q166 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q167 := Cash.Proof.both _ _ _ _ _ _ _ q165 q166 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                               have q168 := Cash.Proof.both _ _ _ _ _ _ _ q164 q167 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                               have q169 := Cash.Proof.left1 _ _ _ _ _ q168 (@Cash.Proof.azr ℝ q8 q158)
                                                               have q170 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                               have q171 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                               have q172 := Cash.L.assemble _ _ _ _ _ _ q10 q9 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨5, 0, 0⟩) rfl) q171 (@Cash.Proof.aj ℝ _ _ _)
                                                               have q173 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q174 := Cash.Proof.both _ _ _ _ _ _ _ q26 q173 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                               have q175 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q8 Cash.L.Rules.realLaw) q172 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 9⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨10, 0, 0⟩) rfl) q170 q174
                                                               have q176 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q160) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                               have q177 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q159) q175 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q156) q163 q176 q169
                                                               have q179 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre q6 1 Cash.Proof.eps)
                                                               have q180 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q5 _ _ _ 1 q179) rfl
                                                               have q181 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                 (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-g)))
                                                               have q183 := fun (q178 : Cash.L.D q159 6) => Cash.L.Product.conflict _ _ _ q180 _ 1 _ (Cash.L.refute _ _ q67) (Cash.L.packD _ _ q181) q178 rfl
                                                               have q184 := @Cash.L.weaken ℝ _ q159 1 3 rfl (Cash.L.refute _ _ q183)
                                                               have q185 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 9⟩) rfl) q163 q184
                                                               have q186 := fun (q154 : Cash.L.D q162 3) => Cash.L.orClash _ _ _ _ q177 q185 q154
                                                               have q187 := @Cash.L.unpackD ℝ q8 q162 Cash.Proof.Kind.eq (Cash.L.refute _ _ q186)
                                                               have q188 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 193493⟩) (⟨83333, 0, 193493⟩) (@Cash.Proof.epsR ℝ q8 q157) rfl
                                                               have q189 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨83333, 0, 193493⟩) (⟨0, 83333, 193493⟩) (@Cash.Proof.epsR ℝ q8 q160) (@Eq.refl Bool true)
                                                               have q190 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 193493⟩) (⟨83333, 0, 193493⟩) q18 rfl
                                                               have q191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 193493⟩) (⟨83333, 0, 193493⟩) q20 rfl
                                                               have q192 := Cash.Proof.mulL _ _ _ _ _ _ q190 q191 (@Cash.Proof.aj ℝ _ _ _)
                                                               let q193 := Cash.Proof.leaf ⟨0, 83333, 193493⟩ q160
                                                               have q194 := @Cash.Proof.aj ℝ q8 q193 (Cash.Proof.node (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                               let q195 := Cash.Proof.leaf ⟨83333, 0, 193493⟩ q157
                                                               have q196 := @Cash.Proof.aj ℝ q8 q195 (Cash.Proof.node q193 (Cash.Proof.node (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
                                                               have q197 := Cash.Proof.mulL _ _ _ _ _ _ q188 (Cash.Proof.mulL _ _ _ _ _ _ q189 q192 q194) q196
                                                               have q198 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨83333, 0, 96746⟩) (⟨83333, 0, 193493⟩)
                                                                 (⟨83333, 0, 64497⟩) rfl
                                                               have q199 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨83333, 0, 64497⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                                 ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               have q200 := @Cash.Proof.aj ℝ q8 q193 (Cash.Proof.node (Cash.Proof.leaf ⟨83333, 0, 64497⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                               have q201 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q198 q199) q200
                                                               let q202 := Cash.Proof.node q193 (Cash.Proof.node (Cash.Proof.leaf ⟨83333, 0, 64497⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                 (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                               have q203 := Cash.Proof.left0 _ _ _ _ _ q201 (@Cash.Proof.aj ℝ q8 q202 q151)
                                                               let q204 := Cash.Proof.node q150 q195
                                                               have q205 := @Cash.Proof.aj ℝ q8 q204 (Cash.Proof.node q202 q151)
                                                               have q206 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q150 q195) q203 q205
                                                               have q207 := Cash.Proof.hadd _ _ _ _ _ q153 (Cash.Proof.heqMul _ _ _ q187 q197) q206
                                                               have q208 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q117 q120) q207 (@Cash.Proof.both ℝ _ _ _ q204 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q204)
                                                                 (@Cash.Proof.right1 ℝ _ q202 q151 _ _ _ (@Cash.Proof.ajs ℝ _ _ q151) (@Cash.Proof.aj ℝ _ q202 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                               have q209 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 10908152187466, 96746⟩) (⟨83333, 0, 64497⟩)
                                                                 (⟨0, 1283312007349, 11381⟩) rfl
                                                               have q210 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1283312007349, 11381⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                 (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               have q211 := @Cash.Proof.aj ℝ q8 q193 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1283312007349, 11381⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                               have q212 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q209 q210) q211
                                                               have q213 := @Cash.Proof.ajs ℝ q8 q101 (Cash.Proof.leaf ⟨83333, 0, 193493⟩ q105)
                                                               let q214 := Cash.Proof.node q100 q151
                                                               let q215 := Cash.Proof.node (Cash.Proof.leaf ⟨83333, 0, 193493⟩ q105) q101
                                                               have q216 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q100 q151) q213 (@Cash.Proof.aj ℝ q8 q214 q215)
                                                               let q217 := Cash.Proof.node q193 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1283312007349, 11381⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                               let q218 := Cash.Proof.node q214 q215
                                                               have q219 := Cash.Proof.both _ _ _ _ _ _ _ q212 q216 (@Cash.Proof.aj ℝ q8 q217 q218)
                                                               let q220 := Cash.Proof.node (Cash.Proof.leaf ⟨83333, 0, 193493⟩ q108) q204
                                                               have q221 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨378047751841720556027, 0, 4837349999999⟩ Cash.Proof.eps) q220
                                                               have q222 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨378047751841720556027, 0, 4837349999999⟩ Cash.Proof.eps) q220) (Cash.Proof.node q217 q218)
                                                               have q223 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q104 q208 (Cash.Proof.both _ _ _ _ _ _ _ q221 q219 q222)
                                                               let q225 := Cash.Proof.node (Cash.Proof.node q65 q116) q161
                                                               have q227 := fun (q224 : Cash.L.D q225 3) => Cash.L.orClash _ _ _ _ (@Cash.L.prodLinked ℝ _ _ q50 _ q159 q65 q116 _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q50)
                                                                 (@Cash.L.linkGiven ℝ _ _ q6 _ q116 (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normAtom ℝ q8 (log q6))) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q159) q180
                                                                 (@Cash.Proof.aj ℝ _ q65 q116) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ q65 q116 _ _ _ q70 q113 (@Cash.Proof.azl ℝ q8 Cash.Proof.z))
                                                                 (@Cash.Proof.azl ℝ _ _))) q184 (@Cash.L.negD ℝ _ q225 _ 3 (@Cash.Proof.both ℝ _ _ q161 _ _ _ _ _ (@Cash.Proof.both ℝ _ q65 q116 _ _ _ _ _ q73 q109
                                                                 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) q164 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) q224)
                                                               have q228 := @Cash.L.unpackD ℝ q8 q225 Cash.Proof.Kind.eq (Cash.L.refute _ _ q227)
                                                               have q229 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 83333, 193493⟩) (⟨83333, 0, 193493⟩) (@Cash.Proof.epsR ℝ q8 q160) rfl
                                                               have q230 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 83333, 193493⟩) (⟨0, 83333, 193493⟩) (@Cash.Proof.epsR ℝ q8 q64) (@Eq.refl Bool true)
                                                               have q231 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 83333, 193493⟩) (⟨0, 83333, 193493⟩) (@Cash.Proof.epsR ℝ q8 q108) rfl
                                                               let q232 := Cash.Proof.leaf ⟨0, 83333, 193493⟩ q64
                                                               let q233 := Cash.Proof.leaf ⟨0, 83333, 193493⟩ q108
                                                               have q234 := Cash.Proof.mulL _ _ _ _ _ _ q230 q231 (@Cash.Proof.aj ℝ q8 q232 q233)
                                                               let q235 := Cash.Proof.leaf ⟨83333, 0, 193493⟩ q160
                                                               have q236 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q232 q233) q235
                                                               have q237 := Cash.Proof.heqMul _ _ _ q228 (Cash.Proof.mulL _ _ _ _ _ _ q234 q229 q236)
                                                               have q238 := @Cash.Proof.hpos ℝ q8 (⟨50000000, 0, 34657358⟩) rfl
                                                               have q239 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                               have q240 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               have q241 := Cash.L.log2Lower _ _ q10 (Cash.Proof.left0 _ _ _ _ _ q239 q240)
                                                               have q242 := Cash.Proof.both _ _ _ _ _ _ _ q239 q165 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                               have q243 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                               have q244 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q18 rfl
                                                               have q245 := Cash.Proof.mulL _ _ _ _ _ _ q243 q244 (@Cash.Proof.aj ℝ _ _ _)
                                                               have q246 := Cash.L.posScaleD _ _ _ 2 q238 q245 (Cash.L.negD _ _ 1 q242 (Cash.L.packD _ _ q241))
                                                               have q247 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
                                                                 (⟨50000000, 0, 34657358⟩) rfl
                                                               have q248 := Cash.Proof.both _ _ _ _ _ _ _ q54 q247 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                               have q249 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q248 q246)
                                                               have q250 := @Cash.Proof.hpos ℝ q8 (⟨126015912419481852009, 0, 1612449999999⟩) rfl
                                                               have q251 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨126015912419481852009, 0, 1612449999999⟩) (⟨0, 126015912419481852009, 1612449999999⟩)
                                                                 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                               have q252 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨126015912419481852009, 0, 1612449999999⟩) (⟨3636050641351, 0, 32248⟩) q18 rfl
                                                               have q253 := Cash.Proof.mulL _ _ _ _ _ _ q251 q252 (@Cash.Proof.aj ℝ _ _ _)
                                                               let q255 := Cash.Proof.pre (Nat.cast t.L) 1 q122
                                                               let q256 := Cash.Proof.leaf ⟨4, 0, 0⟩ q255
                                                               let q257 := Cash.Proof.pre (Cash.L.Lg q256) 1 Cash.Proof.eps
                                                               let q258 := Cash.Proof.leaf ⟨1, 0, 0⟩ q257
                                                               let q259 := Cash.Proof.node q258 (Cash.Proof.leaf ⟨0, 1, 0⟩ q157)
                                                               have q260 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 9⟩) rfl) q163 (Cash.L.refute _ _ q183)
                                                               have q261 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                               have q262 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q8 10) q261
                                                               have q263 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normMul ℝ _ q5 q6 q50 _ q159 (@Cash.Proof.normAtom ℝ q8 q5) (@Cash.Proof.normAtom ℝ _ q6) q180) q262 q163
                                                               have q264 := @Eq.trans ℝ (q5 * q6 / 10) (q5 * q6 * 10⁻¹) q156 (@Cash.Rules.div_rule ℝ q8 (q5 * q6) 10) q263
                                                               have q265 := @Cash.Proof.cLeaf ℝ q8 q155 (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) rfl
                                                               have q266 := Cash.Proof.preL (Nat.cast t.L) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q122)
                                                               have q267 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q266 (@Eq.refl Bool true)
                                                               have q268 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 4) (@Cash.Proof.normAtom ℝ q8 q4) q129
                                                               have q269 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Nat.cast t.L)) q268 q267
                                                               have q270 := @Cash.Proof.ajs ℝ q8 q256 (Cash.Proof.leaf ⟨0, 1, 9⟩ q155)
                                                               have q271 := Cash.Proof.normSub _ _ _ _ _ q269 (Cash.Proof.normNeg _ _ _ q264 q265) q270
                                                               have q273 := @Cash.Proof.cLeaf ℝ q8 q155 (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
                                                               have q274 := @Cash.Proof.cLeaf ℝ q8 q255 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                               have q275 := Cash.Proof.both _ _ _ _ _ _ _ q273 q274 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                               have q276 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q155) rfl
                                                               have q277 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨10, 0, 0⟩) (⟨0, 40, 0⟩) (@Cash.Proof.epsR ℝ q8 q255) rfl
                                                               have q278 := Cash.Proof.mulL _ _ _ _ _ _ q276 q277 (@Cash.Proof.aj ℝ _ q159 _)
                                                               have q280 := @Cash.Proof.cLeaf ℝ q8 q155 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q281 := @Cash.Proof.cLeaf ℝ q8 q255 (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                                                               have q282 := Cash.Proof.both _ _ _ _ _ _ _ q280 q281 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                               have q283 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q8 q155) rfl
                                                               have q284 := Cash.Proof.mLeaf _ _ _ (⟨40, 0, 0⟩) (⟨1, 0, 9⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q255) rfl
                                                               have q285 := Cash.Proof.mulL _ _ _ _ _ _ q283 q284 (@Cash.Proof.aj ℝ _ _ q256)
                                                               have q287 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 9⟩ q155) q256 q156 Cash.Proof.z q256 q273 (@Cash.Proof.azl ℝ q8 q256)
                                                               have q288 := @Cash.Proof.cLeaf ℝ q8 q157 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q289 := Cash.Proof.left1 _ _ _ _ _ q288 (@Cash.Proof.azr ℝ q8 q258)
                                                               have q290 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q255) rfl
                                                               have q291 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨4, 0, 0⟩) rfl) q290 (@Cash.L.topD ℝ _ _)
                                                               have q295 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 193493⟩) (⟨83333, 0, 193493⟩) (@Cash.Proof.epsR ℝ q8 q257) (@Eq.refl Bool true)
                                                               have q296 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨83333, 0, 193493⟩) (⟨0, 83333, 193493⟩) (@Cash.Proof.epsR ℝ q8 q157) rfl
                                                               let q297 := Cash.Proof.leaf ⟨0, 83333, 193493⟩ q157
                                                               have q298 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨83333, 0, 193493⟩ q257) q297
                                                               let q303 := Cash.Proof.node q65 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                 (Cash.Proof.leaf ⟨0, 1, 0⟩ q41))
                                                               have q304 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q10 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q50) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q40) q79
                                                                 (@Cash.Proof.ajs ℝ _ _ q65) (@Cash.Proof.both ℝ _ _ _ q65 _ _ q42 q42 q70 (@Cash.Proof.left0 ℝ _ _ q42 _ _ q42 q26 (@Cash.Proof.azl ℝ _ q42)) (@Cash.Proof.azl ℝ _ q42))
                                                               have q305 := @Cash.L.weaken ℝ _ q50 1 3 rfl (Cash.L.refute _ _ q67)
                                                               have q306 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q93 q305
                                                               have q307 := @Cash.Proof.cLeaf ℝ q8 q41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q308 := Cash.Proof.both _ _ _ _ _ _ _ q165 q307 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                               have q309 := Cash.Proof.both _ _ _ _ _ _ _ q73 q308 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                               have q311 := fun (q302 : Cash.L.D q303 3) => Cash.L.orClash _ _ _ _ q304 q306 (Cash.L.negD _ _ _ q309 q302)
                                                               have q312 := @Cash.L.unpackD ℝ q8 q303 Cash.Proof.Kind.eq (Cash.L.refute _ _ q311)
                                                               have q313 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 193493⟩) (⟨83333, 0, 193493⟩) (@Cash.Proof.epsR ℝ q8 q64) rfl
                                                               have q314 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨83333, 0, 193493⟩) (⟨0, 83333, 193493⟩) (@Cash.Proof.epsR ℝ q8 q41) rfl
                                                               have q315 := Cash.Proof.mulL _ _ _ _ _ _ q190 q314 (@Cash.Proof.aj ℝ _ _ _)
                                                               let q316 := Cash.Proof.leaf ⟨83333, 0, 193493⟩ q64
                                                               let q317 := Cash.Proof.leaf ⟨0, 83333, 193493⟩ q41
                                                               have q318 := @Cash.Proof.aj ℝ q8 q316 (Cash.Proof.node (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q317)
                                                               have q319 := Cash.Proof.heqMul _ _ _ q312 (Cash.Proof.mulL _ _ _ _ _ _ q313 q315 q318)
                                                               have q320 := @Cash.Proof.cLeaf ℝ q8 q105 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                                               have q321 := Cash.Proof.both _ _ _ _ _ _ _ q137 q320 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                               have q322 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q105) rfl
                                                               have q323 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 8) (@Cash.Proof.normAtom ℝ q8 g) q322
                                                               have q324 := @Cash.Proof.cLeaf ℝ q8 q105 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                                               have q325 := @Cash.Proof.cLeaf ℝ q8 q126 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q326 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log q4)) q325
                                                               have q327 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨0, 8, 0⟩ q105) q127
                                                               have q328 := @Cash.Proof.normSub ℝ _ (-(8 * g)) (log q4) (Cash.Proof.leaf ⟨0, 8, 0⟩ q105) q127 (Cash.Proof.node q127 (Cash.Proof.leaf ⟨0, 8, 0⟩ q105))
                                                                 (Cash.Proof.normNeg _ _ _ q323 q324) q326 q327
                                                               have q329 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q328 (And.right (Cash.L.Rules.exp (-(8 * g))))
                                                               have q330 := @Cash.L.negD ℝ _ (Cash.Proof.node q127 (Cash.Proof.leaf ⟨0, 8, 0⟩ q105)) (Cash.Proof.node q134 (Cash.Proof.leaf ⟨8, 0, 0⟩ q105)) 4 q321 (Cash.L.packD _ _ q329)
                                                               have q331 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q134 (Cash.Proof.leaf ⟨8, 0, 0⟩ q105)) Cash.Proof.Kind.eq q330
                                                               have q332 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 83333, 193493⟩) (⟨0, 83333, 193493⟩) (@Cash.Proof.epsR ℝ q8 q126) rfl
                                                               have q333 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨0, 83333, 193493⟩) (⟨0, 333332, 96746⟩) (@Cash.Proof.epsR ℝ q8 q105) rfl
                                                               have q334 := Cash.Proof.mulL _ _ _ _ _ _ q332 q333 (@Cash.Proof.aj ℝ _ _ _)
                                                               let q335 := Cash.Proof.leaf ⟨0, 83333, 193493⟩ q126
                                                               let q336 := Cash.Proof.node q317 q335
                                                               have q337 := @Cash.Proof.aj ℝ q8 q336 (Cash.Proof.leaf ⟨0, 333332, 96746⟩ q105)
                                                               have q338 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q317 q335) q337
                                                               let q339 := Cash.Proof.node q336 (Cash.Proof.leaf ⟨0, 333332, 96746⟩ q105)
                                                               have q340 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q339
                                                               have q341 := @Cash.Proof.aj ℝ q8 q316 (Cash.Proof.node (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q339)
                                                               have q342 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q338 q340) q341
                                                               have q343 := Cash.Proof.hadd _ _ _ _ _ q319 (Cash.Proof.heqMul _ _ _ q331 q334) q342
                                                               have q344 := Cash.Proof.both _ _ _ _ _ _ _ q54 q114 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                               have q345 := Cash.Proof.both _ _ _ _ _ _ _ q51 q106 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                               have q346 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ q8 g) q55 (@Cash.Proof.ajs ℝ _ _ _)) h
                                                               have q347 := Cash.L.negD _ _ 6 q344 (Cash.L.negD _ _ 5 q345 (Cash.L.packD _ _ q346))
                                                               have q348 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q105)) Cash.Proof.Kind.ge q347
                                                               have q349 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨83333, 0, 27641⟩) (⟨0, 83333, 27641⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                               have q350 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 27641⟩) (⟨83333, 0, 27641⟩) (@Cash.Proof.epsR ℝ q8 q105) rfl
                                                               have q351 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 83333, 27641⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨83333, 0, 27641⟩ q105)
                                                               have q352 := Cash.Proof.hmul _ _ _ _ _ q348 (@Cash.Proof.hpos ℝ q8 (⟨83333, 0, 27641⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q349 q350 q351)
                                                               let q354 := Cash.Proof.node (Cash.Proof.node q258 (Cash.Proof.leaf ⟨0, 1, 0⟩ q124)) q46
                                                               have q355 := @Cash.Proof.cLeaf ℝ q8 q124 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q356 := Cash.Proof.left1 _ _ _ _ _ q355 (@Cash.Proof.azr ℝ q8 q258)
                                                               have q357 := Cash.Proof.both _ _ _ _ _ _ _ q356 q74 (@Cash.Proof.azr ℝ q8 q258)
                                                               have q358 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q44) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q123)
                                                                 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q256) q267 (@Cash.Proof.ajs ℝ q8 q71 q125) q357
                                                               let q360 := Cash.Proof.leaf ⟨1, 0, 0⟩ q255
                                                               have q361 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q266 rfl
                                                               have q363 := fun (q359 : Cash.L.D q360 6) => Cash.L.Product.conflict _ _ _ q361 _ 1 _ (Cash.L.refute _ _ q78) (Cash.L.packD _ _ q142) q359 (@Eq.refl Bool true)
                                                               have q364 := @Cash.L.weaken ℝ _ q360 1 3 rfl (Cash.L.refute _ _ q363)
                                                               have q365 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨4, 0, 0⟩) rfl) q290 q364
                                                               have q366 := fun (q353 : Cash.L.D q354 3) => Cash.L.orClash _ _ _ _ q358 q365 q353
                                                               have q367 := @Cash.L.unpackD ℝ q8 q354 Cash.Proof.Kind.eq (Cash.L.refute _ _ q366)
                                                               have q368 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 83333, 193493⟩) (⟨83333, 0, 193493⟩) (@Cash.Proof.epsR ℝ q8 q45) rfl
                                                               have q369 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 83333, 193493⟩) (⟨0, 83333, 193493⟩) (@Cash.Proof.epsR ℝ q8 q257) rfl
                                                               have q370 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 83333, 193493⟩) (⟨83333, 0, 193493⟩) (@Cash.Proof.epsR ℝ q8 q124) rfl
                                                               let q371 := Cash.Proof.leaf ⟨0, 83333, 193493⟩ q257
                                                               let q372 := Cash.Proof.leaf ⟨83333, 0, 193493⟩ q124
                                                               have q373 := Cash.Proof.mulL _ _ _ _ _ _ q369 q370 (@Cash.Proof.aj ℝ q8 q371 q372)
                                                               let q374 := Cash.Proof.leaf ⟨83333, 0, 193493⟩ q45
                                                               have q375 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q371 q372) q374
                                                               have q376 := Cash.Proof.heqMul _ _ _ q367 (Cash.Proof.mulL _ _ _ _ _ _ q373 q368 q375)
                                                               have q377 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q352 q376 (@Cash.Proof.both ℝ _ _ _ _ q374 _ _ _ (@Cash.Proof.right0 ℝ _ q371 q372 _ _ _ (@Cash.Proof.aj ℝ _ _ q371)
                                                                 (@Cash.Proof.aj ℝ _ _ q372)) (@Cash.Proof.aj ℝ _ _ q374) (@Cash.Proof.aj ℝ _ _ _))
                                                               have q378 := @Cash.Proof.aLeaf ℝ q8 q105 (⟨0, 333332, 96746⟩) (⟨83333, 0, 27641⟩) (⟨0, 83333, 193493⟩) rfl
                                                               have q379 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 83333, 193493⟩ q105) q374
                                                               let q380 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 83333, 193493⟩ q105) q374
                                                               have q381 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨83333, 0, 27641⟩ q105) q374 (Cash.Proof.leaf ⟨0, 333332, 96746⟩ q105) (Cash.Proof.leaf
                                                                 ⟨0, 83333, 193493⟩ q105) q380 q378 q379
                                                               have q382 := Cash.Proof.left1 _ _ _ _ _ q381 (@Cash.Proof.aj ℝ q8 q336 q380)
                                                               let q383 := Cash.Proof.node q336 q380
                                                               have q384 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q383
                                                               let q385 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 83333, 27641⟩ Cash.Proof.eps) q371
                                                               let q386 := Cash.Proof.node q316 q372
                                                               have q387 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q316 q372) (@Cash.Proof.aj ℝ q8 q385 q386)
                                                               have q388 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q385 q386) (Cash.Proof.node (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q383)
                                                               have q389 := Cash.Proof.both _ _ _ _ _ _ _ q387 (Cash.Proof.left1 _ _ _ _ _ q382 q384) q388
                                                               have q390 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q343 q377 q389
                                                               have q391 := @Cash.Proof.aLeaf ℝ q8 Cash.Proof.eps (⟨0, 126015912419481852009, 1612449999999⟩) (⟨0, 83333, 27641⟩) (⟨0, 378047751841720556027, 4837349999999⟩) rfl
                                                               have q392 := @Cash.Proof.cLeaf ℝ q8 q257 (⟨83333, 0, 193493⟩) (⟨0, 83333, 193493⟩) rfl
                                                               have q393 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨0, 378047751841720556027, 4837349999999⟩ Cash.Proof.eps)
                                                               have q394 := @Cash.Proof.cLeaf ℝ q8 q64 (⟨0, 83333, 193493⟩) (⟨83333, 0, 193493⟩) rfl
                                                               have q395 := @Cash.Proof.left0 ℝ _ q232 q233 q316 Cash.Proof.z q233 q394 (@Cash.Proof.azl ℝ q8 q233)
                                                               let q396 := Cash.Proof.node q372 q297
                                                               have q397 := Cash.Proof.both _ _ _ _ _ _ _ q395 (@Cash.Proof.ajs ℝ q8 q297 q372) (@Cash.Proof.aj ℝ q8 q233 q396)
                                                               let q398 := Cash.Proof.node q233 q396
                                                               have q399 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 378047751841720556027, 4837349999999⟩ Cash.Proof.eps) q398
                                                               have q400 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q391 q392 q393) q397 q399
                                                               have q401 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3636050641351, 0, 32248⟩) (⟨83333, 0, 193493⟩)
                                                                 (⟨1283311995967, 0, 11381⟩) rfl
                                                               have q402 := @Cash.Proof.aj ℝ q8 q235 (Cash.Proof.leaf ⟨1283311995967, 0, 11381⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               let q403 := Cash.Proof.node q235 (Cash.Proof.leaf ⟨1283311995967, 0, 11381⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               have q404 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q401 q402) (@Cash.Proof.aj ℝ q8 q403 q383)
                                                               have q405 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 378047751841720556027, 4837349999999⟩ Cash.Proof.eps) q398) (Cash.Proof.node q403 q383)
                                                               have q407 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨378047751841720556027, 0, 4837349999999⟩) (⟨0, 378047751841720556027, 4837349999999⟩) rfl
                                                               have q408 := @Cash.Proof.cLeaf ℝ q8 q108 (⟨83333, 0, 193493⟩) (⟨0, 83333, 193493⟩) rfl
                                                               have q409 := @Cash.Proof.cLeaf ℝ q8 q124 (⟨0, 83333, 193493⟩) (⟨83333, 0, 193493⟩) rfl
                                                               have q410 := @Cash.Proof.cLeaf ℝ q8 q157 (⟨83333, 0, 193493⟩) (⟨0, 83333, 193493⟩) rfl
                                                               have q411 := Cash.Proof.both _ _ _ _ _ _ _ q409 q410 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                               have q412 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨83333, 0, 193493⟩ q108) q204 q233 q396 Cash.Proof.z Cash.Proof.z Cash.Proof.z q408 q411 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                               have q413 := Cash.Proof.both _ _ _ _ _ _ _ q407 q412 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                               have q414 := @Cash.Proof.cLeaf ℝ q8 q41 (⟨83333, 0, 193493⟩) (⟨0, 83333, 193493⟩) rfl
                                                               have q415 := @Cash.Proof.cLeaf ℝ q8 q126 (⟨83333, 0, 193493⟩) (⟨0, 83333, 193493⟩) rfl
                                                               have q416 := Cash.Proof.both _ _ _ _ _ _ _ q414 q415 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                               have q417 := @Cash.Proof.cLeaf ℝ q8 q105 (⟨83333, 0, 193493⟩) (⟨0, 83333, 193493⟩) rfl
                                                               have q418 := @Cash.Proof.cLeaf ℝ q8 q45 (⟨0, 83333, 193493⟩) (⟨83333, 0, 193493⟩) rfl
                                                               have q419 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨83333, 0, 193493⟩ q105) q101 (Cash.Proof.leaf ⟨0, 83333, 193493⟩ q105) q374 Cash.Proof.z Cash.Proof.z Cash.Proof.z q417 q418
                                                                 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                               have q420 := @Cash.Proof.both ℝ _ q214 q215 q336 q380 Cash.Proof.z Cash.Proof.z Cash.Proof.z q416 q419 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                               have q421 := @Cash.Proof.cLeaf ℝ q8 q160 (⟨0, 83333, 193493⟩) (⟨83333, 0, 193493⟩) rfl
                                                               have q422 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1283312007349, 11381⟩)
                                                                 (⟨1283311995967, 0, 11381⟩) (⟨0, 1, 0⟩) rfl
                                                               have q423 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                                 ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               have q424 := @Cash.Proof.azl ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                 (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                               have q425 := Cash.Proof.both _ _ _ _ _ _ _ q421 (Cash.Proof.left0 _ _ _ _ _ q422 q423) q424
                                                               have q426 := @Cash.Proof.azr ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                 (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                               have q427 := Cash.Proof.both _ _ _ _ _ _ _ q413 (Cash.Proof.both _ _ _ _ _ _ _ q425 q420 q426) q424
                                                               have q430 := fun (q1 : ¬Nat.cast t.L * (4 * q4) ≤ q5 * q6 / 10) => have q272 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q271 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                                 have q279 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q8 (⟨10, 0, 0⟩) rfl) q278 (Cash.L.negD _ _ 1 q275 (Cash.L.packD _ _ q272)) :);
                                                                 have q286 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 9⟩) rfl) q285 (Cash.L.negD _ _ _ q282 q279) :); have q293 := (fun (q254 : Cash.L.D q259 6) =>
                                                                 Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q256) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q156) q287 q289 _ _ _ _ q291 q260 q286 q254
                                                                 (@Eq.refl Bool true) :); have q294 := (@Cash.L.unpackD ℝ q8 q259 Cash.Proof.Kind.gt (Cash.L.refute _ _ q293) :); have q299 := (Cash.Proof.hmul _ _ _ _ _ q294
                                                                 (@Cash.Proof.hpos ℝ q8 (⟨83333, 0, 193493⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q295 q296 q298) :); have q300 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _
                                                                 (Cash.Proof.hmul _ _ _ _ _ q249 q250 q253) q299 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ q297 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q297))
                                                                 (@Cash.Proof.aj ℝ _ _ _)) :); have q301 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q237 q300 (@Cash.Proof.both ℝ _ _ q235 _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ q297 _ _ _
                                                                 (@Cash.Proof.aj ℝ _ _ q297) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q235 _) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                                 have q406 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q301 q390 (Cash.Proof.both _ _ _ _ _ _ _ q400 q404 q405) :);
                                                                 have q428 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q223 q406 q427 :); have q429 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q428
                                                                 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q165 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q429 :)
                                                               exact Classical.byContradiction q430)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 _
   have q2 := @NumberField.to_charZero _ _ qi4
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
   have q11 := fun (q1 : ¬Nat.cast (finrank ℚ K) * (w + 12 * g - rdLog K / 2 - Nat.cast t.m * rexp (-g) / 10) - Nat.cast t.m * Band.ell (Wing.high t) ≤ Batch.e x) => have q6 : (1 : ℝ) ≤ (Nat.cast (finrank ℚ K)) := ((@deg_one _ _ qi4) :);
     have q8 : ((Nat.cast (finrank ℚ K) * (w + 12 * g - rdLog K / 2) - Nat.cast t.m * Band.ell (Wing.high t) - Nat.cast (finrank ℚ K) * Nat.cast t.L * (4 * rexp
       (-(8 * g)))) : ℝ) ≤ (Batch.e x) := ((@Wing.recover_e _ _ qi2 _ _ _ _ qi4 _ _ _ _ e) :); have q9 : ((Batch.e x) : ℝ) < (Nat.cast (finrank ℚ K) * (w + 12 * g - rdLog K / 2 - Nat.cast t.m * rexp (-g) / 10) - Nat.cast t.m * Band.ell
                                                                                                 (Wing.high t)) := ((not_le.mp q1) :);
     (lt_irrefl _ (by linear_combination 10 * (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (sub_nonneg.mpr q6))) (sub_nonneg.mpr z)) + 10 * q8 + 10 * q9 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q11)

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
