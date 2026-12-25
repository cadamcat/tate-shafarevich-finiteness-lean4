-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Apex.Huge.Radii

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Gate Housing

namespace Huge

variable (e : Dial)

theorem card_lt : Fintype.card (I e) ≤ dim (I e) + 1 := by simp [dim]

set_option maxHeartbeats 4000000 in
theorem tmin : 1 ≤ t e := by (set_option backward.isDefEq.respectTransparency false in
                              let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                              let q4 := e.s
                              let q5 := q4⁻¹
                              let q6 := RankCircuits.Cash.Proof.pre q5 100 RankCircuits.Cash.Proof.eps
                              let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                              let q8 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps
                              let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                              have q10 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q7
                              have q11 := @RankCircuits.Cash.L.linkOne ℝ q3 RankCircuits.Cash.L.Rules.realLaw
                              have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q13 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.azl ℝ q3 q7)
                              have q15 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                              have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 50 50 q15) rfl
                              let q18 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 50 RankCircuits.Cash.Proof.eps)
                              have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 25 25 q15) rfl
                              let q21 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 25 RankCircuits.Cash.Proof.eps)
                              have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 24 1 q15) rfl
                              let q24 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 24 RankCircuits.Cash.Proof.eps)
                              have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 12 12 q15) rfl
                              let q27 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 12 RankCircuits.Cash.Proof.eps)
                              have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 6 6 q15) rfl
                              let q30 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 6 RankCircuits.Cash.Proof.eps)
                              have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 3 3 q15) rfl
                              let q33 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 3 RankCircuits.Cash.Proof.eps)
                              have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 1 q15) rfl
                              let q36 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 2 RankCircuits.Cash.Proof.eps)
                              have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q15) rfl
                              have q39 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q3 q4)
                              let q45 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                              have q46 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q47 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) q46
                              have q48 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q45)
                              have q49 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q47 q48
                              have q51 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4)
                                (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (ssmall e))
                              have q52 := RankCircuits.Cash.L.negD _ _ 1 q46 (RankCircuits.Cash.L.packD _ _ q51)
                              have q54 := fun (q44 : q4 ≤ 0) => have q50 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q49 q44 :); have q53 := (RankCircuits.Cash.L.intersect _ 5 2
                                (RankCircuits.Cash.L.packD _ _ q50) q52 :); (RankCircuits.Cash.L.botD _ q53 :)
                              have q55 := fun (q38 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps)) 6) => have q43 := (fun (q40 : 0 < q4⁻¹) =>
                                have q41 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q4 q4 _ _
                                (@RankCircuits.Cash.Proof.normAtom ℝ _ q4) (@RankCircuits.Cash.Proof.normAtom ℝ _ q4) (@RankCircuits.Cash.Proof.normAtom ℝ _ q5)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                                (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q40 :); have q42 := (RankCircuits.Cash.L.intersect _ 1 _
                                (RankCircuits.Cash.L.packD _ _ q41) q38 :); (RankCircuits.Cash.L.botD _ q42 :) :); (Or.elim (And.left (And.right q39)) q43 q54 :)
                              have q57 := fun (q35 : RankCircuits.Cash.L.D q36 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q37 _ _ _ (RankCircuits.Cash.L.refute _ _ q55) (RankCircuits.Cash.L.refute _ _ q55) q35 rfl
                              have q59 := fun (q32 : RankCircuits.Cash.L.D q33 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q34 _ _ _ (RankCircuits.Cash.L.refute _ _ q57) (RankCircuits.Cash.L.refute _ _ q55) q32 rfl
                              have q61 := fun (q29 : RankCircuits.Cash.L.D q30 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q31 _ _ _ (RankCircuits.Cash.L.refute _ _ q59) (RankCircuits.Cash.L.refute _ _ q59) q29 rfl
                              have q63 := fun (q26 : RankCircuits.Cash.L.D q27 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ _ _ (RankCircuits.Cash.L.refute _ _ q61) (RankCircuits.Cash.L.refute _ _ q61) q26 rfl
                              have q65 := fun (q23 : RankCircuits.Cash.L.D q24 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q25 _ _ _ (RankCircuits.Cash.L.refute _ _ q63) (RankCircuits.Cash.L.refute _ _ q63) q23 rfl
                              have q67 := fun (q20 : RankCircuits.Cash.L.D q21 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q22 _ _ _ (RankCircuits.Cash.L.refute _ _ q65) (RankCircuits.Cash.L.refute _ _ q55) q20 rfl
                              have q69 := fun (q17 : RankCircuits.Cash.L.D q18 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q19 _ _ _ (RankCircuits.Cash.L.refute _ _ q67) (RankCircuits.Cash.L.refute _ _ q67) q17 rfl
                              have q71 := fun (q14 : RankCircuits.Cash.L.D q7 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q16 _ _ _ (RankCircuits.Cash.L.refute _ _ q69) (RankCircuits.Cash.L.refute _ _ q69) q14 rfl
                              have q72 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                              have q73 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q5 1 _ q36 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q5 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q5)) q37)
                                (@RankCircuits.Cash.Proof.normAtom ℝ q3 q5) q34
                              have q74 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q73 q31
                              have q75 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q74 q28
                              have q76 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q75 q25
                              have q77 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q76 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q5) q22
                              have q78 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q77 q19
                              have q79 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q78 q16
                              have q80 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q81 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q79 q80) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                              have q83 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q84 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q85 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                              have q86 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q83 q84 q85
                              have q90 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q93 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨100000000, 0, 69314718⟩) rfl
                              have q94 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                              have q95 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q96 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                              have q97 := RankCircuits.Cash.L.log2Upper _ _ q94 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q95 q96)
                              have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q15 rfl
                              have q99 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q99 rfl
                              have q101 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q98 q100 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                              have q102 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q93 q101 (RankCircuits.Cash.L.packD _ _ q97)
                              have q103 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q102
                              have q104 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨427504694996232486039, 0, 4464249999⟩) rfl
                              have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨427504694996232486039, 0, 4464249999⟩) (⟨427504694996232486039, 0, 4464249999⟩) q15 rfl
                              have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨427504694996232486039, 0, 4464249999⟩) (⟨0, 2467035580112400, 17856⟩) q99 rfl
                              have q107 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q105 q106 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                              have q108 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q103 q104 q107
                              have q109 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q4))
                              have q110 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Real.log q4)
                              let q111 := RankCircuits.Cash.Proof.pre (Real.log q4) 1 RankCircuits.Cash.Proof.eps
                              have q112 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q111 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q113 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Real.log q5)
                              let q114 := RankCircuits.Cash.Proof.pre (Real.log q5) 1 RankCircuits.Cash.Proof.eps
                              have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              let q116 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q111
                              have q117 := @RankCircuits.Cash.Proof.ajs ℝ q3 q116 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q114)
                              have q118 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q110 q112) (RankCircuits.Cash.Proof.normNeg _ _ _ q113 q115) q117
                              have q119 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q118 q109
                              have q120 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q114 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q121 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q111 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q122 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q120 q121 q85
                              have q123 := RankCircuits.Cash.L.negD _ _ 4 q122 (RankCircuits.Cash.L.packD _ _ q119)
                              let q124 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q114
                              let q125 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q111
                              have q126 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q124 q125) RankCircuits.Cash.Proof.Kind.eq q123
                              have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q114) rfl
                              have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q111) rfl
                              have q129 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q127 q128 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                              have q130 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q108 (RankCircuits.Cash.Proof.heqMul _ _ _ q126 q129) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                              have q131 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q30
                              have q132 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q27
                              let q133 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q30) 1 RankCircuits.Cash.Proof.eps
                              have q134 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q133 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                              have q135 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q133 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                              let q136 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q27) 1 RankCircuits.Cash.Proof.eps
                              let q137 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q136
                              have q138 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q135 (@RankCircuits.Cash.Proof.azr ℝ q3 q137)
                              have q139 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q131 q132 q28 q134 q138
                              have q140 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q139)
                              have q141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q136) (@Eq.refl Bool true)
                              have q142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q133) (@Eq.refl Bool true)
                              let q143 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q136
                              let q144 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q133
                              have q145 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q141 q142 (@RankCircuits.Cash.Proof.aj ℝ q3 q143 q144)
                              have q146 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 17856⟩) rfl
                              have q147 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                              have q148 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl
                              have q149 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨15625, 0, 0⟩) rfl
                              have q150 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              have q151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q150 rfl
                              have q152 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q152 (@Eq.refl Bool true)
                              have q154 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                              have q155 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                              have q156 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q154 q155
                              have q157 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q94 q147 q148 q149 q151 q153 q156 (@Eq.refl Bool true)
                              have q158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q99 rfl
                              have q159 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q159 (@Eq.refl Bool true)
                              have q161 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                              have q162 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q160 q158 q161
                              have q163 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q146 q162 (RankCircuits.Cash.L.packD _ _ q157)
                              have q164 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q163
                              have q165 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨100, 0, 0⟩) rfl
                              have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨100, 0, 0⟩) (⟨0, 24877600, 17856⟩) q99 rfl
                              have q167 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) q159 rfl
                              have q168 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 24877600, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                              have q169 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q167 q166 q168
                              have q170 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q164 q165 q169
                              have q171 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q140 q145) q170 (@RankCircuits.Cash.Proof.both ℝ _ q143 q144 _ _ _ _ _
                                (@RankCircuits.Cash.Proof.aj ℝ _ q143 _) (@RankCircuits.Cash.Proof.aj ℝ _ q144 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                              have q172 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q18
                              let q173 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q18) 1 RankCircuits.Cash.Proof.eps
                              have q174 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q173 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                              have q175 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q173 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                              let q176 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q173
                              let q177 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q173
                              have q178 := @RankCircuits.Cash.Proof.left1 ℝ _ q9 q176 q177 RankCircuits.Cash.Proof.z q9 q175 (@RankCircuits.Cash.Proof.azr ℝ q3 q9)
                              have q179 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q172 q10 q16 q174 q178
                              have q180 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q179)
                              let q182 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q21) 1 RankCircuits.Cash.Proof.eps
                              let q183 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q24) 1 RankCircuits.Cash.Proof.eps
                              let q184 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q183
                              let q185 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q124 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q182)) q184
                              have q186 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q24
                              have q187 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q21
                              have q188 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q5) q113
                              have q189 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q183 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              let q190 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q182
                              have q191 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q120 (@RankCircuits.Cash.Proof.azl ℝ q3 q190)
                              have q192 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q191 q189 (@RankCircuits.Cash.Proof.azr ℝ q3 q190)
                              have q193 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q186 q188 q187 q22 (@RankCircuits.Cash.Proof.ajs ℝ q3 q184 q124) q192
                              have q194 := @RankCircuits.Cash.L.weaken ℝ _ q21 1 3 rfl (RankCircuits.Cash.L.refute _ _ q67)
                              have q195 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q183 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q196 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q182 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q197 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q115 q196 q85
                              have q198 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q197 q195 q85
                              have q200 := fun (q181 : RankCircuits.Cash.L.D q185 3) => RankCircuits.Cash.L.orClash _ _ _ _ q193 q194 (RankCircuits.Cash.L.negD _ _ _ q198 q181)
                              have q201 := @RankCircuits.Cash.L.unpackD ℝ q3 q185 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q200)
                              have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q183) rfl
                              have q203 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q114) rfl
                              have q204 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q182) rfl
                              have q205 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q203 q204 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                              let q206 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q182
                              let q207 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q183
                              have q208 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q114) q206) q207
                              have q209 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q205 q202 q208
                              have q210 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q180 (RankCircuits.Cash.Proof.heqMul _ _ _ q201 q209) (@RankCircuits.Cash.Proof.both ℝ _ q9 q176 _ q207 _ _ _
                                (@RankCircuits.Cash.Proof.right1 ℝ _ _ q206 q9 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q9 q206) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.ajs ℝ _ q176 q207)
                                (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                              have q211 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q171 q210 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.both ℝ _ q144 _ q207 q176 _ _ _
                                (@RankCircuits.Cash.Proof.ajs ℝ _ q144 q207) (@RankCircuits.Cash.Proof.aj ℝ _ _ q176) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                              have q212 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                (⟨0, 2467035580112400, 17856⟩) (⟨0, 24877600, 17856⟩) (⟨0, 2467035604990000, 17856⟩) rfl
                              let q213 := RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ q111
                              have q214 := @RankCircuits.Cash.Proof.aj ℝ q3 q213 (RankCircuits.Cash.Proof.leaf ⟨0, 2467035604990000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                              have q215 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q212 q214
                              let q216 := RankCircuits.Cash.Proof.node q213 (RankCircuits.Cash.Proof.leaf ⟨0, 2467035604990000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                              have q217 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q215 (@RankCircuits.Cash.Proof.aj ℝ q3 q216 q176)
                              let q218 := RankCircuits.Cash.Proof.node q207 q144
                              let q219 := RankCircuits.Cash.Proof.node q216 q176
                              have q220 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q217 (@RankCircuits.Cash.Proof.aj ℝ q3 q218 q219)
                              have q221 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q114 (⟨100, 0, 0⟩) (⟨0, 4, 0⟩) (⟨96, 0, 0⟩) rfl
                              let q222 := RankCircuits.Cash.Proof.leaf ⟨96, 0, 0⟩ q114
                              have q223 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 4464249999⟩ RankCircuits.Cash.Proof.eps) q222
                              have q224 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q221 q223
                              let q225 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 4464249999⟩ RankCircuits.Cash.Proof.eps) q222
                              let q226 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q143 (RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.node q9 q206)
                              have q227 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q224 (@RankCircuits.Cash.Proof.aj ℝ q3 q225 q226)
                              have q228 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q225 q226) (RankCircuits.Cash.Proof.node q218 q219)
                              have q229 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q227 q220 q228
                              have q230 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q130 q211 q229
                              have q231 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl
                              have q232 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q136 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                              have q233 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q136 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                              have q234 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q136) q184 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q136) RankCircuits.Cash.Proof.z q184 q233
                                (@RankCircuits.Cash.Proof.azl ℝ q3 q184)
                              have q235 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q132 q186 q25 q232 q234
                              have q236 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q233 q195 q85
                              have q237 := RankCircuits.Cash.L.negD _ _ 4 q236 (RankCircuits.Cash.L.packD _ _ q235)
                              have q238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q136) rfl
                              have q239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q183) rfl
                              let q240 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q183
                              have q241 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q238 q239 (@RankCircuits.Cash.Proof.aj ℝ q3 q137 q240)
                              have q242 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q231 q241 q237
                              have q243 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q137 q240) RankCircuits.Cash.Proof.Kind.eq q242
                              have q244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q136) rfl
                              have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q183) rfl
                              let q246 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q136
                              let q247 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q183
                              have q248 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q244 q245 (@RankCircuits.Cash.Proof.aj ℝ q3 q246 q247)
                              let q250 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q33) 1 RankCircuits.Cash.Proof.eps
                              let q251 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q36) 1 RankCircuits.Cash.Proof.eps
                              let q252 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q251
                              let q253 := RankCircuits.Cash.Proof.node q124 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q250) q252)
                              have q254 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q36
                              have q255 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q33
                              have q256 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q251 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              let q257 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q250
                              have q258 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q256 (@RankCircuits.Cash.Proof.azr ℝ q3 q257)
                              have q259 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q120 q258 (@RankCircuits.Cash.Proof.azl ℝ q3 q257)
                              have q260 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q254 q188 q255 q34 (@RankCircuits.Cash.Proof.ajs ℝ q3 q252 q124) q259
                              have q261 := @RankCircuits.Cash.L.weaken ℝ _ q33 1 3 rfl (RankCircuits.Cash.L.refute _ _ q59)
                              have q262 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q250 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q263 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q251 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q264 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q262 q263 q85
                              have q265 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q115 q264 q85
                              have q267 := fun (q249 : RankCircuits.Cash.L.D q253 3) => RankCircuits.Cash.L.orClash _ _ _ _ q260 q261 (RankCircuits.Cash.L.negD _ _ _ q265 q249)
                              have q268 := @RankCircuits.Cash.L.unpackD ℝ q3 q253 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q267)
                              have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q114) rfl
                              have q270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q250) rfl
                              have q271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q251) rfl
                              have q272 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q270 q271 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                              let q273 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q114
                              let q274 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q250
                              let q275 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q251
                              have q276 := @RankCircuits.Cash.Proof.aj ℝ q3 q273 (RankCircuits.Cash.Proof.node q274 q275)
                              have q277 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q269 q272 q276
                              have q278 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q250 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                              have q279 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q250 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                              let q280 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q133
                              have q281 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q279 (@RankCircuits.Cash.Proof.azl ℝ q3 q280)
                              have q282 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q255 q131 q31 q278 q281
                              have q283 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q133 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q284 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q250) q280 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q250) (RankCircuits.Cash.Proof.leaf
                                ⟨0, 1, 0⟩ q133) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q279 q283 q85
                              have q285 := RankCircuits.Cash.L.negD _ _ 4 q284 (RankCircuits.Cash.L.packD _ _ q282)
                              have q286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q250) rfl
                              have q287 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q133) rfl
                              let q288 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q133
                              have q289 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q286 q287 (@RankCircuits.Cash.Proof.aj ℝ q3 q257 q288)
                              have q290 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q231 q289 q285
                              have q291 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q257 q288) RankCircuits.Cash.Proof.Kind.eq q290
                              have q292 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q250) rfl
                              have q293 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q133) rfl
                              let q294 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q250
                              let q295 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q133
                              have q296 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q292 q293 (@RankCircuits.Cash.Proof.aj ℝ q3 q294 q295)
                              have q297 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q250 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                              have q298 := @RankCircuits.Cash.Proof.right0 ℝ _ q294 q295 q274 RankCircuits.Cash.Proof.z q295 q297 (@RankCircuits.Cash.Proof.azl ℝ q3 q295)
                              have q299 := @RankCircuits.Cash.Proof.left0 ℝ _ q274 q275 (RankCircuits.Cash.Proof.node q294 q295) q295 (RankCircuits.Cash.Proof.node q295 q275) q298 (@RankCircuits.Cash.Proof.aj ℝ q3 q295 q275)
                              have q300 := @RankCircuits.Cash.Proof.aj ℝ q3 q273 (RankCircuits.Cash.Proof.node q295 q275)
                              have q301 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q299 q300
                              have q302 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q268 q277) (RankCircuits.Cash.Proof.heqMul _ _ _ q291 q296) q301
                              have q303 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q243 q248) q302 (@RankCircuits.Cash.Proof.both ℝ _ q246 q247 q273 _ _ _ _
                                (@RankCircuits.Cash.Proof.ajs ℝ _ q246 q273) (@RankCircuits.Cash.Proof.right0 ℝ _ q295 q275 q247 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q247 q295) (@RankCircuits.Cash.Proof.aj ℝ _ _ q275))
                                (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                              have q304 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q114 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                              have q305 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q114 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                              have q306 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q114) q252 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q114) RankCircuits.Cash.Proof.z q252 q305
                                (@RankCircuits.Cash.Proof.azl ℝ q3 q252)
                              have q307 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q188 q254 q37 q304 q306
                              have q308 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q305 q263 q85
                              have q309 := RankCircuits.Cash.L.negD _ _ 4 q308 (RankCircuits.Cash.L.packD _ _ q307)
                              have q310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q114) rfl
                              have q311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q251) rfl
                              have q312 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q310 q311 (@RankCircuits.Cash.Proof.aj ℝ _ q124 _)
                              have q313 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q231 q312 q309
                              have q314 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q124 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q251)) RankCircuits.Cash.Proof.Kind.eq q313
                              have q315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q114) rfl
                              have q316 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q251) rfl
                              have q317 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q315 q316 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                              have q319 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨8, 0, 0⟩) rfl
                              have q320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q15 rfl
                              have q321 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                              have q322 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl
                              have q323 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q15 rfl
                              have q324 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                              have q325 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q15 rfl
                              have q326 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                              have q327 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q94 q94 q148 q148 q325 q326
                              have q328 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q327 q94 q322 q148 q323 q324
                              have q329 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q328 q328 q319 q319 q320 q321
                              have q330 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨64, 0, 0⟩) rfl
                              have q331 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q15 rfl
                              have q332 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q329 q147 q330 q149 q331 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                              have q333 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999⟩) rfl
                              have q334 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1000000, 0, 0⟩) rfl
                              have q335 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                              have q336 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                              have q337 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q338 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q337 q336 q85
                              have q339 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q11 q332 q333 q334 q335 q338
                              have q340 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q15 rfl
                              have q341 := RankCircuits.Cash.L.posScaleD _ _ _ _ q333 q340 q72
                              have q342 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                              have q343 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q15 rfl
                              have q344 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 1000000) q343
                              have q345 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q344 q340
                              have q346 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 1 1000000) q345
                              have q347 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q346 q47 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                              have q348 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q347 (And.right (ssmall e))
                              have q349 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q45) rfl
                              have q350 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q335 q349 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                              have q351 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q334 q350 (RankCircuits.Cash.L.packD _ _ q348)
                              have q352 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q45 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                              have q353 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q83 q352 q85
                              have q354 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q15 rfl
                              have q355 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q45) rfl
                              have q356 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q354 q355 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                              have q357 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q333 q356 (RankCircuits.Cash.L.negD _ _ _ q353 q351)
                              have q358 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) q110
                              have q359 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                              have q360 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q45)
                              have q361 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q359 q360
                              have q362 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q363 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                              have q364 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q363 (@RankCircuits.Cash.Proof.azr ℝ q3 q125)
                              have q365 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q362 q364 (@RankCircuits.Cash.Proof.azl ℝ q3 q125)
                              have q367 := fun (q318 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q125 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q358 q339 q361 q365 1 _ _ _
                                (RankCircuits.Cash.L.packD _ _ q51) q341 q357 q318 (@Eq.refl Bool true)
                              have q368 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q362 (@RankCircuits.Cash.Proof.both ℝ _ q125 _ q116 _ _ _ _ q112 q363 q85) q85
                              have q369 := RankCircuits.Cash.L.negD _ _ _ q368 (RankCircuits.Cash.L.refute _ _ q367)
                              have q370 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q116 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) RankCircuits.Cash.Proof.Kind.ge q369
                              have q371 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) q159 rfl
                              have q372 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q111) rfl
                              have q373 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨100, 0, 0⟩) (⟨0, 600, 0⟩) q99 rfl
                              have q374 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q372 q373 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                              let q375 := RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ q111
                              have q376 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q375 (RankCircuits.Cash.Proof.leaf ⟨0, 600, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                              have q377 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q371 q374 q376
                              have q378 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q370 q165 q377
                              have q379 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨50000000, 0, 34657358⟩) rfl
                              have q380 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                              have q381 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                              have q382 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q380 q381
                              have q383 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q94 q382)
                              have q384 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q385 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q380 q384 q85
                              have q386 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q15 rfl
                              have q387 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q99 rfl
                              have q388 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q386 q387 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                              have q389 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q379 q388 (RankCircuits.Cash.L.negD _ _ 1 q385 q383)
                              have q390 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                              have q391 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q83 q390 q85
                              have q392 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                                (RankCircuits.Cash.L.negD _ _ _ q391 q389)
                              have q393 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨427504694996232486039, 0, 4464249999⟩) (⟨0, 427504694996232486039, 4464249999⟩) q15 rfl
                              have q394 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨427504694996232486039, 0, 4464249999⟩) (⟨2467035615704200, 0, 17856⟩) q99 rfl
                              have q395 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q393 q394 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                              have q396 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q392 q104 q395
                              have q397 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 4464249999⟩ RankCircuits.Cash.Proof.eps)
                              have q398 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                (⟨0, 600, 0⟩) (⟨2467035615704200, 0, 17856⟩) (⟨2467035604990000, 0, 17856⟩) rfl
                              have q399 := @RankCircuits.Cash.Proof.aj ℝ q3 q375 (RankCircuits.Cash.Proof.leaf ⟨2467035604990000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                              have q400 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q398 q399
                              let q401 := RankCircuits.Cash.Proof.node q375 (RankCircuits.Cash.Proof.leaf ⟨2467035604990000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                              have q402 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 4464249999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                ⟨0, 100, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q401
                              have q403 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q397 q400 q402
                              have q404 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q378 q396 q403
                              have q405 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q182 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                              have q406 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q182 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                              let q407 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q173
                              have q408 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q406 (@RankCircuits.Cash.Proof.azl ℝ q3 q407)
                              have q409 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q187 q172 q19 q405 q408
                              have q410 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q173 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q411 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q182) q407 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q182) (RankCircuits.Cash.Proof.leaf
                                ⟨0, 1, 0⟩ q173) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q406 q410 q85
                              have q412 := RankCircuits.Cash.L.negD _ _ 4 q411 (RankCircuits.Cash.L.packD _ _ q409)
                              have q413 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q182) rfl
                              have q414 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q173) (@Eq.refl Bool true)
                              let q415 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q173
                              have q416 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q413 q414 (@RankCircuits.Cash.Proof.aj ℝ q3 q190 q415)
                              have q417 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q231 q416 q412
                              have q418 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q190 q415) RankCircuits.Cash.Proof.Kind.eq q417
                              have q419 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q182) rfl
                              have q420 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q173) rfl
                              let q421 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q182
                              have q422 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q419 q420 (@RankCircuits.Cash.Proof.aj ℝ q3 q421 q177)
                              have q423 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q404 (RankCircuits.Cash.Proof.heqMul _ _ _ q418 q422) (@RankCircuits.Cash.Proof.both ℝ _ _ q401 q421 q177 _ _ _
                                (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q421 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q421) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q401 q177)
                                (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                              have q424 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q314 q317) q423 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                              have q425 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q114 (⟨0, 32, 0⟩) (⟨0, 64, 0⟩) (⟨0, 96, 0⟩) rfl
                              let q426 := RankCircuits.Cash.Proof.leaf ⟨0, 96, 0⟩ q114
                              have q427 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 4464249999⟩ RankCircuits.Cash.Proof.eps) q426
                              have q428 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q425 q427
                              have q429 := @RankCircuits.Cash.Proof.aj ℝ q3 q246 (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                              let q430 := RankCircuits.Cash.Proof.node q246 (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                              have q431 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q429 (@RankCircuits.Cash.Proof.aj ℝ q3 q430 q421)
                              let q432 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 4464249999⟩ RankCircuits.Cash.Proof.eps) q426
                              let q433 := RankCircuits.Cash.Proof.node q430 q421
                              have q434 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q428 q431 (@RankCircuits.Cash.Proof.aj ℝ q3 q432 q433)
                              have q435 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q251 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                              let q436 := RankCircuits.Cash.Proof.node q401 q177
                              have q437 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q435 (@RankCircuits.Cash.Proof.azl ℝ q3 q436)
                              let q438 := RankCircuits.Cash.Proof.node q247 q295
                              have q439 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q437 (@RankCircuits.Cash.Proof.aj ℝ q3 q438 q436)
                              have q440 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q432 q433) (RankCircuits.Cash.Proof.node q438 q436)
                              have q441 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q434 q439 q440
                              have q442 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q303 q424 q441
                              have q443 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨427504694996232486039, 0, 4464249999⟩) (⟨0, 427504694996232486039, 4464249999⟩) rfl
                              have q444 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q114 (⟨96, 0, 0⟩) (⟨0, 96, 0⟩) rfl
                              have q445 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q443 q444 q85
                              have q446 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q182 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                              have q447 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q446 (@RankCircuits.Cash.Proof.azr ℝ q3 q9)
                              have q448 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q136 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                              have q449 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
                              have q450 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q448 q449 q85
                              have q451 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q450 q447 (@RankCircuits.Cash.Proof.azl ℝ q3 q9)
                              have q452 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q445 q451 (@RankCircuits.Cash.Proof.azl ℝ q3 q9)
                              have q453 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q183 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                              have q454 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q133 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                              have q455 := @RankCircuits.Cash.Proof.both ℝ _ q207 q144 q247 q295 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q453 q454 q85
                              have q456 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q111 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
                              have q457 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                (⟨0, 2467035604990000, 17856⟩) (⟨2467035604990000, 0, 17856⟩) rfl
                              have q458 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q456 q457 q85
                              have q459 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q458 q175 q85
                              have q460 := @RankCircuits.Cash.Proof.both ℝ _ q218 q219 q438 q436 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q455 q459 q85
                              have q461 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q452 q460 (@RankCircuits.Cash.Proof.azr ℝ q3 q9)
                              have q462 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q230 q442 q461
                              have q463 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q465 := fun (q1 : ¬1 ≤ t e) => have q82 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q81 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                have q87 := (RankCircuits.Cash.L.negD _ _ 1 q86 (RankCircuits.Cash.L.packD _ _ q82) :); have q89 := (fun (q2 : RankCircuits.Cash.L.D q9 5) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q10 q11 q13
                                (@RankCircuits.Cash.Proof.azr ℝ q3 q9) _ _ 2 _ (RankCircuits.Cash.L.refute _ _ q71) q72 q87 q2 rfl :); have q91 := (RankCircuits.Cash.L.negD _ _ _ q90 (RankCircuits.Cash.L.refute _ _ q89) :);
                                have q92 := (@RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8) RankCircuits.Cash.Proof.Kind.gt q91 :);
                                have q464 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q92 q462 q463 :); (RankCircuits.Cash.Proof.hfalse q464 :)
                              exact Classical.byContradiction q465)
set_option maxHeartbeats 4000000 in
theorem trim30 : 0 < 1-e.s^30 := by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := e.s
                                     let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                     let q5 := RankCircuits.Cash.Proof.pre q2 30 RankCircuits.Cash.Proof.eps
                                     let q6 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5)) 1 RankCircuits.Cash.Proof.eps
                                     let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                     have q8 := @RankCircuits.Cash.L.linkOne ℝ q4 RankCircuits.Cash.L.Rules.realLaw
                                     have q9 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
                                     have q10 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                     have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q10) rfl
                                     have q12 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q11
                                     have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q10) rfl
                                     have q14 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q13
                                     have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q10) rfl
                                     have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q14 q15
                                     have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 1 q10) rfl
                                     have q18 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q16 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q17
                                     have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 7 7 q10) rfl
                                     have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q19
                                     have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 14 1 q10) rfl
                                     have q22 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q20 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q21
                                     have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 15 15 q10) rfl
                                     have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q23
                                     have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q26 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q24 q25) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q29 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                     have q30 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q27 q28 q29
                                     have q31 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q26 q30) (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                     have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q34 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q33 q25 q29
                                     have q39 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                     have q40 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                     have q41 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q42 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                     have q43 := RankCircuits.Cash.L.log2Upper _ _ q40 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q41 q42)
                                     have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q10 rfl
                                     have q45 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q45 rfl
                                     have q47 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q44 q46 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q48 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q39 q47 (RankCircuits.Cash.L.packD _ _ q43)
                                     have q49 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                       (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q48
                                     have q50 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1282514084988697458117, 0, 44642499999⟩) rfl
                                     have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1282514084988697458117, 0, 44642499999⟩) (⟨1282514084988697458117, 0, 44642499999⟩) q10 rfl
                                     have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1282514084988697458117, 0, 44642499999⟩) (⟨0, 740110674033720, 17856⟩) q45 rfl
                                     have q53 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q51 q52 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q54 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q49 q50 q53
                                     have q55 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 17856⟩) rfl
                                     have q56 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                     have q57 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
                                     have q58 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨15625, 0, 0⟩) rfl
                                     have q59 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q59 rfl
                                     have q61 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q61 (@Eq.refl Bool true)
                                     have q63 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                     have q64 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q65 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q40 q56 q57 q58 q60 q62 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q63 q64) (@Eq.refl Bool true)
                                     have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q45 rfl
                                     have q67 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q67 (@Eq.refl Bool true)
                                     have q69 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q70 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q68 q66 q69
                                     have q71 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q55 q70 (RankCircuits.Cash.L.packD _ _ q65)
                                     have q72 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q71
                                     have q73 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨30, 0, 0⟩) rfl
                                     have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨30, 0, 0⟩) (⟨0, 7463280, 17856⟩) q45 rfl
                                     have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨30, 0, 0⟩) (⟨30, 0, 0⟩) q67 rfl
                                     have q76 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨30, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 7463280, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q77 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q75 q74 q76
                                     have q78 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q72 q73 q77
                                     have q79 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨0, 740110674033720, 17856⟩) (⟨0, 7463280, 17856⟩) (⟨0, 740110681497000, 17856⟩) rfl
                                     have q80 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1282514084988697458117, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨30, 0, 0⟩
                                       (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q81 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1282514084988697458117, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps)
                                       (RankCircuits.Cash.Proof.leaf ⟨30, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                       (RankCircuits.Cash.Proof.leaf ⟨0, 740110681497000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q82 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q80 q79 q81
                                     have q83 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q54 q78 q82
                                     let q85 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 15 RankCircuits.Cash.Proof.eps)
                                     let q86 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q85) 1 RankCircuits.Cash.Proof.eps
                                     let q87 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q86
                                     let q88 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 14 RankCircuits.Cash.Proof.eps)
                                     let q89 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q88) 1 RankCircuits.Cash.Proof.eps
                                     let q90 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                     let q91 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q90
                                     let q92 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q91) 1 RankCircuits.Cash.Proof.eps
                                     let q93 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q92
                                     let q94 := RankCircuits.Cash.Proof.node q87 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q89) q93)
                                     have q95 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q88
                                     have q96 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q91
                                     have q97 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q85
                                     let q98 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q89
                                     let q99 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q92
                                     have q100 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q92 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q102 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q100 q101 q29
                                     have q103 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q102 (@RankCircuits.Cash.Proof.azr ℝ q4 q87)
                                     have q104 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q95 q96 q97 q21 (@RankCircuits.Cash.Proof.aj ℝ q4 q98 q99) q103
                                     let q108 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 7 RankCircuits.Cash.Proof.eps)
                                     let q110 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 6 RankCircuits.Cash.Proof.eps)
                                     let q112 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 3 RankCircuits.Cash.Proof.eps)
                                     let q114 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps)
                                     have q115 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q29
                                     have q116 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q115 (@RankCircuits.Cash.Proof.azr ℝ q4 q91)
                                     have q117 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q116 (And.left (ssmall e))
                                     have q119 := fun (q113 : RankCircuits.Cash.L.D q114 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q11 1 1 _ (RankCircuits.Cash.L.packD _ _ q117) (RankCircuits.Cash.L.packD _ _ q117) q113 rfl
                                     have q121 := fun (q111 : RankCircuits.Cash.L.D q112 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q13 _ 1 _ (RankCircuits.Cash.L.refute _ _ q119) (RankCircuits.Cash.L.packD _ _ q117) q111 rfl
                                     have q123 := fun (q109 : RankCircuits.Cash.L.D q110 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q15 _ _ _ (RankCircuits.Cash.L.refute _ _ q121) (RankCircuits.Cash.L.refute _ _ q121) q109 rfl
                                     have q125 := fun (q107 : RankCircuits.Cash.L.D q108 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q17 _ 1 _ (RankCircuits.Cash.L.refute _ _ q123) (RankCircuits.Cash.L.packD _ _ q117) q107 rfl
                                     have q127 := fun (q106 : RankCircuits.Cash.L.D q88 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q19 _ _ _ (RankCircuits.Cash.L.refute _ _ q125) (RankCircuits.Cash.L.refute _ _ q125) q106 rfl
                                     have q129 := fun (q105 : RankCircuits.Cash.L.D q85 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q21 _ 1 _ (RankCircuits.Cash.L.refute _ _ q127) (RankCircuits.Cash.L.packD _ _ q117) q105 rfl
                                     have q130 := @RankCircuits.Cash.L.weaken ℝ _ q85 1 3 rfl (RankCircuits.Cash.L.refute _ _ q129)
                                     have q132 := fun (q84 : RankCircuits.Cash.L.D q94 3) => RankCircuits.Cash.L.orClash _ _ _ _ q104 q130 q84
                                     have q133 := @RankCircuits.Cash.L.unpackD ℝ q4 q94 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q132)
                                     have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q86) (@Eq.refl Bool true)
                                     have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q89) rfl
                                     have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q92) rfl
                                     have q137 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q135 q136 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     let q138 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q86
                                     let q139 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q89
                                     let q140 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q92
                                     have q141 := @RankCircuits.Cash.Proof.aj ℝ q4 q138 (RankCircuits.Cash.Proof.node q139 q140)
                                     have q142 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q134 q137 q141
                                     let q144 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q112) 1 RankCircuits.Cash.Proof.eps
                                     let q145 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q144
                                     let q146 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q114) 1 RankCircuits.Cash.Proof.eps
                                     let q147 := RankCircuits.Cash.Proof.node q145 (RankCircuits.Cash.Proof.node q93 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q146))
                                     have q148 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q114
                                     have q149 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q112
                                     let q150 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q146
                                     have q151 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q146 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q152 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q101 q151 q29
                                     have q153 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q152 (@RankCircuits.Cash.Proof.azr ℝ q4 q145)
                                     have q154 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q148 q96 q149 q13 (@RankCircuits.Cash.Proof.ajs ℝ q4 q150 q99) q153
                                     have q155 := @RankCircuits.Cash.L.weaken ℝ _ q112 1 3 rfl (RankCircuits.Cash.L.refute _ _ q121)
                                     have q157 := fun (q143 : RankCircuits.Cash.L.D q147 3) => RankCircuits.Cash.L.orClash _ _ _ _ q154 q155 q143
                                     have q158 := @RankCircuits.Cash.L.unpackD ℝ q4 q147 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q157)
                                     have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q144) (@Eq.refl Bool true)
                                     have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q92) rfl
                                     have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q146) rfl
                                     have q162 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q160 q161 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     let q163 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q144
                                     let q164 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q146
                                     have q165 := @RankCircuits.Cash.Proof.aj ℝ q4 q163 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q92) q164)
                                     have q166 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q159 q162 q165
                                     have q167 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q92 (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                                     let q168 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q92
                                     have q169 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q167 (@RankCircuits.Cash.Proof.aj ℝ q4 q168 q164)
                                     let q170 := RankCircuits.Cash.Proof.node q168 q164
                                     have q171 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q169 (@RankCircuits.Cash.Proof.aj ℝ q4 q139 q170)
                                     let q172 := RankCircuits.Cash.Proof.node q138 q163
                                     let q173 := RankCircuits.Cash.Proof.node q139 q170
                                     have q174 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q138 q163) q171 (@RankCircuits.Cash.Proof.aj ℝ q4 q172 q173)
                                     have q175 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q133 q142) (RankCircuits.Cash.Proof.heqMul _ _ _ q158 q166) q174
                                     have q176 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                     have q177 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                     have q178 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q179 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q177 q178
                                     have q180 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q40 q179)
                                     have q181 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q182 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q177 q181 q29
                                     have q183 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q10 rfl
                                     have q184 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q45 rfl
                                     have q185 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q183 q184 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q186 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q176 q185 (RankCircuits.Cash.L.negD _ _ 1 q182 q180)
                                     have q187 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                     have q188 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q27 q187 q29
                                     have q189 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                       (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                                       (RankCircuits.Cash.L.negD _ _ _ q188 q186)
                                     have q190 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1282514084988697458117, 0, 44642499999⟩) (⟨0, 1282514084988697458117, 44642499999⟩) q10 rfl
                                     have q191 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1282514084988697458117, 0, 44642499999⟩) (⟨740110684711260, 0, 17856⟩) q45 rfl
                                     have q192 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q190 q191 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q193 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q189 q50 q192
                                     have q194 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q175 q193 (@RankCircuits.Cash.Proof.left0 ℝ _ q172 q173 _ _ _
                                       (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q172 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q172 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q173))
                                     have q195 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1282514084988697458117, 0, 44642499999⟩) (⟨0, 1282514084988697458117, 44642499999⟩) rfl
                                     have q196 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨30, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q197 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q195 q196
                                     have q198 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨0, 740110681497000, 17856⟩) (⟨740110684711260, 0, 17856⟩) (⟨180, 0, 0⟩) rfl
                                     have q199 := @RankCircuits.Cash.Proof.aj ℝ q4 q172 (RankCircuits.Cash.Proof.leaf ⟨180, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q200 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q198 q199
                                     let q201 := RankCircuits.Cash.Proof.node q172 (RankCircuits.Cash.Proof.leaf ⟨180, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q202 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨30, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q201
                                     have q203 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q197 q200 q202
                                     let q204 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨30, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q201
                                     have q205 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q203 (@RankCircuits.Cash.Proof.aj ℝ q4 q204 q173)
                                     have q206 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q83 q194 q205
                                     have q207 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl
                                     have q208 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q86 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q209 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                     have q210 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q86 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q211 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q86
                                     have q212 := @RankCircuits.Cash.Proof.left0 ℝ _ q138 q7 q211 RankCircuits.Cash.Proof.z q7 q210 (@RankCircuits.Cash.Proof.azl ℝ q4 q7)
                                     have q213 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q97 q209 q23 q208 q212
                                     have q214 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q215 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q210 q214 q29
                                     have q216 := RankCircuits.Cash.L.negD _ _ 4 q215 (RankCircuits.Cash.L.packD _ _ q213)
                                     have q217 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q86) rfl
                                     have q218 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q6) rfl
                                     let q219 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q6
                                     have q220 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q217 q218 (@RankCircuits.Cash.Proof.aj ℝ q4 q87 q219)
                                     have q221 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q207 q220 q216
                                     have q222 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q87 q219) RankCircuits.Cash.Proof.Kind.eq q221
                                     have q223 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q86) rfl
                                     have q224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q6) rfl
                                     let q225 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                     have q226 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q223 q224 (@RankCircuits.Cash.Proof.aj ℝ q4 q211 q225)
                                     let q228 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q108) 1 RankCircuits.Cash.Proof.eps
                                     let q229 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q228
                                     let q230 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q110) 1 RankCircuits.Cash.Proof.eps
                                     let q231 := RankCircuits.Cash.Proof.node q229 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q230) q93)
                                     have q232 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q110
                                     have q233 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q108
                                     let q234 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q230
                                     have q235 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q230 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q236 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q235 q101 q29
                                     have q237 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q236 (@RankCircuits.Cash.Proof.azr ℝ q4 q229)
                                     have q238 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q232 q96 q233 q17 (@RankCircuits.Cash.Proof.aj ℝ q4 q234 q99) q237
                                     have q239 := @RankCircuits.Cash.L.weaken ℝ _ q108 1 3 rfl (RankCircuits.Cash.L.refute _ _ q125)
                                     have q241 := fun (q227 : RankCircuits.Cash.L.D q231 3) => RankCircuits.Cash.L.orClash _ _ _ _ q238 q239 q227
                                     have q242 := @RankCircuits.Cash.L.unpackD ℝ q4 q231 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q241)
                                     have q243 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q228) (@Eq.refl Bool true)
                                     have q244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q230) rfl
                                     have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q92) rfl
                                     have q246 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q244 q245 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q247 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q228) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q230) (RankCircuits.Cash.Proof.leaf
                                       ⟨4, 0, 0⟩ q92))
                                     have q248 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q243 q246 q247
                                     have q249 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q228 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q250 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q228 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q251 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q228) q98 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q228) RankCircuits.Cash.Proof.z q98 q250
                                       (@RankCircuits.Cash.Proof.azl ℝ q4 q98)
                                     have q252 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q233 q95 q19 q249 q251
                                     have q253 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q254 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q250 q253 q29
                                     have q255 := RankCircuits.Cash.L.negD _ _ 4 q254 (RankCircuits.Cash.L.packD _ _ q252)
                                     have q256 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q228) rfl
                                     have q257 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q89) rfl
                                     let q258 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q89
                                     have q259 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q256 q257 (@RankCircuits.Cash.Proof.aj ℝ q4 q229 q258)
                                     have q260 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q207 q259 q255
                                     have q261 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q229 q258) RankCircuits.Cash.Proof.Kind.eq q260
                                     have q262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q228) rfl
                                     have q263 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q89) rfl
                                     let q264 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q89
                                     have q265 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q228) q264
                                     have q266 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q262 q263 q265
                                     have q267 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q242 q248) (RankCircuits.Cash.Proof.heqMul _ _ _ q261 q266) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ q264 _
                                       (@RankCircuits.Cash.Proof.right0 ℝ _ _ q264 _ _ q264 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q228 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q264))
                                       (@RankCircuits.Cash.Proof.aj ℝ _ q264 _))
                                     have q268 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q222 q226) q267 (@RankCircuits.Cash.Proof.left1 ℝ _ q211 q225 _ _ _
                                       (@RankCircuits.Cash.Proof.right0 ℝ _ q264 _ q225 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q225 q264) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q211 _))
                                     have q269 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q144 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q270 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q144 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q271 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q144) q234 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q144) RankCircuits.Cash.Proof.z q234 q270
                                       (@RankCircuits.Cash.Proof.azl ℝ q4 q234)
                                     have q272 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q149 q232 q15 q269 q271
                                     have q273 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q230 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q274 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q270 q273 q29
                                     have q275 := RankCircuits.Cash.L.negD _ _ 4 q274 (RankCircuits.Cash.L.packD _ _ q272)
                                     have q276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q144) rfl
                                     have q277 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q230) rfl
                                     let q278 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q230
                                     have q279 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q276 q277 (@RankCircuits.Cash.Proof.aj ℝ q4 q145 q278)
                                     have q280 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q207 q279 q275
                                     have q281 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q145 q278) RankCircuits.Cash.Proof.Kind.eq q280
                                     have q282 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q144) rfl
                                     have q283 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q230) rfl
                                     let q284 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q144
                                     have q285 := @RankCircuits.Cash.Proof.aj ℝ q4 q284 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q230)
                                     have q286 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q282 q283 q285
                                     have q288 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨8, 0, 0⟩) rfl
                                     have q289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q10 rfl
                                     have q290 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                     have q291 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl
                                     have q292 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q10 rfl
                                     have q293 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                     have q294 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q10 rfl
                                     have q295 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q296 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q40 q40 q57 q57 q294 q295
                                     have q297 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q296 q40 q291 q57 q292 q293
                                     have q298 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q297 q297 q288 q288 q289 q290
                                     have q299 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨64, 0, 0⟩) rfl
                                     have q300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q10 rfl
                                     have q301 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q298 q56 q299 q58 q300 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                     have q302 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999⟩) rfl
                                     have q303 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000000, 0, 0⟩) rfl
                                     have q304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                     have q305 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                     have q306 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q307 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q306 q305 q29
                                     have q308 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q8 q301 q302 q303 q304 q307
                                     have q309 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                     have q310 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q91 (RankCircuits.Cash.Proof.leaf
                                       ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q91 q309 (@RankCircuits.Cash.Proof.azl ℝ q4 q91)
                                     have q311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q10 rfl
                                     have q312 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                     have q313 := RankCircuits.Cash.L.posScaleD _ _ _ _ q302 q311 q312
                                     have q314 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                     have q315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q10 rfl
                                     have q316 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 1000000) q315
                                     have q317 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q316 q311
                                     have q318 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 1 1000000) q317
                                     have q319 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q320 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q319
                                     have q321 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q90)
                                     have q322 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q318 q320 q321
                                     have q323 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q322 (And.right (ssmall e))
                                     have q324 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q90) rfl
                                     have q325 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q304 q324 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q326 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q303 q325 (RankCircuits.Cash.L.packD _ _ q323)
                                     have q327 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q90 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                     have q328 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q27 q327 q29
                                     have q329 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q10 rfl
                                     have q330 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q90) rfl
                                     have q331 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q91
                                     have q332 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q329 q330 q331
                                     have q333 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q302 q332 (RankCircuits.Cash.L.negD _ _ _ q328 q326)
                                     have q334 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                     have q335 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q336 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q335 q334 q29
                                     have q337 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q336 (@RankCircuits.Cash.Proof.azl ℝ q4 q99)
                                     have q339 := fun (q287 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                       (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q99) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q96 q308 q310 q337 1 _ _ _
                                       (RankCircuits.Cash.L.packD _ _ q117) q313 q333 q287 (@Eq.refl Bool true)
                                     have q340 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q341 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q336 q340 q29
                                     have q342 := RankCircuits.Cash.L.negD _ _ _ q341 (RankCircuits.Cash.L.refute _ _ q339)
                                     have q343 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                       (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q93) RankCircuits.Cash.Proof.Kind.ge q342
                                     have q344 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨30, 0, 0⟩) (⟨0, 30, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q92) rfl
                                     have q345 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨30, 0, 0⟩) (⟨0, 180, 0⟩) q45 rfl
                                     have q346 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨30, 0, 0⟩) (⟨0, 30, 0⟩) q67 rfl
                                     have q347 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 180, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q348 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q346 q345 q347
                                     have q349 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 180, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ q92)
                                     have q350 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q348 q344 q349
                                     have q351 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q343 q73 q350
                                     have q352 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q92 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q353 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q92 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q354 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q92) q150 q140 RankCircuits.Cash.Proof.z q150 q353 (@RankCircuits.Cash.Proof.azl ℝ q4 q150)
                                     have q355 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q96 q148 q11 q352 q354
                                     have q356 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q146 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q357 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q353 q356 q29
                                     have q358 := RankCircuits.Cash.L.negD _ _ 4 q357 (RankCircuits.Cash.L.packD _ _ q355)
                                     have q359 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q92) rfl
                                     have q360 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q146) rfl
                                     have q361 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q359 q360 (@RankCircuits.Cash.Proof.aj ℝ _ q99 _)
                                     have q362 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q207 q361 q358
                                     have q363 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q99 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q146)) RankCircuits.Cash.Proof.Kind.eq q362
                                     have q364 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q92) rfl
                                     have q365 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨16, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q146) rfl
                                     have q366 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q364 q365 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q367 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q92 (⟨0, 30, 0⟩) (⟨16, 0, 0⟩) (⟨0, 14, 0⟩) rfl
                                     let q368 := RankCircuits.Cash.Proof.leaf ⟨0, 14, 0⟩ q92
                                     let q369 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q146
                                     have q370 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q367 (@RankCircuits.Cash.Proof.aj ℝ q4 q368 q369)
                                     have q371 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 180, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.node q368 q369)
                                     have q372 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q370 q371
                                     have q373 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q351 (RankCircuits.Cash.Proof.heqMul _ _ _ q363 q366) q372
                                     have q374 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q281 q286) q373 (@RankCircuits.Cash.Proof.both ℝ _ q284 _ _ _ _ _ _
                                       (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q284 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q284 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     have q375 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q230 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                     have q376 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q92 (⟨4, 0, 0⟩) (⟨0, 14, 0⟩) (⟨0, 10, 0⟩) rfl
                                     let q377 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q92
                                     have q378 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q376 (@RankCircuits.Cash.Proof.aj ℝ q4 q377 q369)
                                     let q379 := RankCircuits.Cash.Proof.node q377 q369
                                     have q380 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q375 q378 (@RankCircuits.Cash.Proof.azl ℝ q4 q379)
                                     let q381 := RankCircuits.Cash.Proof.node q225 q264
                                     have q382 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q380 (@RankCircuits.Cash.Proof.aj ℝ q4 q381 q379)
                                     let q383 := RankCircuits.Cash.Proof.node q211 q284
                                     have q384 := @RankCircuits.Cash.Proof.aj ℝ q4 q383 (RankCircuits.Cash.Proof.leaf ⟨0, 180, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q385 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q211 q284) q384
                                     let q386 := RankCircuits.Cash.Proof.node q383 (RankCircuits.Cash.Proof.leaf ⟨0, 180, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q387 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q386
                                     have q388 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q385 q387
                                     let q389 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q386
                                     let q390 := RankCircuits.Cash.Proof.node q381 q379
                                     have q391 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q388 q382 (@RankCircuits.Cash.Proof.aj ℝ q4 q389 q390)
                                     have q392 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q268 q374 q391
                                     have q393 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨30, 0, 0⟩) (⟨0, 30, 0⟩) rfl
                                     have q394 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q144 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                     have q395 := @RankCircuits.Cash.Proof.both ℝ _ q138 q163 q211 q284 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q210 q394 q29
                                     have q396 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨180, 0, 0⟩) (⟨0, 180, 0⟩) rfl
                                     have q397 := @RankCircuits.Cash.Proof.both ℝ _ q172 (RankCircuits.Cash.Proof.leaf ⟨180, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q383 (RankCircuits.Cash.Proof.leaf ⟨0, 180, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q395 q396 q29
                                     have q398 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q393 q397 q29
                                     have q399 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q89 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                     have q400 := @RankCircuits.Cash.Proof.right1 ℝ _ q225 q264 q139 RankCircuits.Cash.Proof.z q225 q399 (@RankCircuits.Cash.Proof.azr ℝ q4 q225)
                                     have q401 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q92 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                     have q402 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q146 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                     have q403 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q401 q402 q29
                                     have q404 := @RankCircuits.Cash.Proof.both ℝ _ q139 q170 q381 q379 q225 RankCircuits.Cash.Proof.z q225 q400 q403 (@RankCircuits.Cash.Proof.azr ℝ q4 q225)
                                     have q405 := @RankCircuits.Cash.Proof.both ℝ _ q204 q173 q389 q390 RankCircuits.Cash.Proof.z q225 q225 q398 q404 (@RankCircuits.Cash.Proof.azl ℝ q4 q225)
                                     have q406 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q206 q392 q405
                                     have q408 := fun (q1 : (¬0 < 1 - q2 ^ 30 :)) => have q32 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q31 (@RankCircuits.Cash.Proof.negLT ℝ _ _ _ q1) :);
                                       have q35 := (RankCircuits.Cash.L.negD _ _ 5 q34 (RankCircuits.Cash.L.packD _ _ q32) :); have q37 := (fun (q3 : RankCircuits.Cash.L.D q7 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _
                                       (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) q8 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                       (@RankCircuits.Cash.Proof.azr ℝ q4 q7) _ 1 5 _ (@RankCircuits.Cash.L.topD ℝ _ _) (RankCircuits.Cash.L.packD _ _ q9) (RankCircuits.Cash.L.negD _ _ 6 q30 q35) q3 rfl :);
                                       have q38 := (@RankCircuits.Cash.L.unpackD ℝ q4 q7 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q37) :);
                                       have q407 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q38 q406 q214 :); (RankCircuits.Cash.Proof.hfalse q407 :)
                                     exact Classical.byContradiction q408)
set_option maxHeartbeats 4000000 in
theorem trim40 : 0 < 1-e.s^40 := by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := e.s
                                     let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                     let q5 := RankCircuits.Cash.Proof.pre q2 40 RankCircuits.Cash.Proof.eps
                                     let q6 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5)) 1 RankCircuits.Cash.Proof.eps
                                     let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                     have q8 := @RankCircuits.Cash.L.linkOne ℝ q4 RankCircuits.Cash.L.Rules.realLaw
                                     have q9 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
                                     have q10 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                     have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q10) rfl
                                     have q12 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q11
                                     have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q10) rfl
                                     have q14 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q12 q13
                                     have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q10) rfl
                                     have q16 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q14 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q15
                                     have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 5 q10) rfl
                                     have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q17
                                     have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 10 10 q10) rfl
                                     have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q19
                                     have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 20 20 q10) rfl
                                     have q22 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q20 q21
                                     have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q24 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q22 q23) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q27 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                     have q28 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q25 q26 q27
                                     have q29 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q24 q28) (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                     have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q32 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q31 q23 q27
                                     have q37 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                     have q38 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                     have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q40 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                     have q41 := RankCircuits.Cash.L.log2Upper _ _ q38 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q39 q40)
                                     have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q10 rfl
                                     have q43 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q43 rfl
                                     have q45 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q42 q44 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q46 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q37 q45 (RankCircuits.Cash.L.packD _ _ q41)
                                     have q47 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                       (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q46
                                     have q48 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨427504694996232486039, 0, 11160624999⟩) rfl
                                     have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨427504694996232486039, 0, 11160624999⟩) (⟨427504694996232486039, 0, 11160624999⟩) q10 rfl
                                     have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨427504694996232486039, 0, 11160624999⟩) (⟨0, 986814232044960, 17856⟩) q43 rfl
                                     have q51 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q49 q50 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q52 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q47 q48 q51
                                     have q53 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 17856⟩) rfl
                                     have q54 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                     have q55 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
                                     have q56 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨15625, 0, 0⟩) rfl
                                     have q57 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q57 rfl
                                     have q59 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q59 (@Eq.refl Bool true)
                                     have q61 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                     have q62 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q63 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q38 q54 q55 q56 q58 q60 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q61 q62) (@Eq.refl Bool true)
                                     have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q43 rfl
                                     have q65 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q65 (@Eq.refl Bool true)
                                     have q67 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q68 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q66 q64 q67
                                     have q69 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q53 q68 (RankCircuits.Cash.L.packD _ _ q63)
                                     have q70 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q69
                                     have q71 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨40, 0, 0⟩) rfl
                                     have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨40, 0, 0⟩) (⟨0, 9951040, 17856⟩) q43 rfl
                                     have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) (⟨40, 0, 0⟩) q65 rfl
                                     have q74 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 9951040, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q75 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q73 q72 q74
                                     have q76 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q70 q71 q75
                                     have q77 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨0, 986814232044960, 17856⟩) (⟨0, 9951040, 17856⟩) (⟨0, 986814241996000, 17856⟩) rfl
                                     have q78 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 11160624999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩
                                       (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q79 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 11160624999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                       ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf
                                       ⟨0, 986814241996000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q80 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q78 q77 q79
                                     have q81 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q52 q76 q80
                                     have q82 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 20 RankCircuits.Cash.Proof.eps))
                                     have q83 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                     let q84 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 20 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                                     have q85 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q84 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q86 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q84 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q87 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q84
                                     let q88 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q84
                                     have q89 := @RankCircuits.Cash.Proof.left1 ℝ _ q7 q87 q88 RankCircuits.Cash.Proof.z q7 q86 (@RankCircuits.Cash.Proof.azr ℝ q4 q7)
                                     have q90 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q82 q83 q21 q85 q89
                                     have q91 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q90)
                                     have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q6) (@Eq.refl Bool true)
                                     have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q84) (@Eq.refl Bool true)
                                     let q94 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                     have q95 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q92 q93 (@RankCircuits.Cash.Proof.aj ℝ q4 q94 q88)
                                     let q96 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps)
                                     have q97 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q96
                                     let q98 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 4 RankCircuits.Cash.Proof.eps)
                                     have q99 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q98
                                     let q100 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q96) 1 RankCircuits.Cash.Proof.eps
                                     have q101 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q100 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q102 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q100 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q103 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q98) 1 RankCircuits.Cash.Proof.eps
                                     let q104 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q103
                                     have q105 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q102 (@RankCircuits.Cash.Proof.azr ℝ q4 q104)
                                     have q106 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q97 q99 q13 q101 q105
                                     have q107 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q106)
                                     have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q103) (@Eq.refl Bool true)
                                     have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q100) (@Eq.refl Bool true)
                                     let q110 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q103
                                     let q111 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q100
                                     have q112 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q108 q109 (@RankCircuits.Cash.Proof.aj ℝ q4 q110 q111)
                                     have q113 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q91 q95) (RankCircuits.Cash.Proof.heqMul _ _ _ q107 q112)
                                       (@RankCircuits.Cash.Proof.both ℝ _ q94 q88 q110 q111 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q94 q110) (@RankCircuits.Cash.Proof.aj ℝ _ q88 q111) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     have q114 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                     have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                     have q116 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q117 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q115 q116
                                     have q118 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q38 q117)
                                     have q119 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q120 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q115 q119 q27
                                     have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q10 rfl
                                     have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q43 rfl
                                     have q123 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q121 q122 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q124 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q114 q123 (RankCircuits.Cash.L.negD _ _ 1 q120 q118)
                                     have q125 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                     have q126 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q25 q125 q27
                                     have q127 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                       (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                                       (RankCircuits.Cash.L.negD _ _ _ q126 q124)
                                     have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨427504694996232486039, 0, 11160624999⟩) (⟨0, 427504694996232486039, 11160624999⟩) q10 rfl
                                     have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨427504694996232486039, 0, 11160624999⟩) (⟨986814246281680, 0, 17856⟩) q43 rfl
                                     have q130 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q128 q129 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q131 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q127 q48 q130
                                     have q132 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q113 q131 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                       (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     have q133 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨427504694996232486039, 0, 11160624999⟩) (⟨0, 427504694996232486039, 11160624999⟩) rfl
                                     have q134 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q135 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q133 q134
                                     have q136 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨0, 986814241996000, 17856⟩) (⟨986814246281680, 0, 17856⟩) (⟨240, 0, 0⟩) rfl
                                     let q137 := RankCircuits.Cash.Proof.node q94 q110
                                     have q138 := @RankCircuits.Cash.Proof.aj ℝ q4 q137 (RankCircuits.Cash.Proof.leaf ⟨240, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q139 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q136 q138
                                     let q140 := RankCircuits.Cash.Proof.node q137 (RankCircuits.Cash.Proof.leaf ⟨240, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q141 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q140
                                     have q142 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q135 q139 q141
                                     let q143 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q140
                                     let q144 := RankCircuits.Cash.Proof.node q88 q111
                                     have q145 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q142 (@RankCircuits.Cash.Proof.aj ℝ q4 q143 q144)
                                     have q146 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q81 q132 q145
                                     let q147 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 5 RankCircuits.Cash.Proof.eps)
                                     have q148 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q147
                                     have q149 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 10 RankCircuits.Cash.Proof.eps))
                                     let q150 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q147) 1 RankCircuits.Cash.Proof.eps
                                     have q151 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q150 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q152 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q150 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q153 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 10 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                                     let q154 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q153
                                     have q155 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q152 (@RankCircuits.Cash.Proof.azr ℝ q4 q154)
                                     have q156 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q148 q149 q17 q151 q155
                                     have q157 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q156)
                                     have q158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q153) (@Eq.refl Bool true)
                                     have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q150) (@Eq.refl Bool true)
                                     let q160 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q150
                                     have q161 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q153) q160
                                     have q162 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q158 q159 q161
                                     have q163 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl
                                     have q164 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q153 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q165 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q153 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q166 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q84
                                     have q167 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q165 (@RankCircuits.Cash.Proof.azl ℝ q4 q166)
                                     have q168 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q149 q82 q19 q164 q167
                                     have q169 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q170 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q153) q166 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q153) (RankCircuits.Cash.Proof.leaf
                                       ⟨0, 1, 0⟩ q84) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q165 q169 q27
                                     have q171 := RankCircuits.Cash.L.negD _ _ 4 q170 (RankCircuits.Cash.L.packD _ _ q168)
                                     have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q153) rfl
                                     have q173 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q84) rfl
                                     let q174 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q84
                                     have q175 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q172 q173 (@RankCircuits.Cash.Proof.aj ℝ q4 q154 q174)
                                     have q176 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q163 q175 q171
                                     have q177 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q154 q174) RankCircuits.Cash.Proof.Kind.eq q176
                                     have q178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q153) rfl
                                     have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q84) rfl
                                     have q180 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q153) q87
                                     have q181 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q178 q179 q180
                                     have q182 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q157 q162) (RankCircuits.Cash.Proof.heqMul _ _ _ q177 q181) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q160 _ q87 _
                                       (@RankCircuits.Cash.Proof.right0 ℝ _ _ q87 _ _ q87 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q153 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q87)) (@RankCircuits.Cash.Proof.aj ℝ _ q87 q160))
                                     let q184 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q150
                                     let q185 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                     let q186 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q185
                                     let q187 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q186) 1 RankCircuits.Cash.Proof.eps
                                     let q188 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q187
                                     let q189 := RankCircuits.Cash.Proof.node q104 (RankCircuits.Cash.Proof.node q184 q188)
                                     have q190 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q186
                                     have q191 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q103 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q192 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q187 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     let q193 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q150
                                     have q194 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q192 (@RankCircuits.Cash.Proof.azr ℝ q4 q193)
                                     have q195 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q191 q194 (@RankCircuits.Cash.Proof.azl ℝ q4 q193)
                                     have q196 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q99 q190 q148 q15 (@RankCircuits.Cash.Proof.aj ℝ q4 q104 q188) q195
                                     have q200 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q27
                                     have q201 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q200 (@RankCircuits.Cash.Proof.azr ℝ q4 q186)
                                     have q202 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q201 (And.left (ssmall e))
                                     have q204 := fun (q199 : RankCircuits.Cash.L.D q96 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q11 1 1 _ (RankCircuits.Cash.L.packD _ _ q202) (RankCircuits.Cash.L.packD _ _ q202) q199 rfl
                                     have q206 := fun (q198 : RankCircuits.Cash.L.D q98 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q13 _ _ _ (RankCircuits.Cash.L.refute _ _ q204) (RankCircuits.Cash.L.refute _ _ q204) q198 rfl
                                     have q208 := fun (q197 : RankCircuits.Cash.L.D q147 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q15 _ 1 _ (RankCircuits.Cash.L.refute _ _ q206) (RankCircuits.Cash.L.packD _ _ q202) q197 rfl
                                     have q209 := @RankCircuits.Cash.L.weaken ℝ _ q147 1 3 rfl (RankCircuits.Cash.L.refute _ _ q208)
                                     have q210 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q211 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q150 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q212 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q187 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     let q213 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q187
                                     have q214 := @RankCircuits.Cash.Proof.both ℝ _ q184 q188 q193 q213 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q211 q212 q27
                                     have q215 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q210 q214 q27
                                     have q217 := fun (q183 : RankCircuits.Cash.L.D q189 3) => RankCircuits.Cash.L.orClash _ _ _ _ q196 q209 (RankCircuits.Cash.L.negD _ _ _ q215 q183)
                                     have q218 := @RankCircuits.Cash.L.unpackD ℝ q4 q189 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q217)
                                     have q219 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q103) rfl
                                     have q220 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q150) rfl
                                     have q221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q187) rfl
                                     let q222 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q150
                                     let q223 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q187
                                     have q224 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q220 q221 (@RankCircuits.Cash.Proof.aj ℝ q4 q222 q223)
                                     let q225 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q103
                                     have q226 := @RankCircuits.Cash.Proof.aj ℝ q4 q225 (RankCircuits.Cash.Proof.node q222 q223)
                                     have q227 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q219 q224 q226
                                     have q229 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨8, 0, 0⟩) rfl
                                     have q230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q10 rfl
                                     have q231 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                     have q232 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl
                                     have q233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q10 rfl
                                     have q234 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                     have q235 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q10 rfl
                                     have q236 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q237 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q38 q38 q55 q55 q235 q236
                                     have q238 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q237 q38 q232 q55 q233 q234
                                     have q239 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q238 q238 q229 q229 q230 q231
                                     have q240 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨64, 0, 0⟩) rfl
                                     have q241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q10 rfl
                                     have q242 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q239 q54 q240 q56 q241 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                     have q243 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999⟩) rfl
                                     have q244 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000000, 0, 0⟩) rfl
                                     have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                     have q246 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                     have q247 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q248 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q247 q246 q27
                                     have q249 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q8 q242 q243 q244 q245 q248
                                     have q250 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                     have q251 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q186 (RankCircuits.Cash.Proof.leaf
                                       ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q186 q250 (@RankCircuits.Cash.Proof.azl ℝ q4 q186)
                                     have q252 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q10 rfl
                                     have q253 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                     have q254 := RankCircuits.Cash.L.posScaleD _ _ _ _ q243 q252 q253
                                     have q255 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                     have q256 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q10 rfl
                                     have q257 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 1000000) q256
                                     have q258 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q257 q252
                                     have q259 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 1 1000000) q258
                                     have q260 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q185 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q261 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q260
                                     have q262 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q185)
                                     have q263 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q259 q261 q262
                                     have q264 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q263 (And.right (ssmall e))
                                     have q265 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q185) rfl
                                     have q266 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q245 q265 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q267 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q244 q266 (RankCircuits.Cash.L.packD _ _ q264)
                                     have q268 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q185 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                     have q269 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q25 q268 q27
                                     have q270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q10 rfl
                                     have q271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q185) rfl
                                     have q272 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q186
                                     have q273 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q270 q271 q272
                                     have q274 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q243 q273 (RankCircuits.Cash.L.negD _ _ _ q269 q267)
                                     have q275 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                     have q276 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q277 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q276 q275 q27
                                     have q278 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q277 (@RankCircuits.Cash.Proof.azl ℝ q4 q188)
                                     have q280 := fun (q228 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                       (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q188) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q190 q249 q251 q278 1 _ _ _
                                       (RankCircuits.Cash.L.packD _ _ q202) q254 q274 q228 (@Eq.refl Bool true)
                                     have q281 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q277 q212 q27
                                     have q282 := RankCircuits.Cash.L.negD _ _ _ q281 (RankCircuits.Cash.L.refute _ _ q280)
                                     have q283 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                       (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q213) RankCircuits.Cash.Proof.Kind.ge q282
                                     have q284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q187) rfl
                                     have q285 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨40, 0, 0⟩) (⟨0, 240, 0⟩) q43 rfl
                                     have q286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) q65 rfl
                                     have q287 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q288 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q286 q285 q287
                                     have q289 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ q187)
                                     have q290 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q288 q284 q289
                                     have q291 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q283 q71 q290
                                     have q292 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q187 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q293 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q187 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     let q294 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q100
                                     have q295 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q293 (@RankCircuits.Cash.Proof.azl ℝ q4 q294)
                                     have q296 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q190 q97 q11 q292 q295
                                     have q297 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q100 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q298 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q187) q294 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q187) (RankCircuits.Cash.Proof.leaf
                                       ⟨0, 1, 0⟩ q100) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q293 q297 q27
                                     have q299 := RankCircuits.Cash.L.negD _ _ 4 q298 (RankCircuits.Cash.L.packD _ _ q296)
                                     have q300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q187) rfl
                                     have q301 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q100) rfl
                                     let q302 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q100
                                     have q303 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q300 q301 (@RankCircuits.Cash.Proof.aj ℝ q4 q188 q302)
                                     have q304 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q163 q303 q299
                                     have q305 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q188 q302) RankCircuits.Cash.Proof.Kind.eq q304
                                     have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q187) rfl
                                     have q307 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨32, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q100) rfl
                                     let q308 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q100
                                     have q309 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q187) q308
                                     have q310 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q306 q307 q309
                                     have q311 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q187 (⟨0, 40, 0⟩) (⟨32, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                     let q312 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q187
                                     have q313 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q311 (@RankCircuits.Cash.Proof.aj ℝ q4 q312 q308)
                                     let q314 := RankCircuits.Cash.Proof.node q312 q308
                                     have q315 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q314
                                     have q316 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q313 q315
                                     have q317 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q291 (RankCircuits.Cash.Proof.heqMul _ _ _ q305 q310) q316
                                     have q318 := @RankCircuits.Cash.Proof.aj ℝ q4 q225 (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     let q319 := RankCircuits.Cash.Proof.node q225 (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                     have q320 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q319
                                     have q321 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q318 q320
                                     have q322 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q187 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                     have q323 := @RankCircuits.Cash.Proof.right0 ℝ _ q312 q308 q223 RankCircuits.Cash.Proof.z q308 q322 (@RankCircuits.Cash.Proof.azl ℝ q4 q308)
                                     let q324 := RankCircuits.Cash.Proof.node q222 q308
                                     have q325 := @RankCircuits.Cash.Proof.left1 ℝ _ q222 q223 q314 q308 q324 q323 (@RankCircuits.Cash.Proof.aj ℝ q4 q222 q308)
                                     let q326 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q319
                                     have q327 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q321 q325 (@RankCircuits.Cash.Proof.aj ℝ q4 q326 q324)
                                     have q328 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q218 q227) q317 q327
                                     have q329 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q150 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                     have q330 := @RankCircuits.Cash.Proof.right0 ℝ _ q222 q308 q160 RankCircuits.Cash.Proof.z q308 q329 (@RankCircuits.Cash.Proof.azl ℝ q4 q308)
                                     let q331 := RankCircuits.Cash.Proof.node q87 q308
                                     have q332 := @RankCircuits.Cash.Proof.left1 ℝ _ q87 q160 q324 q308 q331 q330 (@RankCircuits.Cash.Proof.aj ℝ q4 q87 q308)
                                     have q333 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q332 (@RankCircuits.Cash.Proof.aj ℝ q4 q326 q331)
                                     have q334 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q182 q328 q333
                                     have q335 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) rfl
                                     have q336 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q103 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                     have q337 := @RankCircuits.Cash.Proof.left1 ℝ _ q94 q110 q225 RankCircuits.Cash.Proof.z q94 q336 (@RankCircuits.Cash.Proof.azr ℝ q4 q94)
                                     have q338 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨240, 0, 0⟩) (⟨0, 240, 0⟩) rfl
                                     have q339 := @RankCircuits.Cash.Proof.both ℝ _ q137 (RankCircuits.Cash.Proof.leaf ⟨240, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q225 (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q94 RankCircuits.Cash.Proof.z q94 q337 q338 (@RankCircuits.Cash.Proof.azr ℝ q4 q94)
                                     have q340 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q335 q339 (@RankCircuits.Cash.Proof.azl ℝ q4 q94)
                                     have q341 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q84 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                     have q342 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q100 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                     have q343 := @RankCircuits.Cash.Proof.both ℝ _ q88 q111 q87 q308 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q341 q342 q27
                                     have q344 := @RankCircuits.Cash.Proof.both ℝ _ q143 q144 q326 q331 q94 RankCircuits.Cash.Proof.z q94 q340 q343 (@RankCircuits.Cash.Proof.azr ℝ q4 q94)
                                     have q345 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q146 q334 q344
                                     have q346 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q348 := fun (q1 : (¬0 < 1 - q2 ^ 40 :)) => have q30 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q29 (@RankCircuits.Cash.Proof.negLT ℝ _ _ _ q1) :);
                                       have q33 := (RankCircuits.Cash.L.negD _ _ 5 q32 (RankCircuits.Cash.L.packD _ _ q30) :); have q35 := (fun (q3 : RankCircuits.Cash.L.D q7 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _
                                       (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) q8 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                       (@RankCircuits.Cash.Proof.azr ℝ q4 q7) _ 1 5 _ (@RankCircuits.Cash.L.topD ℝ _ _) (RankCircuits.Cash.L.packD _ _ q9) (RankCircuits.Cash.L.negD _ _ 6 q28 q33) q3 rfl :);
                                       have q36 := (@RankCircuits.Cash.L.unpackD ℝ q4 q7 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q35) :);
                                       have q347 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q36 q345 q346 :); (RankCircuits.Cash.Proof.hfalse q347 :)
                                     exact Classical.byContradiction q348)

namespace Target

variable {e} {Z : Sector (I e)} (T : Target e Z)

def A (k : T.Key) := (T.Ry/T.Rx k) ^ (dim (I e)+1) / t e ^ dim (I e)

set_option maxHeartbeats 4000000 in
theorem Amin (k : T.Key) : t e ≤ T.A k := by
  rw [A, le_div_iff₀ (pow_pos (t_pos e) _), ← pow_succ']
  apply pow_le_pow_left₀ (t_pos e).le
  refine le_trans ?_ (T.ratio_min k)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := e.s
   let q3 := q2⁻¹
   let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q6 := RankCircuits.Cash.Proof.pre q3 100 RankCircuits.Cash.Proof.eps
   let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
   let q8 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps
   let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
   let q10 := RankCircuits.Cash.Proof.pre q3 300 RankCircuits.Cash.Proof.eps
   let q11 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   let q12 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q11) 1 RankCircuits.Cash.Proof.eps
   let q13 := RankCircuits.Cash.Proof.node q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
   have q14 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q7
   have q15 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q11
   have q17 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
   have q18 := RankCircuits.Cash.Proof.preB q3 _ _ _ 150 150 q17
   have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
   let q21 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 150 RankCircuits.Cash.Proof.eps)
   have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 75 75 q17) rfl
   let q24 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 75 RankCircuits.Cash.Proof.eps)
   have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 74 1 q17) rfl
   let q27 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 74 RankCircuits.Cash.Proof.eps)
   have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 37 37 q17) rfl
   let q30 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 37 RankCircuits.Cash.Proof.eps)
   have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 36 1 q17) rfl
   let q33 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 36 RankCircuits.Cash.Proof.eps)
   have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 18 18 q17) rfl
   let q36 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 18 RankCircuits.Cash.Proof.eps)
   have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 9 9 q17) rfl
   let q39 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 9 RankCircuits.Cash.Proof.eps)
   have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 8 1 q17) rfl
   let q42 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 8 RankCircuits.Cash.Proof.eps)
   have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 4 q17) rfl
   let q45 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 4 RankCircuits.Cash.Proof.eps)
   have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q17) rfl
   let q48 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps)
   have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q17) rfl
   have q51 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q5 q2)
   let q57 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q59 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q58
   have q60 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q57)
   have q61 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q59 q60
   have q63 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ q5) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (ssmall e))
   have q64 := RankCircuits.Cash.L.negD _ _ 1 q58 (RankCircuits.Cash.L.packD _ _ q63)
   have q66 := fun (q56 : q2 ≤ 0) => have q62 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q61 q56 :); have q65 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q62) q64 :);
     (RankCircuits.Cash.L.botD _ q65 :)
   have q67 := fun (q50 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps)) 6) => have q55 := (fun (q52 : 0 < q2⁻¹) =>
     have q53 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q2 q2 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)
     (@RankCircuits.Cash.Proof.normAtom ℝ _ q2) (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _))
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) q52 :); have q54 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q53) q50 :); (RankCircuits.Cash.L.botD _ q54 :) :); (Or.elim (And.left (And.right q51)) q55 q66 :)
   have q69 := fun (q47 : RankCircuits.Cash.L.D q48 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q49 _ _ _ (RankCircuits.Cash.L.refute _ _ q67) (RankCircuits.Cash.L.refute _ _ q67) q47 rfl
   have q71 := fun (q44 : RankCircuits.Cash.L.D q45 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q46 _ _ _ (RankCircuits.Cash.L.refute _ _ q69) (RankCircuits.Cash.L.refute _ _ q69) q44 rfl
   have q73 := fun (q41 : RankCircuits.Cash.L.D q42 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q43 _ _ _ (RankCircuits.Cash.L.refute _ _ q71) (RankCircuits.Cash.L.refute _ _ q71) q41 rfl
   have q75 := fun (q38 : RankCircuits.Cash.L.D q39 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q40 _ _ _ (RankCircuits.Cash.L.refute _ _ q73) (RankCircuits.Cash.L.refute _ _ q67) q38 rfl
   have q77 := fun (q35 : RankCircuits.Cash.L.D q36 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q37 _ _ _ (RankCircuits.Cash.L.refute _ _ q75) (RankCircuits.Cash.L.refute _ _ q75) q35 rfl
   have q79 := fun (q32 : RankCircuits.Cash.L.D q33 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q34 _ _ _ (RankCircuits.Cash.L.refute _ _ q77) (RankCircuits.Cash.L.refute _ _ q77) q32 rfl
   have q81 := fun (q29 : RankCircuits.Cash.L.D q30 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q31 _ _ _ (RankCircuits.Cash.L.refute _ _ q79) (RankCircuits.Cash.L.refute _ _ q67) q29 rfl
   have q83 := fun (q26 : RankCircuits.Cash.L.D q27 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ _ _ (RankCircuits.Cash.L.refute _ _ q81) (RankCircuits.Cash.L.refute _ _ q81) q26 rfl
   have q85 := fun (q23 : RankCircuits.Cash.L.D q24 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q25 _ _ _ (RankCircuits.Cash.L.refute _ _ q83) (RankCircuits.Cash.L.refute _ _ q67) q23 rfl
   have q87 := fun (q20 : RankCircuits.Cash.L.D q21 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q22 _ _ _ (RankCircuits.Cash.L.refute _ _ q85) (RankCircuits.Cash.L.refute _ _ q85) q20 rfl
   have q89 := fun (q16 : RankCircuits.Cash.L.D q11 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q19 _ _ _ (RankCircuits.Cash.L.refute _ _ q87) (RankCircuits.Cash.L.refute _ _ q87) q16 rfl
   have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q17) rfl
   have q91 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q3 1 _ q48 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q49)
     (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q90
   have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 3 q17) rfl
   have q93 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q91 q92
   have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 6 q17) rfl
   have q95 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q93 q94
   have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 12 12 q17) rfl
   have q97 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q95 q96
   have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 24 1 q17) rfl
   have q99 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q97 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q98
   have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 25 25 q17) rfl
   have q101 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q99 q100
   have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 50 50 q17) rfl
   have q103 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q101 q102
   have q104 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q3 1 _ q48 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3)) q49) q46
   have q105 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q104 q43
   have q106 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q105 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q40
   have q107 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q106 q37
   have q108 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q107 q34
   have q109 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q108 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q31
   have q110 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q109 q28
   have q111 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q110 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q25
   have q112 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q111 q22
   have q113 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q112 q19
   have q114 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q115 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q103 (RankCircuits.Cash.Proof.normNeg _ _ _ q113 q114) (@RankCircuits.Cash.Proof.ajs ℝ _ q7 _)
   have q117 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q118 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q119 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
   have q120 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q117 q118 q119
   have q122 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q123 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q114 q122 q119
   let q128 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q24) 1 RankCircuits.Cash.Proof.eps
   let q129 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q128
   let q130 := RankCircuits.Cash.Proof.pre (Real.log q3) 1 RankCircuits.Cash.Proof.eps
   let q131 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q130
   let q132 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q27) 1 RankCircuits.Cash.Proof.eps
   let q133 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q129 q131) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q132)
   have q134 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q27
   have q135 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q24
   have q136 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Real.log q3)
   have q137 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q136
   let q138 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q132
   let q139 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q130
   have q140 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q130 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q141 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q140 (@RankCircuits.Cash.Proof.azr ℝ q5 q129)
   have q142 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q132 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q143 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q129 q131) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q132) q139 q138 q129 RankCircuits.Cash.Proof.z q129 q141 q142 (@RankCircuits.Cash.Proof.azr ℝ q5 q129)
   have q144 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q134 q137 q135 q25 (@RankCircuits.Cash.Proof.ajs ℝ q5 q138 q139) q143
   have q145 := @RankCircuits.Cash.L.weaken ℝ _ q24 1 3 rfl (RankCircuits.Cash.L.refute _ _ q85)
   have q147 := fun (q127 : RankCircuits.Cash.L.D q133 3) => RankCircuits.Cash.L.orClash _ _ _ _ q144 q145 q127
   have q148 := @RankCircuits.Cash.L.unpackD ℝ q5 q133 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q147)
   have q149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q132) (@Eq.refl Bool true)
   have q150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q128) (@Eq.refl Bool true)
   have q151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q130) rfl
   let q152 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q128
   let q153 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q130
   have q154 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q150 q151 (@RankCircuits.Cash.Proof.aj ℝ q5 q152 q153)
   let q155 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q132
   have q156 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q152 q153) q155
   have q157 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q154 q149 q156
   have q158 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q2))
   have q159 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q130 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q160 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Real.log q2)
   let q161 := RankCircuits.Cash.Proof.pre (Real.log q2) 1 RankCircuits.Cash.Proof.eps
   have q162 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q161 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q163 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q161
   have q164 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q160 q162) (RankCircuits.Cash.Proof.normNeg _ _ _ q136 q159) (@RankCircuits.Cash.Proof.ajs ℝ q5 q163 q131)
   have q165 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q164 q158
   have q166 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q161 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q167 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q140 q166 q119
   have q168 := RankCircuits.Cash.L.negD _ _ 4 q167 (RankCircuits.Cash.L.packD _ _ q165)
   let q169 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q161
   have q170 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q139 q169) RankCircuits.Cash.Proof.Kind.eq q168
   have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨200, 0, 0⟩) (⟨200, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q130) rfl
   have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨200, 0, 0⟩) (⟨200, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q161) rfl
   have q173 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q171 q172 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q174 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 12 RankCircuits.Cash.Proof.eps)
   have q175 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q174
   let q176 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 24 RankCircuits.Cash.Proof.eps)
   have q177 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q176
   let q178 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q174) 1 RankCircuits.Cash.Proof.eps
   have q179 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q178 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q180 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q178 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q181 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q176) 1 RankCircuits.Cash.Proof.eps
   let q182 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q181
   have q183 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q180 (@RankCircuits.Cash.Proof.azr ℝ q5 q182)
   have q184 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q175 q177 q96 q179 q183
   have q185 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q184)
   have q186 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q181) (@Eq.refl Bool true)
   have q187 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q178) (@Eq.refl Bool true)
   let q188 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q181
   have q189 := @RankCircuits.Cash.Proof.aj ℝ q5 q188 (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q178)
   have q190 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q186 q187 q189
   let q191 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 6 RankCircuits.Cash.Proof.eps)
   have q192 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q191
   let q193 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q191) 1 RankCircuits.Cash.Proof.eps
   have q194 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q193 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q195 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q193 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q196 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q178)
   have q197 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q195 q196
   have q198 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q192 q175 q94 q194 q197
   have q199 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q198)
   have q200 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q178) rfl
   have q201 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q193) (@Eq.refl Bool true)
   let q202 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q193
   have q203 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q178) q202
   have q204 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q200 q201 q203
   have q205 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q185 q190) (RankCircuits.Cash.Proof.heqMul _ _ _ q199 q204) (@RankCircuits.Cash.Proof.right0 ℝ _ _ q202 _ q188 _
     (@RankCircuits.Cash.Proof.left1 ℝ _ q188 _ _ _ q188 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q178 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q188)) (@RankCircuits.Cash.Proof.aj ℝ _ q188 q202))
   have q206 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q170 q173) q205 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q188 q202 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q188) (@RankCircuits.Cash.Proof.aj ℝ _ _ q202)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q207 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q130 (⟨0, 4, 0⟩) (⟨200, 0, 0⟩) (⟨196, 0, 0⟩) rfl
   let q208 := RankCircuits.Cash.Proof.leaf ⟨196, 0, 0⟩ q130
   have q209 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q207 (@RankCircuits.Cash.Proof.aj ℝ q5 q208 q188)
   let q210 := RankCircuits.Cash.Proof.node q208 q188
   have q211 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q209 (@RankCircuits.Cash.Proof.aj ℝ q5 q152 q210)
   let q212 := RankCircuits.Cash.Proof.node q152 q210
   let q213 := RankCircuits.Cash.Proof.node q202 q155
   have q214 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q211 (@RankCircuits.Cash.Proof.ajs ℝ q5 q155 q202) (@RankCircuits.Cash.Proof.aj ℝ q5 q212 q213)
   let q215 := RankCircuits.Cash.Proof.leaf ⟨200, 0, 0⟩ q161
   have q216 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q212 q213) q215
   have q217 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q214 q216
   have q218 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q148 q157) q206 q217
   let q220 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q39) 1 RankCircuits.Cash.Proof.eps
   let q221 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q42) 1 RankCircuits.Cash.Proof.eps
   let q222 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q221
   let q223 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q139 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q220)) q222
   have q224 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q42
   have q225 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q39
   have q226 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q221 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q227 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q220
   have q228 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q140 (@RankCircuits.Cash.Proof.azl ℝ q5 q227)
   have q229 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q228 q226 (@RankCircuits.Cash.Proof.azr ℝ q5 q227)
   have q230 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q224 q137 q225 q40 (@RankCircuits.Cash.Proof.ajs ℝ q5 q222 q139) q229
   have q231 := @RankCircuits.Cash.L.weaken ℝ _ q39 1 3 rfl (RankCircuits.Cash.L.refute _ _ q75)
   have q232 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q221 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q233 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q220 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q234 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q159 q233 q119
   have q235 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q234 q232 q119
   have q237 := fun (q219 : RankCircuits.Cash.L.D q223 3) => RankCircuits.Cash.L.orClash _ _ _ _ q230 q231 (RankCircuits.Cash.L.negD _ _ _ q235 q219)
   have q238 := @RankCircuits.Cash.L.unpackD ℝ q5 q223 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q237)
   have q239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q221) rfl
   have q240 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q130) rfl
   have q241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q220) rfl
   have q242 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q240 q241 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q243 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q220
   let q244 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q221
   have q245 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q130) q243) q244
   have q246 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q242 q239 q245
   have q247 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 17856⟩) rfl
   have q248 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q249 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q250 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl
   have q251 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨15625, 0, 0⟩) rfl
   have q252 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q252 rfl
   have q254 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q255 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q254 (@Eq.refl Bool true)
   have q256 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 248776, 0⟩)
     (⟨248776, 0, 0⟩) rfl
   have q257 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q258 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q256 q257
   have q259 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q248 q249 q250 q251 q253 q255 q258 (@Eq.refl Bool true)
   have q260 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q261 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q260 rfl
   have q262 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q263 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q262 (@Eq.refl Bool true)
   have q264 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q265 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q263 q261 q264
   have q266 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q247 q265 (RankCircuits.Cash.L.packD _ _ q259)
   have q267 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q266
   have q268 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨200, 0, 0⟩) rfl
   have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨200, 0, 0⟩) (⟨0, 49755200, 17856⟩) q260 rfl
   have q270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨200, 0, 0⟩) (⟨200, 0, 0⟩) q262 rfl
   have q271 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨200, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 49755200, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q272 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q270 q269 q271
   have q273 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q267 q268 q272
   let q275 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 25 RankCircuits.Cash.Proof.eps)
   let q276 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q275) 1 RankCircuits.Cash.Proof.eps
   let q277 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q139 q182) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q276)
   have q278 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q275
   have q279 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q181 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q280 := @RankCircuits.Cash.Proof.both ℝ _ q131 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q181) q139 q182 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q140 q279 q119
   let q281 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q276
   have q282 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q280 (@RankCircuits.Cash.Proof.azl ℝ q5 q281)
   have q283 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q177 q137 q278 q98 (@RankCircuits.Cash.Proof.ajs ℝ q5 q182 q139) q282
   let q289 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 3 RankCircuits.Cash.Proof.eps)
   have q291 := fun (q288 : RankCircuits.Cash.L.D q289 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q90 _ _ _ (RankCircuits.Cash.L.refute _ _ q69) (RankCircuits.Cash.L.refute _ _ q67) q288 rfl
   have q293 := fun (q287 : RankCircuits.Cash.L.D q191 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q92 _ _ _ (RankCircuits.Cash.L.refute _ _ q291) (RankCircuits.Cash.L.refute _ _ q291) q287 rfl
   have q295 := fun (q286 : RankCircuits.Cash.L.D q174 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q94 _ _ _ (RankCircuits.Cash.L.refute _ _ q293) (RankCircuits.Cash.L.refute _ _ q293) q286 rfl
   have q297 := fun (q285 : RankCircuits.Cash.L.D q176 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q96 _ _ _ (RankCircuits.Cash.L.refute _ _ q295) (RankCircuits.Cash.L.refute _ _ q295) q285 rfl
   have q299 := fun (q284 : RankCircuits.Cash.L.D q275 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q98 _ _ _ (RankCircuits.Cash.L.refute _ _ q297) (RankCircuits.Cash.L.refute _ _ q67) q284 rfl
   have q300 := @RankCircuits.Cash.L.weaken ℝ _ q275 1 3 rfl (RankCircuits.Cash.L.refute _ _ q299)
   have q301 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q276 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q302 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q181 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q303 := @RankCircuits.Cash.Proof.both ℝ _ q139 q182 q131 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q181) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q159 q302 q119
   have q304 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q303 q301 q119
   have q306 := fun (q274 : RankCircuits.Cash.L.D q277 3) => RankCircuits.Cash.L.orClash _ _ _ _ q283 q300 (RankCircuits.Cash.L.negD _ _ _ q304 q274)
   have q307 := @RankCircuits.Cash.L.unpackD ℝ q5 q277 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q306)
   have q308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q276) rfl
   have q309 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q130) rfl
   have q310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q181) rfl
   let q311 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q130
   let q312 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q181
   have q313 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q309 q310 (@RankCircuits.Cash.Proof.aj ℝ q5 q311 q312)
   let q314 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q276
   have q315 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q311 q312) q314
   have q316 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q313 q308 q315
   have q317 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q273 (RankCircuits.Cash.Proof.heqMul _ _ _ q307 q316) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ q314 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q314) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q318 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q130 (⟨0, 32, 0⟩) (⟨4, 0, 0⟩) (⟨0, 28, 0⟩) rfl
   let q319 := RankCircuits.Cash.Proof.leaf ⟨0, 28, 0⟩ q130
   have q320 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q318 (@RankCircuits.Cash.Proof.aj ℝ q5 q319 q312)
   let q321 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨200, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q314
   let q322 := RankCircuits.Cash.Proof.node q319 q312
   let q323 := RankCircuits.Cash.Proof.node q243 q321
   have q324 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q320 (@RankCircuits.Cash.Proof.aj ℝ q5 q243 q321) (@RankCircuits.Cash.Proof.aj ℝ q5 q322 q323)
   have q325 := @RankCircuits.Cash.Proof.aj ℝ q5 q244 (RankCircuits.Cash.Proof.leaf ⟨0, 49755200, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q326 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q322 q323) (RankCircuits.Cash.Proof.node q244 (RankCircuits.Cash.Proof.leaf ⟨0, 49755200, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have q327 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q324 q325 q326
   have q328 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q238 q246) q317 q327
   have q329 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl
   have q330 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q21
   have q331 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q128 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q332 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q128 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q333 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q21) 1 RankCircuits.Cash.Proof.eps
   let q334 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q333
   have q335 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q332 (@RankCircuits.Cash.Proof.azl ℝ q5 q334)
   have q336 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q135 q330 q22 q331 q335
   have q337 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q333 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q338 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q332 q337 q119
   have q339 := RankCircuits.Cash.L.negD _ _ 4 q338 (RankCircuits.Cash.L.packD _ _ q336)
   have q340 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q128) rfl
   have q341 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q333) rfl
   let q342 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q333
   have q343 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q340 q341 (@RankCircuits.Cash.Proof.aj ℝ q5 q129 q342)
   have q344 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q329 q343 q339
   have q345 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q129 q342) RankCircuits.Cash.Proof.Kind.eq q344
   have q346 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q128) rfl
   have q347 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q333) rfl
   let q348 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q128
   let q349 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q333
   have q350 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q346 q347 (@RankCircuits.Cash.Proof.aj ℝ q5 q348 q349)
   have q351 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q289
   let q352 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q289) 1 RankCircuits.Cash.Proof.eps
   have q353 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q352 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q354 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q352 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q355 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q193)
   have q356 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q354 q355
   have q357 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q351 q192 q92 q353 q356
   have q358 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q357)
   have q359 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q193) rfl
   have q360 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 16, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q352) (@Eq.refl Bool true)
   let q361 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q193
   let q362 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q352
   have q363 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q359 q360 (@RankCircuits.Cash.Proof.aj ℝ q5 q361 q362)
   have q364 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q30
   let q365 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q30) 1 RankCircuits.Cash.Proof.eps
   have q366 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q365 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q367 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q365 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q368 := @RankCircuits.Cash.Proof.left1 ℝ _ q138 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q365) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q365) RankCircuits.Cash.Proof.z q138 q367 (@RankCircuits.Cash.Proof.azr ℝ q5 q138)
   have q369 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q364 q134 q28 q366 q368
   have q370 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q369)
   have q371 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q132) rfl
   have q372 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q365) (@Eq.refl Bool true)
   let q373 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q132
   let q374 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q365
   have q375 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q371 q372 (@RankCircuits.Cash.Proof.aj ℝ q5 q373 q374)
   have q376 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q358 q363) (RankCircuits.Cash.Proof.heqMul _ _ _ q370 q375) (@RankCircuits.Cash.Proof.both ℝ _ q361 q362 q373 q374 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q361 q373) (@RankCircuits.Cash.Proof.aj ℝ _ q362 q374) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q377 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q36
   have q378 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q33
   let q379 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q36) 1 RankCircuits.Cash.Proof.eps
   have q380 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q379 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q381 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q379 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q382 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q33) 1 RankCircuits.Cash.Proof.eps
   let q383 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q382
   have q384 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q381 (@RankCircuits.Cash.Proof.azr ℝ q5 q383)
   have q385 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q377 q378 q34 q380 q384
   have q386 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q385)
   have q387 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q382) (@Eq.refl Bool true)
   have q388 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q379) (@Eq.refl Bool true)
   let q389 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q382
   let q390 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q379
   have q391 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q387 q388 (@RankCircuits.Cash.Proof.aj ℝ q5 q389 q390)
   have q392 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q376 (RankCircuits.Cash.Proof.heqMul _ _ _ q386 q391) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q389 q390 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q389)
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ q390) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q393 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q345 q350) q392 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q348 q349 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q349 _) (@RankCircuits.Cash.Proof.aj ℝ _ q348 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q394 := RankCircuits.Cash.Proof.node q349 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q361 q373) q389)
   let q395 := RankCircuits.Cash.Proof.node q348 q322
   let q396 := RankCircuits.Cash.Proof.node q323 q394
   have q397 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q322 q348) (@RankCircuits.Cash.Proof.aj ℝ q5 q323 q394) (@RankCircuits.Cash.Proof.aj ℝ q5 q395 q396)
   have q398 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 49755200, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q374
   let q399 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 49755200, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q374
   have q400 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q398 (@RankCircuits.Cash.Proof.aj ℝ q5 q362 q399)
   let q401 := RankCircuits.Cash.Proof.node q390 q244
   let q402 := RankCircuits.Cash.Proof.node q362 q399
   have q403 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q244 q390) q400 (@RankCircuits.Cash.Proof.aj ℝ q5 q401 q402)
   have q404 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q395 q396) (RankCircuits.Cash.Proof.node q401 q402)
   have q405 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q397 q403 q404
   have q406 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q328 q393 q405
   have q407 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q193 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
   have q408 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q132 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q409 := @RankCircuits.Cash.Proof.both ℝ _ q202 q155 q361 q373 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q407 q408 q119
   have q410 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.node q361 q373) q389 q213 RankCircuits.Cash.Proof.z q389 q409 (@RankCircuits.Cash.Proof.azl ℝ q5 q389)
   have q411 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q410 (@RankCircuits.Cash.Proof.aj ℝ q5 q349 q389)
   let q412 := RankCircuits.Cash.Proof.node q349 q389
   have q413 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q411 (@RankCircuits.Cash.Proof.aj ℝ q5 q323 q412)
   have q414 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q128 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q415 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q130 (⟨196, 0, 0⟩) (⟨0, 28, 0⟩) (⟨168, 0, 0⟩) rfl
   have q416 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q181 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   let q417 := RankCircuits.Cash.Proof.leaf ⟨168, 0, 0⟩ q130
   have q418 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q415 q416 (@RankCircuits.Cash.Proof.azr ℝ q5 q417)
   have q419 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q414 q418 (@RankCircuits.Cash.Proof.azl ℝ q5 q417)
   have q420 := @RankCircuits.Cash.Proof.aj ℝ q5 q417 (RankCircuits.Cash.Proof.node q323 q412)
   have q421 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q419 q413 q420
   have q422 := @RankCircuits.Cash.Proof.aj ℝ q5 q215 (RankCircuits.Cash.Proof.leaf ⟨0, 49755200, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   let q423 := RankCircuits.Cash.Proof.node q215 (RankCircuits.Cash.Proof.leaf ⟨0, 49755200, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q424 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q422 (@RankCircuits.Cash.Proof.aj ℝ q5 q423 q374)
   let q425 := RankCircuits.Cash.Proof.node q423 q374
   have q426 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q424 (@RankCircuits.Cash.Proof.aj ℝ q5 q362 q425)
   have q427 := @RankCircuits.Cash.Proof.aj ℝ q5 q401 (RankCircuits.Cash.Proof.node q362 q425)
   have q428 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q426 q427
   have q429 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q421 q428 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q430 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q218 q406 q429
   have q431 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q220 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q432 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q220 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q433 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q379)
   have q434 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q432 q433
   have q435 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q225 q377 q37 q431 q434
   have q436 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q379 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q437 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q220) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q379) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q220) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q379) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q432 q436 q119
   have q438 := RankCircuits.Cash.L.negD _ _ 4 q437 (RankCircuits.Cash.L.packD _ _ q435)
   have q439 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q220) rfl
   have q440 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q379) rfl
   let q441 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q379
   have q442 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q439 q440 (@RankCircuits.Cash.Proof.aj ℝ q5 q227 q441)
   have q443 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q329 q442 q438
   have q444 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q227 q441) RankCircuits.Cash.Proof.Kind.eq q443
   have q445 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q220) rfl
   have q446 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q379) rfl
   let q447 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q220
   let q448 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q379
   have q449 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q445 q446 (@RankCircuits.Cash.Proof.aj ℝ q5 q447 q448)
   have q450 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q276 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q451 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 50 RankCircuits.Cash.Proof.eps)
   have q452 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q451
   have q453 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q276 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q454 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q451) 1 RankCircuits.Cash.Proof.eps
   let q455 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q454
   have q456 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q453 (@RankCircuits.Cash.Proof.azl ℝ q5 q455)
   have q457 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q278 q452 q100 q450 q456
   have q458 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q454 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q459 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q453 q458 q119
   have q460 := RankCircuits.Cash.L.negD _ _ 4 q459 (RankCircuits.Cash.L.packD _ _ q457)
   have q461 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q276) rfl
   have q462 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q454) rfl
   have q463 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q461 q462 (@RankCircuits.Cash.Proof.aj ℝ _ q281 _)
   have q464 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q329 q463 q460
   have q465 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q281 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q454)) RankCircuits.Cash.Proof.Kind.eq q464
   have q466 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q276) rfl
   have q467 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q454) rfl
   have q468 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q466 q467 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q469 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q444 q449) (RankCircuits.Cash.Proof.heqMul _ _ _ q465 q468) (@RankCircuits.Cash.Proof.both ℝ _ q447 q448 _ _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q447 _) (@RankCircuits.Cash.Proof.aj ℝ _ q448 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q470 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q454 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q471 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q454 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q472 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q454
   have q473 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q454) q9 q472 RankCircuits.Cash.Proof.z q9 q471 (@RankCircuits.Cash.Proof.azl ℝ q5 q9)
   have q474 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q452 q14 q102 q470 q473
   have q475 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q476 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q471 q475 q119
   have q477 := RankCircuits.Cash.L.negD _ _ 4 q476 (RankCircuits.Cash.L.packD _ _ q474)
   have q478 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q454) rfl
   have q479 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
   have q480 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q478 q479 (@RankCircuits.Cash.Proof.aj ℝ _ q455 _)
   have q481 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q329 q480 q477
   have q482 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q455 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q8)) RankCircuits.Cash.Proof.Kind.eq q481
   have q483 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q454) rfl
   have q484 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
   have q485 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q483 q484 (@RankCircuits.Cash.Proof.aj ℝ _ q472 _)
   have q486 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q48
   have q487 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q45
   let q488 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q48) 1 RankCircuits.Cash.Proof.eps
   have q489 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q488 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q490 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q488 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q491 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q45) 1 RankCircuits.Cash.Proof.eps
   let q492 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q491
   have q493 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q490 (@RankCircuits.Cash.Proof.azr ℝ q5 q492)
   have q494 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q486 q487 q46 q489 q493
   have q495 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q494)
   have q496 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q491) (@Eq.refl Bool true)
   have q497 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨64, 0, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q488) rfl
   let q498 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q488
   have q499 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q491) q498
   have q500 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q496 q497 q499
   have q501 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q482 q485) (RankCircuits.Cash.Proof.heqMul _ _ _ q495 q500) (@RankCircuits.Cash.Proof.right0 ℝ _ _ q498 _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ q472 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q472 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q498))
   have q502 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q491 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q503 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q491 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q504 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q491) q222 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q491) RankCircuits.Cash.Proof.z q222 q503 (@RankCircuits.Cash.Proof.azl ℝ q5 q222)
   have q505 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q487 q224 q43 q502 q504
   have q506 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q503 q232 q119
   have q507 := RankCircuits.Cash.L.negD _ _ 4 q506 (RankCircuits.Cash.L.packD _ _ q505)
   have q508 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q491) rfl
   have q509 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q221) rfl
   let q510 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q221
   have q511 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q508 q509 (@RankCircuits.Cash.Proof.aj ℝ q5 q492 q510)
   have q512 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q329 q511 q507
   have q513 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q492 q510) RankCircuits.Cash.Proof.Kind.eq q512
   have q514 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q491) rfl
   have q515 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q221) rfl
   let q516 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q221
   have q517 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q491) q516
   have q518 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q514 q515 q517
   have q519 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q491 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
   let q520 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8
   have q521 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q519 (@RankCircuits.Cash.Proof.azr ℝ q5 q520)
   have q522 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q521 (@RankCircuits.Cash.Proof.aj ℝ q5 q520 q516)
   let q523 := RankCircuits.Cash.Proof.node q520 q516
   have q524 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q522 (@RankCircuits.Cash.Proof.aj ℝ q5 q472 q523)
   have q525 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q472 q523) q498
   have q526 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q524 q525
   have q527 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q501 (RankCircuits.Cash.Proof.heqMul _ _ _ q513 q518) q526
   have q528 := @RankCircuits.Cash.Proof.left1 ℝ _ q448 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q454) q472 RankCircuits.Cash.Proof.z q448 q471 (@RankCircuits.Cash.Proof.azr ℝ q5 q448)
   have q529 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q528 (@RankCircuits.Cash.Proof.aj ℝ q5 q448 q523)
   let q530 := RankCircuits.Cash.Proof.node q448 q523
   have q531 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q529 (@RankCircuits.Cash.Proof.aj ℝ q5 q530 q498)
   let q532 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q276
   have q533 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q447 q532) (RankCircuits.Cash.Proof.node q530 q498)
   have q534 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q531 q533
   have q535 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q469 q527 q534
   have q536 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q333 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q537 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q333 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q538 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   have q539 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q537 (@RankCircuits.Cash.Proof.azl ℝ q5 q538)
   have q540 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q330 q15 q19 q536 q539
   have q541 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q542 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q537 q541 q119
   have q543 := RankCircuits.Cash.L.negD _ _ 4 q542 (RankCircuits.Cash.L.packD _ _ q540)
   have q544 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q333) rfl
   have q545 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q12) rfl
   have q546 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q544 q545 (@RankCircuits.Cash.Proof.aj ℝ _ q334 _)
   have q547 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q329 q546 q543
   have q548 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q334 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q12)) RankCircuits.Cash.Proof.Kind.eq q547
   have q549 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q333) rfl
   have q550 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q12) rfl
   have q551 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q549 q550 (@RankCircuits.Cash.Proof.aj ℝ _ _ q538)
   let q553 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q488
   let q554 := RankCircuits.Cash.Proof.node q139 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q352) q553)
   have q555 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q488 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q556 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q352
   have q557 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q555 (@RankCircuits.Cash.Proof.azr ℝ q5 q556)
   have q558 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q140 q557 (@RankCircuits.Cash.Proof.azl ℝ q5 q556)
   have q559 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q486 q137 q351 q90 (@RankCircuits.Cash.Proof.ajs ℝ q5 q553 q139) q558
   have q560 := @RankCircuits.Cash.L.weaken ℝ _ q289 1 3 rfl (RankCircuits.Cash.L.refute _ _ q291)
   have q561 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q352 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q562 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q488 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q563 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q352) q553 q556 (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q488) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q561 q562 q119
   have q564 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q159 q563 q119
   have q566 := fun (q552 : RankCircuits.Cash.L.D q554 3) => RankCircuits.Cash.L.orClash _ _ _ _ q559 q560 (RankCircuits.Cash.L.negD _ _ _ q564 q552)
   have q567 := @RankCircuits.Cash.L.unpackD ℝ q5 q554 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q566)
   have q568 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q130) rfl
   have q569 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q352) rfl
   have q570 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q488) rfl
   let q571 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q352
   let q572 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q488
   have q573 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q569 q570 (@RankCircuits.Cash.Proof.aj ℝ q5 q571 q572)
   have q574 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q130) (RankCircuits.Cash.Proof.node q571 q572)
   have q575 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q568 q573 q574
   have q576 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q548 q551) (RankCircuits.Cash.Proof.heqMul _ _ _ q567 q575) (@RankCircuits.Cash.Proof.both ℝ _ _ q538 _ _ _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.right0 ℝ _ q571 q572 q538 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q538 q571) (@RankCircuits.Cash.Proof.aj ℝ _ _ q572)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q577 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q130 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q578 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q130 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q579 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q130) q553 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q130) RankCircuits.Cash.Proof.z q553 q578 (@RankCircuits.Cash.Proof.azl ℝ q5 q553)
   have q580 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q137 q486 q49 q577 q579
   have q581 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q578 q562 q119
   have q582 := RankCircuits.Cash.L.negD _ _ 4 q581 (RankCircuits.Cash.L.packD _ _ q580)
   have q583 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q130) rfl
   have q584 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q488) rfl
   have q585 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q583 q584 (@RankCircuits.Cash.Proof.aj ℝ _ q139 _)
   have q586 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q329 q585 q582
   have q587 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q139 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q488)) RankCircuits.Cash.Proof.Kind.eq q586
   have q588 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 192, 0⟩) (⟨0, 192, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q130) rfl
   have q589 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 192, 0⟩) (⟨96, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q488) rfl
   have q590 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q588 q589 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q591 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q130 (⟨32, 0, 0⟩) (⟨0, 192, 0⟩) (⟨0, 160, 0⟩) rfl
   let q592 := RankCircuits.Cash.Proof.leaf ⟨0, 160, 0⟩ q130
   let q593 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q333
   have q594 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q591 (@RankCircuits.Cash.Proof.aj ℝ q5 q592 q593)
   have q595 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q488 (⟨32, 0, 0⟩) (⟨96, 0, 0⟩) (⟨128, 0, 0⟩) rfl
   let q596 := RankCircuits.Cash.Proof.node q538 q571
   let q597 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q488
   have q598 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q595 (@RankCircuits.Cash.Proof.aj ℝ q5 q596 q597)
   let q599 := RankCircuits.Cash.Proof.node q596 q597
   have q600 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q592 q593) q599
   have q601 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q594 q598 q600
   have q602 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q576 (RankCircuits.Cash.Proof.heqMul _ _ _ q587 q590) q601
   have q603 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
   have q604 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q605 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
   have q606 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q604 q605
   have q607 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q248 q606)
   have q608 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q17 rfl
   have q609 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q260 rfl
   have q610 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q608 q609 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q611 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q603 q610 q607
   have q612 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q611
   have q613 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨427504694996232486039, 0, 2232124999⟩) rfl
   have q614 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨427504694996232486039, 0, 2232124999⟩) (⟨427504694996232486039, 0, 2232124999⟩) q17 rfl
   have q615 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨427504694996232486039, 0, 2232124999⟩) (⟨0, 4934071160224800, 17856⟩) q260 rfl
   have q616 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q614 q615 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q617 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q612 q613 q616
   have q619 := @RankCircuits.Cash.L.linkOne ℝ q5 RankCircuits.Cash.L.Rules.realLaw
   have q620 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl
   have q621 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q17 rfl
   have q622 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
     (⟨6, 0, 0⟩) rfl
   have q623 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl
   have q624 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q17 rfl
   have q625 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨3, 0, 0⟩) rfl
   have q626 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q17 rfl
   have q627 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨2, 0, 0⟩) rfl
   have q628 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q248 q248 q250 q250 q626 q627
   have q629 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q628 q248 q623 q250 q624 q625
   have q630 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q629 q629 q620 q620 q621 q622
   have q631 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨64, 0, 0⟩) rfl
   have q632 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q17 rfl
   have q633 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q630 q249 q631 q251 q632 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q634 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999⟩) rfl
   have q635 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1000000, 0, 0⟩) rfl
   have q636 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
   have q637 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
   have q638 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q639 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q638 q637 q119
   have q640 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q619 q633 q634 q635 q636 q639
   have q641 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q17 rfl
   have q642 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q643 := RankCircuits.Cash.L.posScaleD _ _ _ _ q634 q641 q642
   have q644 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
   have q645 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q17 rfl
   have q646 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 1000000) q645
   have q647 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q646 q641
   have q648 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 1000000) q647
   have q649 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q648 q59 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q650 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q649 (And.right (ssmall e))
   have q651 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q57) rfl
   have q652 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q636 q651 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q653 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q635 q652 (RankCircuits.Cash.L.packD _ _ q650)
   have q654 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q655 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q57 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
   have q656 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q654 q655 q119
   have q657 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q17 rfl
   have q658 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q57) rfl
   have q659 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q657 q658 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q660 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q634 q659 (RankCircuits.Cash.L.negD _ _ _ q656 q653)
   have q661 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q160
   have q662 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
   have q663 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q57)
   have q664 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q662 q663
   have q665 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q666 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
   have q667 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q666 (@RankCircuits.Cash.Proof.azr ℝ q5 q169)
   have q668 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q665 q667 (@RankCircuits.Cash.Proof.azl ℝ q5 q169)
   have q670 := fun (q618 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q169 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q661 q640 q664 q668 1 _ _ _ (RankCircuits.Cash.L.packD _ _ q63) q643 q660 q618 (@Eq.refl Bool true)
   have q671 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q665 (@RankCircuits.Cash.Proof.both ℝ _ q169 _ q163 _ _ _ _ q162 q666 q119) q119
   have q672 := RankCircuits.Cash.L.negD _ _ _ q671 (RankCircuits.Cash.L.refute _ _ q670)
   have q673 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q163 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) RankCircuits.Cash.Proof.Kind.ge q672
   have q674 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨200, 0, 0⟩) (⟨0, 200, 0⟩) q262 rfl
   have q675 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨200, 0, 0⟩) (⟨0, 200, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q161) rfl
   have q676 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨200, 0, 0⟩) (⟨0, 1200, 0⟩) q260 rfl
   have q677 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q675 q676 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q678 := RankCircuits.Cash.Proof.leaf ⟨0, 200, 0⟩ q161
   have q679 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 200, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q678 (RankCircuits.Cash.Proof.leaf ⟨0, 1200, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have q680 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q674 q677 q679
   have q681 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q673 q268 q680
   have q682 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
   have q683 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q684 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q685 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q683 q684
   have q686 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q248 q685)
   have q687 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q688 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q683 q687 q119
   have q689 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q17 rfl
   have q690 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q260 rfl
   have q691 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q689 q690 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q692 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q682 q691 (RankCircuits.Cash.L.negD _ _ 1 q688 q686)
   have q693 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
     (⟨50000000, 0, 34657358⟩) rfl
   have q694 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q654 q693 q119
   have q695 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q694 q692)
   have q696 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨427504694996232486039, 0, 2232124999⟩) (⟨0, 427504694996232486039, 2232124999⟩) q17 rfl
   have q697 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨427504694996232486039, 0, 2232124999⟩) (⟨4934071231408400, 0, 17856⟩) q260 rfl
   have q698 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q696 q697 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q699 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q695 q613 q698
   have q700 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 200, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 2232124999⟩ RankCircuits.Cash.Proof.eps)
   have q701 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1200, 0⟩)
     (⟨4934071231408400, 0, 17856⟩) (⟨4934071209980000, 0, 17856⟩) rfl
   have q702 := @RankCircuits.Cash.Proof.aj ℝ q5 q678 (RankCircuits.Cash.Proof.leaf ⟨4934071209980000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q703 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q701 q702
   have q704 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 2232124999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 200, 0⟩
     (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.node q678 (RankCircuits.Cash.Proof.leaf
     ⟨4934071209980000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have q705 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q700 q703 q704
   have q706 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q681 q699 q705
   have q707 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨427504694996232486039, 0, 2232124999⟩) (⟨0, 427504694996232486039, 2232124999⟩) rfl
   have q708 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 200, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q709 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q707 q708
   have q710 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 4934071160224800, 17856⟩)
     (⟨4934071209980000, 0, 17856⟩) (⟨49755200, 0, 17856⟩) rfl
   have q711 := @RankCircuits.Cash.Proof.aj ℝ q5 q678 (RankCircuits.Cash.Proof.leaf ⟨49755200, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q712 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q710 q711
   let q713 := RankCircuits.Cash.Proof.node q678 (RankCircuits.Cash.Proof.leaf ⟨49755200, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q714 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 200, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q713
   have q715 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q709 q712 q714
   have q716 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q617 q706 q715
   let q718 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q139 q383) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q365)
   have q719 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q382 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q720 := @RankCircuits.Cash.Proof.both ℝ _ q131 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q382) q139 q383 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q140 q719 q119
   have q721 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q365)
   have q722 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q720 q721
   have q723 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q378 q137 q364 q31 (@RankCircuits.Cash.Proof.ajs ℝ q5 q383 q139) q722
   have q724 := @RankCircuits.Cash.L.weaken ℝ _ q30 1 3 rfl (RankCircuits.Cash.L.refute _ _ q81)
   have q725 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q365 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q726 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q382 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q727 := @RankCircuits.Cash.Proof.both ℝ _ q139 q383 q131 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q382) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q159 q726 q119
   have q728 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q727 q725 q119
   have q730 := fun (q717 : RankCircuits.Cash.L.D q718 3) => RankCircuits.Cash.L.orClash _ _ _ _ q723 q724 (RankCircuits.Cash.L.negD _ _ _ q728 q717)
   have q731 := @RankCircuits.Cash.L.unpackD ℝ q5 q718 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q730)
   have q732 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q365) rfl
   have q733 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q130) rfl
   have q734 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q382) rfl
   let q735 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q130
   let q736 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q382
   have q737 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q733 q734 (@RankCircuits.Cash.Proof.aj ℝ q5 q735 q736)
   let q738 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q365
   have q739 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q735 q736) q738
   have q740 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q737 q732 q739
   have q741 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q716 (RankCircuits.Cash.Proof.heqMul _ _ _ q731 q740) (@RankCircuits.Cash.Proof.both ℝ _ _ q713 _ q738 _ _ _
     (@RankCircuits.Cash.Proof.right1 ℝ _ q735 q736 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q736) (@RankCircuits.Cash.Proof.aj ℝ _ q735 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q713 q738) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q742 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q130 (⟨0, 160, 0⟩) (⟨0, 8, 0⟩) (⟨0, 168, 0⟩) rfl
   let q743 := RankCircuits.Cash.Proof.node q593 q736
   have q744 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 200, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q743
   have q745 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q593 q736) q744
   let q746 := RankCircuits.Cash.Proof.leaf ⟨0, 168, 0⟩ q130
   let q747 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 200, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q743
   have q748 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q742 q745 (@RankCircuits.Cash.Proof.aj ℝ q5 q746 q747)
   let q749 := RankCircuits.Cash.Proof.node q713 q738
   have q750 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q746 q747) (RankCircuits.Cash.Proof.node q599 q749)
   have q751 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q748 (@RankCircuits.Cash.Proof.aj ℝ q5 q599 q749) q750
   have q752 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q602 q741 q751
   have q753 := @RankCircuits.Cash.Proof.ajs ℝ q5 q532 (RankCircuits.Cash.Proof.leaf ⟨0, 200, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   let q754 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 200, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q532
   have q755 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q753 (@RankCircuits.Cash.Proof.aj ℝ q5 q447 q754)
   let q756 := RankCircuits.Cash.Proof.node q447 q754
   have q757 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q755 (@RankCircuits.Cash.Proof.aj ℝ q5 q756 q743)
   have q758 := @RankCircuits.Cash.Proof.aj ℝ q5 q746 (RankCircuits.Cash.Proof.node q756 q743)
   have q759 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q757 q758
   have q760 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q488 (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
   have q761 := @RankCircuits.Cash.Proof.right1 ℝ _ q596 q597 q498 RankCircuits.Cash.Proof.z q596 q760 (@RankCircuits.Cash.Proof.azr ℝ q5 q596)
   have q762 := @RankCircuits.Cash.Proof.right0 ℝ _ q599 q749 q498 q596 (RankCircuits.Cash.Proof.node q596 q749) q761 (@RankCircuits.Cash.Proof.aj ℝ q5 q596 q749)
   have q763 := @RankCircuits.Cash.Proof.aj ℝ q5 q530 (RankCircuits.Cash.Proof.node q596 q749)
   have q764 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q762 q763
   have q765 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q759 q764 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q766 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q535 q752 q765
   have q767 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q130 (⟨168, 0, 0⟩) (⟨0, 168, 0⟩) rfl
   have q768 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q220 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   have q769 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q276 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q770 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨200, 0, 0⟩)
     (⟨0, 200, 0⟩) rfl
   have q771 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q770 q769 q119
   have q772 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q768 q771 q119
   have q773 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q333 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q774 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q382 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q775 := @RankCircuits.Cash.Proof.both ℝ _ q349 q389 q593 q736 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q773 q774 q119
   have q776 := @RankCircuits.Cash.Proof.both ℝ _ q323 q412 q756 q743 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q772 q775 q119
   have q777 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q767 q776 q119
   have q778 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q379 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
   have q779 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q221 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q780 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q779 (@RankCircuits.Cash.Proof.azr ℝ q5 q520)
   have q781 := @RankCircuits.Cash.Proof.both ℝ _ q390 q244 q448 q523 RankCircuits.Cash.Proof.z q520 q520 q778 q780 (@RankCircuits.Cash.Proof.azl ℝ q5 q520)
   have q782 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q352 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   have q783 := @RankCircuits.Cash.Proof.right1 ℝ _ q538 q571 q362 RankCircuits.Cash.Proof.z q538 q782 (@RankCircuits.Cash.Proof.azr ℝ q5 q538)
   have q784 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q365 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
   have q785 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q161 (⟨200, 0, 0⟩) (⟨0, 200, 0⟩) rfl
   have q786 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 49755200, 17856⟩)
     (⟨49755200, 0, 17856⟩) rfl
   have q787 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q785 q786 q119
   have q788 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q787 q784 q119
   have q789 := @RankCircuits.Cash.Proof.both ℝ _ q362 q425 q596 q749 q538 RankCircuits.Cash.Proof.z q538 q783 q788 (@RankCircuits.Cash.Proof.azr ℝ q5 q538)
   have q790 := @RankCircuits.Cash.Proof.both ℝ _ q401 (RankCircuits.Cash.Proof.node q362 q425) q530 (RankCircuits.Cash.Proof.node q596 q749) q520 q538 (RankCircuits.Cash.Proof.node q520 q538) q781 q789
     (@RankCircuits.Cash.Proof.aj ℝ q5 q520 q538)
   have q791 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q777 q790 (@RankCircuits.Cash.Proof.azl ℝ _ _)
   have q792 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q430 q766 q791
   have q794 := fun (q1 : (¬t e ≤ q3 ^ 300 :)) => have q116 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q115 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q121 := (RankCircuits.Cash.L.negD _ _ 1 q120
     (RankCircuits.Cash.L.packD _ _ q116) :); have q125 := (fun (q4 : RankCircuits.Cash.L.D q13 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q14 q15 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q7 q11 _ q7
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q10 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ q7)) (@RankCircuits.Cash.Proof.left1 ℝ _ q9 _ _ _ q9 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q12 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q9)) _ _ 1 _
     (@RankCircuits.Cash.L.topD ℝ q5 q7) (RankCircuits.Cash.L.refute _ _ q89) (RankCircuits.Cash.L.negD _ _ 2 q123 q121) q4 rfl :); have q126 := (@RankCircuits.Cash.L.unpackD ℝ q5 q13 RankCircuits.Cash.Proof.Kind.gt
     (RankCircuits.Cash.L.refute _ _ q125) :); have q793 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q126 q792 (@RankCircuits.Cash.Proof.both ℝ _ q9 _ q520 q538 _ _ _ q475
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q12 _ _ (@Eq.refl Bool true)) q119) :); (RankCircuits.Cash.Proof.hfalse q793 :)
   exact Classical.byContradiction q794)

theorem prod_width :
    (1-e.s^30) * (∏ i, T.w i) ≤ t e ^ (Fintype.card (I e)) * ∏ i, T.side i := by
  refine (mul_le_mul_of_nonneg_right (trim e (card_lt e))
    (Finset.prod_nonneg fun _ _ => (T.w_pos _).le)).trans ?_
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_const,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun _ _ => mul_nonneg (trim40 e).le (T.w_pos _).le)
    (fun _ _ => T.side_lower _)

/-- Tile/destination mass ratio covers nearly `A*t`, with `A` the ACT load. -/
theorem relative (k : T.Key) :
    (1-e.s^30)^2 * (T.A k * t e) * Z.mass ≤ (T.tile k).mass := by
  have ta := (t_pos e).trans_le (T.Amin k)
  have dy := dens_pos (I e) (show 0 < T.Ry from over_pos _)
  calc
    _ = (T.A k * t e) * ((1-e.s^30) * ((1-e.s^30)*Z.mass)) := by ring
    _ ≤ (T.A k * t e) * ((1-e.s^30) * (dens (I e) T.Ry * ∏ i, T.w i)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left T.target_upper (trim30 e).le)
        (mul_pos ta (t_pos e)).le
    _ = (T.A k * t e * dens (I e) T.Ry) * ((1-e.s^30) * ∏ i, T.w i) := by ring
    _ ≤ (T.A k * t e * dens (I e) T.Ry) * (t e ^ Fintype.card (I e) * ∏ i, T.side i) :=
      mul_le_mul_of_nonneg_left T.prod_width (mul_pos (mul_pos ta (t_pos e)) dy).le
    _ = dens (I e) (T.Rx k) * (∏ i, T.side i) := by
      rw [← mul_assoc]
      congr 1
      rw [A, dens, dens, div_pow]
      have : t e ^ dim (I e) = t e ^ Fintype.card (I e) * t e := by simp [dim,pow_succ]
      rw [this]
      have hy : 0 < T.Ry := over_pos _
      have := t_pos e
      field_simp
    _ ≤ _ := (T.tile_mass k).1

/-- Assign disjoint rows to tiles according to mass. Thus output capacity
per tile comparable to source capacity of that tile; and this meets ACT's
row requirement (`rows_ge`). -/
def rows (k : T.Key) := ⌊l e * (T.tile k).mass / Z.mass⌋₊

set_option maxHeartbeats 4000000 in
private theorem weaken (k : T.Key) :
    (1 - q e) * (1+t e) * (1+T.A k) + 1 ≤ (1-e.s^30)^2 * (T.A k * t e) := by
  have a : 4*e.s^30 ≤ q e := by (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                 let q3 := e.s
                                 let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                 let q6 := RankCircuits.Cash.Proof.pre q3 30 RankCircuits.Cash.Proof.eps
                                 let q7 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q6
                                 let q8 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps
                                 let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                 let q10 := RankCircuits.Cash.Proof.pre q3 20 RankCircuits.Cash.Proof.eps
                                 let q11 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                 let q12 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q11) 1 RankCircuits.Cash.Proof.eps
                                 let q13 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                 let q14 := RankCircuits.Cash.Proof.node q9 q13
                                 have q15 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q7
                                 have q16 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q11
                                 have q18 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                                 have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 10 10 q18) rfl
                                 let q21 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 10 RankCircuits.Cash.Proof.eps)
                                 have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 5 5 q18) rfl
                                 let q24 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 5 RankCircuits.Cash.Proof.eps)
                                 have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 1 q18) rfl
                                 let q27 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 4 RankCircuits.Cash.Proof.eps)
                                 have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q18) rfl
                                 let q30 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps)
                                 have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q18) rfl
                                 have q32 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)
                                   (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (ssmall e))
                                 have q34 := fun (q29 : RankCircuits.Cash.L.D q30 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q31 1 1 _ (RankCircuits.Cash.L.packD _ _ q32) (RankCircuits.Cash.L.packD _ _ q32) q29 rfl
                                 have q36 := fun (q26 : RankCircuits.Cash.L.D q27 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ _ _ (RankCircuits.Cash.L.refute _ _ q34) (RankCircuits.Cash.L.refute _ _ q34) q26 rfl
                                 have q38 := fun (q23 : RankCircuits.Cash.L.D q24 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q25 _ 1 _ (RankCircuits.Cash.L.refute _ _ q36) (RankCircuits.Cash.L.packD _ _ q32) q23 rfl
                                 have q40 := fun (q20 : RankCircuits.Cash.L.D q21 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q22 _ _ _ (RankCircuits.Cash.L.refute _ _ q38) (RankCircuits.Cash.L.refute _ _ q38) q20 rfl
                                 have q42 := fun (q17 : RankCircuits.Cash.L.D q11 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q19 _ _ _ (RankCircuits.Cash.L.refute _ _ q40) (RankCircuits.Cash.L.refute _ _ q40) q17 rfl
                                 have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q18) rfl
                                 have q44 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q3 1 _ q30 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q31)
                                   (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q43
                                 have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 3 q18) rfl
                                 have q46 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q44 q45
                                 have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 1 q18) rfl
                                 have q48 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q46 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q47
                                 have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 7 7 q18) rfl
                                 have q50 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q48 q49
                                 have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 14 1 q18) rfl
                                 have q52 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q50 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q51
                                 have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 15 15 q18) rfl
                                 have q54 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q52 q53
                                 have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q6) rfl
                                 have q56 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 4) q54 q55
                                 have q57 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q3 1 _ q30 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3)) q31) q28
                                 have q58 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q57 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q25
                                 have q59 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q58 q22
                                 have q60 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q59 q19
                                 have q61 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q62 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q56 (RankCircuits.Cash.Proof.normNeg _ _ _ q60 q61) (@RankCircuits.Cash.Proof.ajs ℝ _ q7 _)
                                 have q64 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                 have q66 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                                 have q67 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q64 q65 q66
                                 have q69 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                 have q70 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q61 q69 q66
                                 have q71 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10) q7 q11 RankCircuits.Cash.Proof.z q7 q64 (@RankCircuits.Cash.Proof.azl ℝ q5 q7)
                                 have q72 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 let q73 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                 have q74 := @RankCircuits.Cash.Proof.left1 ℝ _ q9 q13 q73 RankCircuits.Cash.Proof.z q9 q72 (@RankCircuits.Cash.Proof.azr ℝ q5 q9)
                                 have q75 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl
                                 have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q6) rfl
                                 have q77 := RankCircuits.Cash.L.posScaleD _ _ _ _ q75 q76 (@RankCircuits.Cash.L.topD ℝ _ _)
                                 have q81 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                                 have q82 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                 have q83 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q84 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                 have q85 := RankCircuits.Cash.L.log2Upper _ _ q82 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q83 q84)
                                 have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q18 rfl
                                 have q87 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q87 rfl
                                 have q89 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q86 q88 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q90 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q81 q89 (RankCircuits.Cash.L.packD _ _ q85)
                                 have q91 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                   (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q90
                                 have q92 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨4232149702065069180693, 0, 446424999999⟩) rfl
                                 have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4232149702065069180693, 0, 446424999999⟩) (⟨4232149702065069180693, 0, 446424999999⟩) q18 rfl
                                 have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨4232149702065069180693, 0, 446424999999⟩) (⟨0, 244228052172588, 17856⟩) q87 rfl
                                 have q95 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q93 q94 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q96 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q91 q92 q95
                                 let q97 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 15 RankCircuits.Cash.Proof.eps)
                                 have q98 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q97
                                 let q99 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                 have q100 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q99
                                 let q101 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q97) 1 RankCircuits.Cash.Proof.eps
                                 have q102 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q101 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q103 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q101 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q104 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q99) 1 RankCircuits.Cash.Proof.eps
                                 let q105 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q104
                                 have q106 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q103 (@RankCircuits.Cash.Proof.azr ℝ q5 q105)
                                 have q107 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q98 q100 q53 q102 q106
                                 have q108 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q107)
                                 have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q104) (@Eq.refl Bool true)
                                 have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q101) (@Eq.refl Bool true)
                                 let q111 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q104
                                 let q112 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q101
                                 have q113 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q109 q110 (@RankCircuits.Cash.Proof.aj ℝ q5 q111 q112)
                                 have q114 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                                 have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                 have q116 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q117 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q115 q116
                                 have q118 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q82 q117)
                                 have q119 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q120 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q115 q119 q66
                                 have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q18 rfl
                                 have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q87 rfl
                                 have q123 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q121 q122 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q124 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q114 q123 (RankCircuits.Cash.L.negD _ _ 1 q120 q118)
                                 have q125 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q126 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                 have q127 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q125 q126 q66
                                 have q128 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                   (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                                   (RankCircuits.Cash.L.negD _ _ _ q127 q124)
                                 have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4232149702065069180693, 0, 446424999999⟩) (⟨0, 4232149702065069180693, 446424999999⟩) q18 rfl
                                 have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨4232149702065069180693, 0, 446424999999⟩) (⟨244228055696054, 0, 17856⟩) q87 rfl
                                 have q131 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q129 q130 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q132 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q128 q92 q131
                                 have q133 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q108 q113) q132 (@RankCircuits.Cash.Proof.left0 ℝ _ q111 q112 _ _ _
                                   (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q111 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q111 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q112))
                                 have q134 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨4232149702065069180693, 0, 446424999999⟩) (⟨0, 4232149702065069180693, 446424999999⟩) rfl
                                 have q135 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 244228052172588, 17856⟩) (⟨244228055696054, 0, 17856⟩) (⟨3523466, 0, 17856⟩) rfl
                                 have q136 := @RankCircuits.Cash.Proof.aj ℝ q5 q111 (RankCircuits.Cash.Proof.leaf ⟨3523466, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q137 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q135 q136
                                 let q138 := RankCircuits.Cash.Proof.node q111 (RankCircuits.Cash.Proof.leaf ⟨3523466, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q139 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q134 q137 (@RankCircuits.Cash.Proof.azl ℝ q5 q138)
                                 have q140 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q139 (@RankCircuits.Cash.Proof.aj ℝ q5 q138 q112)
                                 have q141 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q96 q133 q140
                                 let q143 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 3 RankCircuits.Cash.Proof.eps)
                                 let q144 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q143) 1 RankCircuits.Cash.Proof.eps
                                 let q145 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q144
                                 let q146 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                                 let q147 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q146
                                 let q148 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q147) 1 RankCircuits.Cash.Proof.eps
                                 let q149 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q148
                                 let q150 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q30) 1 RankCircuits.Cash.Proof.eps
                                 let q151 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q150
                                 let q152 := RankCircuits.Cash.Proof.node q145 (RankCircuits.Cash.Proof.node q149 q151)
                                 have q153 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q30
                                 have q154 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q147
                                 have q155 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q143
                                 let q156 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q150
                                 let q157 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q148
                                 have q158 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q148 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q159 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q150 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q160 := @RankCircuits.Cash.Proof.both ℝ _ q149 q151 q157 q156 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q158 q159 q66
                                 have q161 := @RankCircuits.Cash.Proof.left1 ℝ _ q145 (RankCircuits.Cash.Proof.node q149 q151) (RankCircuits.Cash.Proof.node q157 q156) RankCircuits.Cash.Proof.z q145 q160
                                   (@RankCircuits.Cash.Proof.azr ℝ q5 q145)
                                 have q162 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q153 q154 q155 q43 (@RankCircuits.Cash.Proof.ajs ℝ q5 q156 q157) q161
                                 have q165 := fun (q163 : RankCircuits.Cash.L.D q143 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q43 _ 1 _ (RankCircuits.Cash.L.refute _ _ q34) (RankCircuits.Cash.L.packD _ _ q32) q163 rfl
                                 have q166 := @RankCircuits.Cash.L.weaken ℝ _ q143 1 3 rfl (RankCircuits.Cash.L.refute _ _ q165)
                                 have q168 := fun (q142 : RankCircuits.Cash.L.D q152 3) => RankCircuits.Cash.L.orClash _ _ _ _ q162 q166 q142
                                 have q169 := @RankCircuits.Cash.L.unpackD ℝ q5 q152 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q168)
                                 have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q144) (@Eq.refl Bool true)
                                 have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q148) rfl
                                 have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q150) (@Eq.refl Bool true)
                                 let q173 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q148
                                 let q174 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q150
                                 have q175 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q171 q172 (@RankCircuits.Cash.Proof.aj ℝ q5 q173 q174)
                                 let q176 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q144
                                 have q177 := @RankCircuits.Cash.Proof.aj ℝ q5 q176 (RankCircuits.Cash.Proof.node q173 q174)
                                 have q178 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q170 q175 q177
                                 have q179 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q27
                                 have q180 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q150 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q181 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q150 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q182 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q27) 1 RankCircuits.Cash.Proof.eps
                                 let q183 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q182
                                 have q184 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q181 (@RankCircuits.Cash.Proof.azr ℝ q5 q183)
                                 have q185 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q153 q179 q28 q180 q184
                                 have q186 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q185)
                                 have q187 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q182) (@Eq.refl Bool true)
                                 have q188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q150) rfl
                                 let q189 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q182
                                 have q190 := @RankCircuits.Cash.Proof.aj ℝ q5 q189 (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q150)
                                 have q191 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q187 q188 q190
                                 have q192 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q169 q178) (RankCircuits.Cash.Proof.heqMul _ _ _ q186 q191) (@RankCircuits.Cash.Proof.both ℝ _ q176 _ q189 _ _ q173 _
                                   (@RankCircuits.Cash.Proof.aj ℝ _ q176 q189) (@RankCircuits.Cash.Proof.left1 ℝ _ q173 q174 _ _ q173 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q150 _ _ (@Eq.refl Bool true))
                                   (@RankCircuits.Cash.Proof.azr ℝ _ q173)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q173))
                                 let q194 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                 let q195 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q105 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q194
                                 have q196 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl
                                 have q197 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q18 rfl
                                 have q198 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q199 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q82 q82 q196 q196 q197 q198
                                 have q200 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q105
                                 have q201 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q104 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q202 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q203 := @RankCircuits.Cash.Proof.both ℝ _ q111 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q105 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q201 q202 q66
                                 have q204 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q203 (@RankCircuits.Cash.Proof.azl ℝ q5 q9)
                                 have q205 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q199 q100 q15 q55 q200 q204
                                 let q209 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 14 RankCircuits.Cash.Proof.eps)
                                 let q211 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 7 RankCircuits.Cash.Proof.eps)
                                 let q213 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 6 RankCircuits.Cash.Proof.eps)
                                 have q215 := fun (q212 : RankCircuits.Cash.L.D q213 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q45 _ _ _ (RankCircuits.Cash.L.refute _ _ q165) (RankCircuits.Cash.L.refute _ _ q165) q212 rfl
                                 have q217 := fun (q210 : RankCircuits.Cash.L.D q211 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q47 _ 1 _ (RankCircuits.Cash.L.refute _ _ q215) (RankCircuits.Cash.L.packD _ _ q32) q210 rfl
                                 have q219 := fun (q208 : RankCircuits.Cash.L.D q209 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q49 _ _ _ (RankCircuits.Cash.L.refute _ _ q217) (RankCircuits.Cash.L.refute _ _ q217) q208 rfl
                                 have q221 := fun (q207 : RankCircuits.Cash.L.D q97 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q51 _ 1 _ (RankCircuits.Cash.L.refute _ _ q219) (RankCircuits.Cash.L.packD _ _ q32) q207 rfl
                                 have q223 := fun (q206 : RankCircuits.Cash.L.D q99 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q53 _ _ _ (RankCircuits.Cash.L.refute _ _ q221) (RankCircuits.Cash.L.refute _ _ q221) q206 rfl
                                 have q224 := @RankCircuits.Cash.L.weaken ℝ _ q99 1 3 rfl (RankCircuits.Cash.L.refute _ _ q223)
                                 have q225 := RankCircuits.Cash.L.posScaleD _ _ _ _ q75 q76 q224
                                 have q226 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q227 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q228 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                 have q229 := @RankCircuits.Cash.Proof.both ℝ _ q105 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q111 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q227 q228 q66
                                 have q230 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q229 q226 q66
                                 have q232 := fun (q193 : RankCircuits.Cash.L.D q195 3) => RankCircuits.Cash.L.orClash _ _ _ _ q205 q225 (RankCircuits.Cash.L.negD _ _ _ q230 q193)
                                 have q233 := @RankCircuits.Cash.L.unpackD ℝ q5 q195 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q232)
                                 have q234 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 248775⟩) rfl
                                 have q235 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                 have q236 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨15625, 0, 0⟩) rfl
                                 have q237 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 have q238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q237 rfl
                                 have q239 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 have q240 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q239 (@Eq.refl Bool true)
                                 have q241 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                 have q242 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q243 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q241 q242
                                 have q244 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q82 q235 q196 q236 q238 q240 q243 (@Eq.refl Bool true)
                                 have q245 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨17857, 0, 0⟩) (⟨0, 17857, 0⟩) rfl
                                 have q246 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q241 q245 q66
                                 have q247 := RankCircuits.Cash.L.negD _ _ 1 q246 (RankCircuits.Cash.L.packD _ _ q244)
                                 have q248 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 248775⟩) (⟨1, 0, 0⟩) q87 rfl
                                 have q249 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 have q250 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 17857, 0⟩) (⟨1, 0, 248775⟩) (⟨0, 17857, 248775⟩) q249 (@Eq.refl Bool true)
                                 have q251 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 17857, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q252 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q248 q250 q251
                                 have q253 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q234 q252 q247
                                 have q254 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 17857, 248775⟩) (⟨17857, 0, 248775⟩) rfl
                                 have q255 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q119 q254 q66
                                 have q256 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q255 q253)
                                 have q257 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2487760, 0, 17856⟩) rfl
                                 have q258 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2487760, 0, 17856⟩) (⟨0, 2487760, 17856⟩) q87 rfl
                                 have q259 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 248775⟩) (⟨2487760, 0, 17856⟩) (⟨10, 0, 0⟩) q249 rfl
                                 have q260 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 2487760, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q261 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q258 q259 q260
                                 have q262 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q256 q257 q261
                                 have q263 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨2, 0, 0⟩) (⟨0, 2487760, 17856⟩) (⟨0, 2452046, 17856⟩) rfl
                                 have q264 := @RankCircuits.Cash.Proof.aj ℝ q5 q105 (RankCircuits.Cash.Proof.leaf ⟨0, 2452046, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q265 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q263 q264
                                 have q266 := @RankCircuits.Cash.Proof.aj ℝ q5 q194 (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 let q267 := RankCircuits.Cash.Proof.node q105 (RankCircuits.Cash.Proof.leaf ⟨0, 2452046, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 let q268 := RankCircuits.Cash.Proof.node q194 (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q269 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q265 q266 (@RankCircuits.Cash.Proof.aj ℝ q5 q267 q268)
                                 have q270 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q233 q262 q269
                                 let q272 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q101
                                 let q273 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q209) 1 RankCircuits.Cash.Proof.eps
                                 let q274 := RankCircuits.Cash.Proof.node q272 (RankCircuits.Cash.Proof.node q149 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q273))
                                 have q275 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q209
                                 let q276 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q273
                                 have q277 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q273 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q278 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q158 q277 q66
                                 have q279 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q278 (@RankCircuits.Cash.Proof.azr ℝ q5 q272)
                                 have q280 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q275 q154 q98 q51 (@RankCircuits.Cash.Proof.ajs ℝ q5 q276 q157) q279
                                 have q281 := @RankCircuits.Cash.L.weaken ℝ _ q97 1 3 rfl (RankCircuits.Cash.L.refute _ _ q221)
                                 have q283 := fun (q271 : RankCircuits.Cash.L.D q274 3) => RankCircuits.Cash.L.orClash _ _ _ _ q280 q281 q271
                                 have q284 := @RankCircuits.Cash.L.unpackD ℝ q5 q274 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q283)
                                 have q285 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q101) rfl
                                 have q286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q148) rfl
                                 have q287 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q273) rfl
                                 have q288 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q286 q287 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 let q289 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q101
                                 let q290 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q273
                                 have q291 := @RankCircuits.Cash.Proof.aj ℝ q5 q289 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q148) q290)
                                 have q292 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q285 q288 q291
                                 let q294 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q211) 1 RankCircuits.Cash.Proof.eps
                                 let q295 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q294
                                 let q296 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q213) 1 RankCircuits.Cash.Proof.eps
                                 let q297 := RankCircuits.Cash.Proof.node q295 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q296) q149)
                                 have q298 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q213
                                 have q299 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q211
                                 let q300 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q296
                                 have q301 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q296 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q302 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q301 q158 q66
                                 have q303 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q302 (@RankCircuits.Cash.Proof.azr ℝ q5 q295)
                                 have q304 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q298 q154 q299 q47 (@RankCircuits.Cash.Proof.aj ℝ q5 q300 q157) q303
                                 have q305 := @RankCircuits.Cash.L.weaken ℝ _ q211 1 3 rfl (RankCircuits.Cash.L.refute _ _ q217)
                                 have q307 := fun (q293 : RankCircuits.Cash.L.D q297 3) => RankCircuits.Cash.L.orClash _ _ _ _ q304 q305 q293
                                 have q308 := @RankCircuits.Cash.L.unpackD ℝ q5 q297 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q307)
                                 have q309 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q294) (@Eq.refl Bool true)
                                 have q310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q296) rfl
                                 have q311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q148) rfl
                                 have q312 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q310 q311 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 let q313 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q294
                                 let q314 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q296
                                 have q315 := @RankCircuits.Cash.Proof.aj ℝ q5 q313 (RankCircuits.Cash.Proof.node q314 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q148))
                                 have q316 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q309 q312 q315
                                 have q317 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q148 (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                 let q318 := RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ q148
                                 have q319 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q317 (@RankCircuits.Cash.Proof.aj ℝ q5 q318 q290)
                                 let q320 := RankCircuits.Cash.Proof.node q318 q290
                                 have q321 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q319 (@RankCircuits.Cash.Proof.aj ℝ q5 q314 q320)
                                 let q322 := RankCircuits.Cash.Proof.node q289 q313
                                 have q323 := @RankCircuits.Cash.Proof.aj ℝ q5 q322 (RankCircuits.Cash.Proof.node q314 q320)
                                 have q324 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q289 q313) q321 q323
                                 have q325 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q284 q292) (RankCircuits.Cash.Proof.heqMul _ _ _ q308 q316) q324
                                 have q326 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q270 q325 (@RankCircuits.Cash.Proof.right0 ℝ _ q322 _ _ _ _
                                   (@RankCircuits.Cash.Proof.left1 ℝ _ q267 q268 q322 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q268 q322) (@RankCircuits.Cash.Proof.aj ℝ _ q267 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                 let q327 := RankCircuits.Cash.Proof.node q176 q189
                                 let q328 := RankCircuits.Cash.Proof.node q268 q322
                                 let q329 := RankCircuits.Cash.Proof.node q327 q328
                                 have q330 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q327 q328) (@RankCircuits.Cash.Proof.aj ℝ q5 q267 q329)
                                 have q331 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q148 (⟨8, 0, 0⟩) (⟨6, 0, 0⟩) (⟨14, 0, 0⟩) rfl
                                 let q332 := RankCircuits.Cash.Proof.leaf ⟨14, 0, 0⟩ q148
                                 have q333 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q331 (@RankCircuits.Cash.Proof.aj ℝ q5 q332 q290)
                                 let q334 := RankCircuits.Cash.Proof.node q332 q290
                                 have q335 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q333 (@RankCircuits.Cash.Proof.aj ℝ q5 q314 q334)
                                 let q336 := RankCircuits.Cash.Proof.node q314 q334
                                 have q337 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q267 q329) q336
                                 have q338 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q330 q335 q337
                                 have q339 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q192 q326 q338
                                 have q340 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q101 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                 have q341 := @RankCircuits.Cash.Proof.right0 ℝ _ q289 q313 q112 RankCircuits.Cash.Proof.z q313 q340 (@RankCircuits.Cash.Proof.azl ℝ q5 q313)
                                 let q342 := RankCircuits.Cash.Proof.node q268 q313
                                 have q343 := @RankCircuits.Cash.Proof.right1 ℝ _ q268 q322 q112 q313 q342 q341 (@RankCircuits.Cash.Proof.aj ℝ q5 q268 q313)
                                 have q344 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q343 (@RankCircuits.Cash.Proof.aj ℝ q5 q327 q342)
                                 have q345 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨3523466, 0, 17856⟩) (⟨0, 2452046, 17856⟩) (⟨60, 0, 0⟩) rfl
                                 have q346 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q201 q345 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                 let q347 := RankCircuits.Cash.Proof.node q327 q342
                                 have q348 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨60, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q347
                                 have q349 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q346 q344 q348
                                 let q350 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨60, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q347
                                 have q351 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q349 (@RankCircuits.Cash.Proof.aj ℝ q5 q350 q336)
                                 have q352 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q141 q339 q351
                                 have q353 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl
                                 have q354 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q144 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q355 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q144 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q356 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q144) q300 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q144) RankCircuits.Cash.Proof.z q300 q355
                                   (@RankCircuits.Cash.Proof.azl ℝ q5 q300)
                                 have q357 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q155 q298 q45 q354 q356
                                 have q358 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q296 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q359 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q355 q358 q66
                                 have q360 := RankCircuits.Cash.L.negD _ _ 4 q359 (RankCircuits.Cash.L.packD _ _ q357)
                                 have q361 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q144) rfl
                                 have q362 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q296) rfl
                                 let q363 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q296
                                 have q364 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q361 q362 (@RankCircuits.Cash.Proof.aj ℝ q5 q145 q363)
                                 have q365 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q353 q364 q360
                                 have q366 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q145 q363) RankCircuits.Cash.Proof.Kind.eq q365
                                 have q367 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q144) rfl
                                 have q368 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q296) rfl
                                 let q369 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q144
                                 let q370 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q296
                                 have q371 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q367 q368 (@RankCircuits.Cash.Proof.aj ℝ q5 q369 q370)
                                 have q372 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q24
                                 have q373 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q21
                                 let q374 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q24) 1 RankCircuits.Cash.Proof.eps
                                 have q375 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q374 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q376 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q374 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q377 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q21) 1 RankCircuits.Cash.Proof.eps
                                 let q378 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q377
                                 have q379 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q376 (@RankCircuits.Cash.Proof.azr ℝ q5 q378)
                                 have q380 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q372 q373 q22 q375 q379
                                 have q381 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q380)
                                 have q382 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q377) (@Eq.refl Bool true)
                                 have q383 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q374) (@Eq.refl Bool true)
                                 let q384 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q377
                                 let q385 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q374
                                 have q386 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q382 q383 (@RankCircuits.Cash.Proof.aj ℝ q5 q384 q385)
                                 have q387 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q377 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q388 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q377 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q389 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q377
                                 have q390 := @RankCircuits.Cash.Proof.left0 ℝ _ q389 q73 q384 RankCircuits.Cash.Proof.z q73 q388 (@RankCircuits.Cash.Proof.azl ℝ q5 q73)
                                 have q391 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q373 q16 q19 q387 q390
                                 have q392 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q393 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q388 q392 q66
                                 have q394 := RankCircuits.Cash.L.negD _ _ 4 q393 (RankCircuits.Cash.L.packD _ _ q391)
                                 have q395 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q377) rfl
                                 have q396 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q12) rfl
                                 let q397 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q12
                                 have q398 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q395 q396 (@RankCircuits.Cash.Proof.aj ℝ q5 q378 q397)
                                 have q399 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q353 q398 q394
                                 have q400 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q378 q397) RankCircuits.Cash.Proof.Kind.eq q399
                                 have q401 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q377) rfl
                                 have q402 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q12) rfl
                                 have q403 := @RankCircuits.Cash.Proof.mulL ℝ _ q378 q397 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q389 q73 (RankCircuits.Cash.Proof.node q389 q73) q401 q402
                                   (@RankCircuits.Cash.Proof.aj ℝ q5 q389 q73)
                                 have q404 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q381 q386) (RankCircuits.Cash.Proof.heqMul _ _ _ q400 q403) (@RankCircuits.Cash.Proof.left0 ℝ _ q384 q385 _ q73 _
                                   (@RankCircuits.Cash.Proof.right0 ℝ _ q389 q73 q384 _ q73 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q377 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ q5 q73))
                                   (@RankCircuits.Cash.Proof.aj ℝ _ q73 q385))
                                 have q405 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q366 q371) q404 (@RankCircuits.Cash.Proof.left1 ℝ _ q369 q370 _ _ _
                                   (@RankCircuits.Cash.Proof.right0 ℝ _ q73 q385 q370 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q370 q73) (@RankCircuits.Cash.Proof.aj ℝ _ _ q385)) (@RankCircuits.Cash.Proof.aj ℝ _ q369 _))
                                 let q407 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q374
                                 let q408 := RankCircuits.Cash.Proof.node q183 (RankCircuits.Cash.Proof.node q407 q157)
                                 have q409 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q182 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 let q410 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q374
                                 have q411 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q158 (@RankCircuits.Cash.Proof.azr ℝ q5 q410)
                                 have q412 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q409 q411 (@RankCircuits.Cash.Proof.azl ℝ q5 q410)
                                 have q413 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q179 q154 q372 q25 (@RankCircuits.Cash.Proof.aj ℝ q5 q183 q157) q412
                                 have q414 := @RankCircuits.Cash.L.weaken ℝ _ q24 1 3 rfl (RankCircuits.Cash.L.refute _ _ q38)
                                 have q415 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q182 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q416 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q374 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q417 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q148 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q418 := @RankCircuits.Cash.Proof.both ℝ _ q407 q157 q410 q149 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q416 q417 q66
                                 have q419 := @RankCircuits.Cash.Proof.both ℝ _ q183 (RankCircuits.Cash.Proof.node q407 q157) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q182)
                                   (RankCircuits.Cash.Proof.node q410 q149) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q415 q418 q66
                                 have q421 := fun (q406 : RankCircuits.Cash.L.D q408 3) => RankCircuits.Cash.L.orClash _ _ _ _ q413 q414 (RankCircuits.Cash.L.negD _ _ _ q419 q406)
                                 have q422 := @RankCircuits.Cash.L.unpackD ℝ q5 q408 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q421)
                                 have q423 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q182) rfl
                                 have q424 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q374) rfl
                                 have q425 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q148) rfl
                                 let q426 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q374
                                 let q427 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q148
                                 have q428 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q424 q425 (@RankCircuits.Cash.Proof.aj ℝ q5 q426 q427)
                                 let q429 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q182
                                 have q430 := @RankCircuits.Cash.Proof.aj ℝ q5 q429 (RankCircuits.Cash.Proof.node q426 q427)
                                 have q431 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q423 q428 q430
                                 have q433 := @RankCircuits.Cash.L.linkOne ℝ q5 RankCircuits.Cash.L.Rules.realLaw
                                 have q434 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨64, 0, 0⟩) rfl
                                 have q435 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨15625, 0, 0⟩) (⟨64, 0, 0⟩) (⟨1000000, 0, 0⟩) q18 rfl
                                 have q436 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl
                                 have q437 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q18 rfl
                                 have q438 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                 have q439 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q18 rfl
                                 have q440 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                 have q441 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q199 q82 q75 q196 q439 q440
                                 have q442 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q441 q441 q436 q436 q437 q438
                                 have q443 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q444 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q235 q442 q236 q434 q435 q443
                                 have q445 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999⟩) rfl
                                 have q446 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1000000, 0, 0⟩) rfl
                                 have q447 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
                                 have q448 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                 have q449 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q450 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q448 q449 q66
                                 have q451 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q433 q444 q445 q446 q447 q450
                                 have q452 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                 have q453 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q147 (RankCircuits.Cash.Proof.leaf
                                   ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q147 q452 (@RankCircuits.Cash.Proof.azl ℝ q5 q147)
                                 have q454 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q18 rfl
                                 have q455 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                 have q456 := RankCircuits.Cash.L.posScaleD _ _ _ _ q445 q454 q455
                                 have q457 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                 have q458 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q18 rfl
                                 have q459 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 1000000) q458
                                 have q460 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q459 q454
                                 have q461 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 1000000) q460
                                 have q462 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q146 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q463 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q462
                                 have q464 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q146)
                                 have q465 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q461 q463 q464
                                 have q466 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q465 (And.right (ssmall e))
                                 have q467 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q146) rfl
                                 have q468 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q447 q467 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q469 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q446 q468 (RankCircuits.Cash.L.packD _ _ q466)
                                 have q470 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q146 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                 have q471 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q125 q470 q66
                                 have q472 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q18 rfl
                                 have q473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q146) rfl
                                 have q474 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q147
                                 have q475 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q472 q473 q474
                                 have q476 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q445 q475 (RankCircuits.Cash.L.negD _ _ _ q471 q469)
                                 have q477 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨6, 0, 0⟩) rfl
                                 have q478 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q148) rfl
                                 have q479 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q87 rfl
                                 have q480 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) q249 rfl
                                 have q481 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q482 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q479 q480 q481
                                 have q483 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q157
                                 have q484 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q482 q478 q483
                                 have q486 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                 have q487 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q488 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q486 q487 q66
                                 have q489 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q488 (@RankCircuits.Cash.Proof.azl ℝ q5 q157)
                                 have q491 := fun (q432 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q148)) 1) =>
                                   have q485 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q477 q484 q432 :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q154 q451 q453 q489 1 _ _ _ (RankCircuits.Cash.L.packD _ _ q32) q456 q476 q485
                                                                                                             (@Eq.refl Bool true) :)
                                 have q492 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q148 (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
                                 have q493 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
                                 have q494 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q119 q493 q66
                                 have q495 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q494 q492 q66
                                 have q496 := RankCircuits.Cash.L.negD _ _ _ q495 (RankCircuits.Cash.L.refute _ _ q491)
                                 have q497 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ q148)) RankCircuits.Cash.Proof.Kind.ge q496
                                 have q498 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨60, 0, 0⟩) rfl
                                 have q499 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨60, 0, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q148) rfl
                                 have q500 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨60, 0, 0⟩) (⟨0, 60, 0⟩) q87 rfl
                                 have q501 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨60, 0, 0⟩) (⟨0, 10, 0⟩) q249 rfl
                                 have q502 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q503 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q500 q501 q502
                                 have q504 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q148)
                                 have q505 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q503 q499 q504
                                 have q506 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q497 q498 q505
                                 have q507 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q294 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q508 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q294 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q509 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q294) q276 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q294) RankCircuits.Cash.Proof.z q276 q508
                                   (@RankCircuits.Cash.Proof.azl ℝ q5 q276)
                                 have q510 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q299 q275 q49 q507 q509
                                 have q511 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q273 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q512 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q508 q511 q66
                                 have q513 := RankCircuits.Cash.L.negD _ _ 4 q512 (RankCircuits.Cash.L.packD _ _ q510)
                                 have q514 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q294) rfl
                                 have q515 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q273) rfl
                                 let q516 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q273
                                 have q517 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q514 q515 (@RankCircuits.Cash.Proof.aj ℝ q5 q295 q516)
                                 have q518 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q353 q517 q513
                                 have q519 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q295 q516) RankCircuits.Cash.Proof.Kind.eq q518
                                 have q520 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q294) rfl
                                 have q521 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q273) rfl
                                 let q522 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q294
                                 let q523 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q273
                                 have q524 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q520 q521 (@RankCircuits.Cash.Proof.aj ℝ q5 q522 q523)
                                 have q525 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q506 (RankCircuits.Cash.Proof.heqMul _ _ _ q519 q524) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q522 q523 _ _ _
                                   (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q522 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q522) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q523)
                                   (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                 let q526 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q522
                                 let q527 := RankCircuits.Cash.Proof.node q429 q526
                                 have q528 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q527
                                 have q529 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q429 q526) q528
                                 have q530 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q148 (⟨0, 4, 0⟩) (⟨0, 10, 0⟩) (⟨0, 14, 0⟩) rfl
                                 let q531 := RankCircuits.Cash.Proof.leaf ⟨0, 14, 0⟩ q148
                                 have q532 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q530 (@RankCircuits.Cash.Proof.aj ℝ q5 q531 q523)
                                 let q533 := RankCircuits.Cash.Proof.node q531 q523
                                 have q534 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q532 (@RankCircuits.Cash.Proof.aj ℝ q5 q426 q533)
                                 have q535 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q527) (RankCircuits.Cash.Proof.node q426 q533)
                                 have q536 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q529 q534 q535
                                 have q537 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q422 q431) q525 q536
                                 let q538 := RankCircuits.Cash.Proof.node q369 q429
                                 have q539 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q369 q429) (@RankCircuits.Cash.Proof.aj ℝ q5 q538 q526)
                                 let q540 := RankCircuits.Cash.Proof.node q538 q526
                                 have q541 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q540
                                 have q542 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q539 q541
                                 have q543 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q374 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                 have q544 := @RankCircuits.Cash.Proof.right0 ℝ _ q426 q533 q385 RankCircuits.Cash.Proof.z q533 q543 (@RankCircuits.Cash.Proof.azl ℝ q5 q533)
                                 let q545 := RankCircuits.Cash.Proof.node q370 q73
                                 have q546 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q544 (@RankCircuits.Cash.Proof.aj ℝ q5 q545 q533)
                                 let q547 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q540
                                 let q548 := RankCircuits.Cash.Proof.node q545 q533
                                 have q549 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q542 q546 (@RankCircuits.Cash.Proof.aj ℝ q5 q547 q548)
                                 have q550 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q405 q537 q549
                                 have q551 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨60, 0, 0⟩) (⟨0, 60, 0⟩) rfl
                                 have q552 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q144 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                 have q553 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q182 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                 have q554 := @RankCircuits.Cash.Proof.both ℝ _ q176 q189 q369 q429 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q552 q553 q66
                                 have q555 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q294 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                 have q556 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                 have q557 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q556 (@RankCircuits.Cash.Proof.azr ℝ q5 q194)
                                 have q558 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q557 q555 (@RankCircuits.Cash.Proof.azr ℝ q5 q194)
                                 have q559 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q554 q558 (@RankCircuits.Cash.Proof.azl ℝ q5 q194)
                                 have q560 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q551 q559 (@RankCircuits.Cash.Proof.azl ℝ q5 q194)
                                 have q561 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q296 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                 have q562 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q561 (@RankCircuits.Cash.Proof.azl ℝ q5 q73)
                                 have q563 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q148 (⟨14, 0, 0⟩) (⟨0, 14, 0⟩) rfl
                                 have q564 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q273 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                 have q565 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q563 q564 q66
                                 have q566 := @RankCircuits.Cash.Proof.both ℝ _ q314 q334 q545 q533 q73 RankCircuits.Cash.Proof.z q73 q562 q565 (@RankCircuits.Cash.Proof.azr ℝ q5 q73)
                                 have q567 := @RankCircuits.Cash.Proof.both ℝ _ q350 q336 q547 q548 q194 q73 (RankCircuits.Cash.Proof.node q194 q73) q560 q566 (@RankCircuits.Cash.Proof.aj ℝ q5 q194 q73)
                                 have q568 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q352 q550 q567
                                 have q569 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q570 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q569 q72 q66
                                 have q572 := fun (q1 : (¬4 * q3 ^ 30 ≤ q e :)) => have q63 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q62 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                   have q68 := (RankCircuits.Cash.L.negD _ _ 1 q67 (RankCircuits.Cash.L.packD _ _ q63) :); have q79 := (fun (q4 : RankCircuits.Cash.L.D q14 6) =>
                                   RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q15 q16 q71 q74 _ _ 1 _ q77 (RankCircuits.Cash.L.refute _ _ q42) (RankCircuits.Cash.L.negD _ _ 2 q70 q68) q4 (@Eq.refl Bool true) :);
                                   have q80 := (@RankCircuits.Cash.L.unpackD ℝ q5 q14 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q79) :);
                                   have q571 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q80 q568 q570 :); (RankCircuits.Cash.Proof.hfalse q571 :)
                                 exact Classical.byContradiction q572)
  have b : 10 ≤ q e * t e := by (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                 let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                 let q5 := e.s
                                 let q6 := q5⁻¹
                                 let q7 := RankCircuits.Cash.Proof.pre q6 100 RankCircuits.Cash.Proof.eps
                                 let q8 := RankCircuits.Cash.Proof.pre q5 20 q7
                                 let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                 let q10 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q9) 1 RankCircuits.Cash.Proof.eps
                                 let q11 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                 have q12 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q9
                                 have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                 have q14 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q13 (@RankCircuits.Cash.Proof.azl ℝ q4 q9)
                                 have q16 := RankCircuits.Cash.Proof.preL q5 _ _ _ 20 (@RankCircuits.Cash.Proof.epsL ℝ q4 q7)
                                 have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                                 let q19 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 20 RankCircuits.Cash.Proof.eps)
                                 have q20 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                 have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 10 10 q20) rfl
                                 let q23 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 10 RankCircuits.Cash.Proof.eps)
                                 have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 5 5 q20) rfl
                                 let q26 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 5 RankCircuits.Cash.Proof.eps)
                                 have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 4 1 q20) rfl
                                 let q29 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 4 RankCircuits.Cash.Proof.eps)
                                 have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 2 q20) rfl
                                 let q32 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 2 RankCircuits.Cash.Proof.eps)
                                 have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q20) rfl
                                 have q34 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q5)
                                   (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (ssmall e))
                                 have q36 := fun (q31 : RankCircuits.Cash.L.D q32 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q33 1 1 _ (RankCircuits.Cash.L.packD _ _ q34) (RankCircuits.Cash.L.packD _ _ q34) q31 rfl
                                 have q38 := fun (q28 : RankCircuits.Cash.L.D q29 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q30 _ _ _ (RankCircuits.Cash.L.refute _ _ q36) (RankCircuits.Cash.L.refute _ _ q36) q28 rfl
                                 have q40 := fun (q25 : RankCircuits.Cash.L.D q26 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q27 _ 1 _ (RankCircuits.Cash.L.refute _ _ q38) (RankCircuits.Cash.L.packD _ _ q34) q25 rfl
                                 have q42 := fun (q22 : RankCircuits.Cash.L.D q23 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q24 _ _ _ (RankCircuits.Cash.L.refute _ _ q40) (RankCircuits.Cash.L.refute _ _ q40) q22 rfl
                                 have q44 := fun (q18 : RankCircuits.Cash.L.D q19 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q21 _ _ _ (RankCircuits.Cash.L.refute _ _ q42) (RankCircuits.Cash.L.refute _ _ q42) q18 rfl
                                 let q46 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                 have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 50 50 q20) rfl
                                 let q49 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 50 RankCircuits.Cash.Proof.eps)
                                 have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 25 25 q20) rfl
                                 let q52 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 25 RankCircuits.Cash.Proof.eps)
                                 have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 24 1 q20) rfl
                                 let q55 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 24 RankCircuits.Cash.Proof.eps)
                                 have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 12 12 q20) rfl
                                 let q58 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 12 RankCircuits.Cash.Proof.eps)
                                 have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 6 6 q20) rfl
                                 let q61 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 6 RankCircuits.Cash.Proof.eps)
                                 have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 3 3 q20) rfl
                                 let q64 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 3 RankCircuits.Cash.Proof.eps)
                                 have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 2 1 q20) rfl
                                 let q67 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 2 RankCircuits.Cash.Proof.eps)
                                 have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 1 q20) rfl
                                 have q70 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q4 q5)
                                 let q76 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
                                 have q77 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q78 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q77
                                 have q79 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q76)
                                 have q80 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q78 q79
                                 have q83 := fun (q75 : q5 ≤ 0) => have q81 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q80 q75 :); have q82 := (RankCircuits.Cash.L.intersect _ 5 2
                                   (RankCircuits.Cash.L.packD _ _ q81) (@RankCircuits.Cash.L.negD ℝ _ _ _ 1 q77 (RankCircuits.Cash.L.packD _ _ q34)) :); (RankCircuits.Cash.L.botD _ q82 :)
                                 have q84 := fun (q69 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps)) 6) => have q74 := (fun (q71 : 0 < q5⁻¹) =>
                                   have q72 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q5 q5 _ _
                                   (@RankCircuits.Cash.Proof.normAtom ℝ _ q5) (@RankCircuits.Cash.Proof.normAtom ℝ _ q5) (@RankCircuits.Cash.Proof.normAtom ℝ _ q6)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                                   (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q71 :); have q73 := (RankCircuits.Cash.L.intersect _ 1 _
                                   (RankCircuits.Cash.L.packD _ _ q72) q69 :); (RankCircuits.Cash.L.botD _ q73 :) :); (Or.elim (And.left (And.right q70)) q74 q83 :)
                                 have q86 := fun (q66 : RankCircuits.Cash.L.D q67 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q68 _ _ _ (RankCircuits.Cash.L.refute _ _ q84) (RankCircuits.Cash.L.refute _ _ q84) q66 rfl
                                 have q88 := fun (q63 : RankCircuits.Cash.L.D q64 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q65 _ _ _ (RankCircuits.Cash.L.refute _ _ q86) (RankCircuits.Cash.L.refute _ _ q84) q63 rfl
                                 have q90 := fun (q60 : RankCircuits.Cash.L.D q61 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q62 _ _ _ (RankCircuits.Cash.L.refute _ _ q88) (RankCircuits.Cash.L.refute _ _ q88) q60 rfl
                                 have q92 := fun (q57 : RankCircuits.Cash.L.D q58 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q59 _ _ _ (RankCircuits.Cash.L.refute _ _ q90) (RankCircuits.Cash.L.refute _ _ q90) q57 rfl
                                 have q94 := fun (q54 : RankCircuits.Cash.L.D q55 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q56 _ _ _ (RankCircuits.Cash.L.refute _ _ q92) (RankCircuits.Cash.L.refute _ _ q92) q54 rfl
                                 have q96 := fun (q51 : RankCircuits.Cash.L.D q52 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q53 _ _ _ (RankCircuits.Cash.L.refute _ _ q94) (RankCircuits.Cash.L.refute _ _ q84) q51 rfl
                                 have q98 := fun (q48 : RankCircuits.Cash.L.D q49 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q50 _ _ _ (RankCircuits.Cash.L.refute _ _ q96) (RankCircuits.Cash.L.refute _ _ q96) q48 rfl
                                 have q100 := fun (q45 : RankCircuits.Cash.L.D q46 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q47 _ _ _ (RankCircuits.Cash.L.refute _ _ q98) (RankCircuits.Cash.L.refute _ _ q98) q45 rfl
                                 have q102 := fun (q15 : RankCircuits.Cash.L.D q9 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q17 _ _ _ (RankCircuits.Cash.L.refute _ _ q44) (RankCircuits.Cash.L.refute _ _ q100) q15 rfl
                                 have q103 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨10, 0, 0⟩) rfl
                                 have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) q20 rfl
                                 have q105 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                 have q106 := RankCircuits.Cash.L.posScaleD _ _ _ _ q103 q104 q105
                                 have q107 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 9⟩) rfl
                                 have q108 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q5 1 _ q32 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q5 _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5)) q33) q30
                                 have q109 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q108 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q27
                                 have q110 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q109 q24
                                 have q111 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q110 q21
                                 have q112 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q6 1 _ q67 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q6 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q6)) q68)
                                   (@RankCircuits.Cash.Proof.normAtom ℝ q4 q6) q65
                                 have q113 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q112 q62
                                 have q114 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q113 q59
                                 have q115 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q114 q56
                                 have q116 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q115 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q6) q53
                                 have q117 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q116 q50
                                 have q118 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q117 q47
                                 have q119 := @RankCircuits.Cash.Proof.normMul ℝ _ (q5 ^ 20 :) (q6 ^ 100 :) q19 q46 q9 q111 q118 q17
                                 have q120 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q121 := @RankCircuits.Cash.Proof.normNeg ℝ _ (q e * q6 ^ 100 :) q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q119 q120
                                 have q122 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 10) q121 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) q20 rfl
                                 have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) (@Eq.refl Bool true)
                                 let q126 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 9⟩ q8
                                 have q127 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q126
                                 have q128 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q124 q125 q127
                                 have q130 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q131 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
                                 have q132 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                 let q133 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 9⟩ q8
                                 have q134 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q126 (RankCircuits.Cash.Proof.leaf
                                   ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q133 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q130 q131 q132
                                 have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) q20 rfl
                                 have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                                 have q137 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ RankCircuits.Cash.Proof.eps) q9
                                 have q138 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q133 (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                   (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ RankCircuits.Cash.Proof.eps) q9 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ RankCircuits.Cash.Proof.eps) q9) q135 q136 q137
                                 have q142 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q143 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q144 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q145 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q143 q144 q132
                                 have q146 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q145 q142 q132
                                 have q149 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                 have q150 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                 have q151 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                 have q152 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q142 q151
                                 have q153 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q150 q152)
                                 have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q20 rfl
                                 have q155 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 have q156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q155 rfl
                                 have q157 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q154 q156 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q158 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q149 q157 q153
                                 have q159 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                   (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q158
                                 have q160 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨159269760562477758788067, 0, 2083324999999⟩) rfl
                                 have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨159269760562477758788067, 0, 2083324999999⟩) (⟨159269760562477758788067, 0, 2083324999999⟩) q20 rfl
                                 have q162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨159269760562477758788067, 0, 2083324999999⟩) (⟨0, 9191107623907572, 83332⟩) q155 rfl
                                 have q163 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q161 q162 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q164 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q159 q160 q163
                                 have q165 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q61
                                 have q166 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q58
                                 let q167 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q61) 1 RankCircuits.Cash.Proof.eps
                                 have q168 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q167 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q169 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q167 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q170 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q58) 1 RankCircuits.Cash.Proof.eps
                                 let q171 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q170
                                 have q172 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q169 (@RankCircuits.Cash.Proof.azr ℝ q4 q171)
                                 have q173 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q165 q166 q59 q168 q172
                                 have q174 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q173)
                                 have q175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q170) (@Eq.refl Bool true)
                                 have q176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q167) (@Eq.refl Bool true)
                                 let q177 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q167
                                 have q178 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q170) q177
                                 have q179 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q175 q176 q178
                                 have q180 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q5))
                                 have q181 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Real.log q5)
                                 let q182 := RankCircuits.Cash.Proof.pre (Real.log q5) 1 RankCircuits.Cash.Proof.eps
                                 have q183 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q182 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q184 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Real.log q6)
                                 let q185 := RankCircuits.Cash.Proof.pre (Real.log q6) 1 RankCircuits.Cash.Proof.eps
                                 have q186 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q185 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q187 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q182) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q185)
                                 have q188 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q181 q183) (RankCircuits.Cash.Proof.normNeg _ _ _ q184 q186) q187
                                 have q189 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q188 q180
                                 have q190 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q185 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q191 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q182 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q192 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q190 q191 q132
                                 have q193 := RankCircuits.Cash.L.negD _ _ 4 q192 (RankCircuits.Cash.L.packD _ _ q189)
                                 let q194 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q185
                                 let q195 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q182
                                 have q196 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q194 q195) RankCircuits.Cash.Proof.Kind.eq q193
                                 have q197 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q185) rfl
                                 have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q182) rfl
                                 have q199 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q197 q198 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 let q201 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q46) 1 RankCircuits.Cash.Proof.eps
                                 let q202 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q201
                                 let q203 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q19) 1 RankCircuits.Cash.Proof.eps
                                 let q204 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q203
                                 let q205 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q11 q202) q204
                                 have q206 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q19
                                 have q207 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q46
                                 let q208 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q203
                                 let q209 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q201
                                 have q210 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q201 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q211 := @RankCircuits.Cash.Proof.left1 ℝ _ q11 q202 q209 RankCircuits.Cash.Proof.z q11 q210 (@RankCircuits.Cash.Proof.azr ℝ q4 q11)
                                 have q212 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q203 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q213 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q11 q202) q204 q209 q208 q11 RankCircuits.Cash.Proof.z q11 q211 q212 (@RankCircuits.Cash.Proof.azr ℝ q4 q11)
                                 have q214 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q206 q207 q12 q17 (@RankCircuits.Cash.Proof.ajs ℝ q4 q208 q209) q213
                                 have q215 := @RankCircuits.Cash.L.weaken ℝ _ q9 1 3 rfl (RankCircuits.Cash.L.refute _ _ q102)
                                 have q217 := fun (q200 : RankCircuits.Cash.L.D q205 3) => RankCircuits.Cash.L.orClash _ _ _ _ q214 q215 q200
                                 have q218 := @RankCircuits.Cash.L.unpackD ℝ q4 q205 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q217)
                                 have q219 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q196 q199) q218 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q204 _ _ _
                                   (@RankCircuits.Cash.Proof.right0 ℝ _ q11 q202 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q11) (@RankCircuits.Cash.Proof.aj ℝ _ _ q202)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q204)
                                   (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                 have q220 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q174 q179) q219 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
                                   (@RankCircuits.Cash.Proof.both ℝ _ _ q177 _ q202 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.ajs ℝ _ q177 q202) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                   (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                 have q221 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q164 q220 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                   (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.right1 ℝ _ q204 _ _ _ _
                                   (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q204 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                 have q222 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q26
                                 have q223 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q23
                                 let q224 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q26) 1 RankCircuits.Cash.Proof.eps
                                 have q225 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q224 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q226 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q224 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q227 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q23) 1 RankCircuits.Cash.Proof.eps
                                 let q228 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q227
                                 have q229 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q226 (@RankCircuits.Cash.Proof.azr ℝ q4 q228)
                                 have q230 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q222 q223 q24 q225 q229
                                 have q231 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q230)
                                 have q232 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q227) (@Eq.refl Bool true)
                                 have q233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q224) (@Eq.refl Bool true)
                                 let q234 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q227
                                 let q235 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q224
                                 have q236 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q232 q233 (@RankCircuits.Cash.Proof.aj ℝ q4 q234 q235)
                                 have q237 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 83332⟩) rfl
                                 have q238 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                 have q239 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
                                 have q240 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl
                                 have q241 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 have q242 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193493, 0, 0⟩) q241 rfl
                                 have q243 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 have q244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q243 rfl
                                 have q245 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 193493, 0⟩) (⟨193493, 0, 0⟩) rfl
                                 have q246 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨83333, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q247 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q245 q246
                                 have q248 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q150 q238 q239 q240 q242 q244 q247 (@Eq.refl Bool true)
                                 have q249 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 have q250 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 83332⟩) (⟨1, 0, 0⟩) q249 rfl
                                 have q251 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 193493, 0⟩) (⟨1, 0, 83332⟩) (⟨0, 193493, 83332⟩) q155 rfl
                                 have q252 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q250 q251 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q253 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q237 q252 (RankCircuits.Cash.L.packD _ _ q248)
                                 have q254 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 193493, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q253
                                 have q255 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨479, 0, 0⟩) rfl
                                 have q256 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨479, 0, 0⟩) (⟨479, 0, 0⟩) q249 rfl
                                 have q257 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 193493, 83332⟩) (⟨479, 0, 0⟩) (⟨0, 92683147, 83332⟩) q155 rfl
                                 have q258 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q256 q257 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q259 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q254 q255 q258
                                 have q260 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q231 q236) q259 (@RankCircuits.Cash.Proof.both ℝ _ q234 q235 _ _ _ _ _
                                   (@RankCircuits.Cash.Proof.aj ℝ _ q234 _) (@RankCircuits.Cash.Proof.aj ℝ _ q235 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                 have q261 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl
                                 have q262 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q55
                                 have q263 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q170 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q264 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q170 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q265 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q55) 1 RankCircuits.Cash.Proof.eps
                                 let q266 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q265
                                 have q267 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q264 (@RankCircuits.Cash.Proof.azl ℝ q4 q266)
                                 have q268 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q166 q262 q56 q263 q267
                                 have q269 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q265 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q270 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q264 q269 q132
                                 have q271 := RankCircuits.Cash.L.negD _ _ 4 q270 (RankCircuits.Cash.L.packD _ _ q268)
                                 have q272 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q170) rfl
                                 have q273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q265) rfl
                                 let q274 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q265
                                 have q275 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q272 q273 (@RankCircuits.Cash.Proof.aj ℝ q4 q171 q274)
                                 have q276 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q261 q275 q271
                                 have q277 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q171 q274) RankCircuits.Cash.Proof.Kind.eq q276
                                 have q278 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q170) rfl
                                 have q279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q265) rfl
                                 let q280 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q170
                                 let q281 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q265
                                 have q282 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q278 q279 (@RankCircuits.Cash.Proof.aj ℝ q4 q280 q281)
                                 have q283 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q49
                                 let q284 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q49) 1 RankCircuits.Cash.Proof.eps
                                 have q285 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q284 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q286 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q284 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q287 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q284
                                 let q288 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q284
                                 have q289 := @RankCircuits.Cash.Proof.left1 ℝ _ q209 q287 q288 RankCircuits.Cash.Proof.z q209 q286 (@RankCircuits.Cash.Proof.azr ℝ q4 q209)
                                 have q290 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q283 q207 q47 q285 q289
                                 have q291 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q290)
                                 have q292 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q64
                                 let q293 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q64) 1 RankCircuits.Cash.Proof.eps
                                 have q294 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q293 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q295 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q293 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q296 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q167)
                                 have q297 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q295 q296
                                 have q298 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q292 q165 q62 q294 q297
                                 have q299 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q298)
                                 have q300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q167) rfl
                                 have q301 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q293) (@Eq.refl Bool true)
                                 let q302 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q167
                                 let q303 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q293
                                 have q304 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q300 q301 (@RankCircuits.Cash.Proof.aj ℝ q4 q302 q303)
                                 have q305 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q291 (RankCircuits.Cash.Proof.heqMul _ _ _ q299 q304) (@RankCircuits.Cash.Proof.both ℝ _ q209 q287 q302 q303 _ _ _
                                   (@RankCircuits.Cash.Proof.aj ℝ _ q209 q302) (@RankCircuits.Cash.Proof.aj ℝ _ q287 q303) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                 have q306 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q67
                                 have q307 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q185 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q308 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q6) q184
                                 have q309 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q185 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q310 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q67) 1 RankCircuits.Cash.Proof.eps
                                 let q311 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q310
                                 have q312 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q309 (@RankCircuits.Cash.Proof.azl ℝ q4 q311)
                                 have q313 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q308 q306 q68 q307 q312
                                 have q314 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q310 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q315 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q309 q314 q132
                                 have q316 := RankCircuits.Cash.L.negD _ _ 4 q315 (RankCircuits.Cash.L.packD _ _ q313)
                                 have q317 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q185) rfl
                                 have q318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q310) rfl
                                 have q319 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q317 q318 (@RankCircuits.Cash.Proof.aj ℝ _ q194 _)
                                 have q320 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q261 q319 q316
                                 have q321 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q194 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q310)) RankCircuits.Cash.Proof.Kind.eq q320
                                 have q322 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q185) rfl
                                 have q323 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q310) rfl
                                 have q324 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q322 q323 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q325 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q305 (RankCircuits.Cash.Proof.heqMul _ _ _ q321 q324) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                   (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                 have q326 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q277 q282) q325 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
                                   (@RankCircuits.Cash.Proof.both ℝ _ q280 q281 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q280 _) (@RankCircuits.Cash.Proof.aj ℝ _ q281 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                   (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                 let q327 := RankCircuits.Cash.Proof.node q234 (RankCircuits.Cash.Proof.leaf ⟨479, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 let q328 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q310
                                 let q329 := RankCircuits.Cash.Proof.node q281 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q209 q302) q328)
                                 let q330 := RankCircuits.Cash.Proof.node q280 (RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q185)
                                 let q331 := RankCircuits.Cash.Proof.node q327 q329
                                 have q332 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q327 q329) (@RankCircuits.Cash.Proof.aj ℝ q4 q330 q331)
                                 have q333 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 92683147, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q303
                                 let q334 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 92683147, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q303
                                 have q335 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q333 (@RankCircuits.Cash.Proof.aj ℝ q4 q287 q334)
                                 let q336 := RankCircuits.Cash.Proof.node q287 q334
                                 have q337 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q335 (@RankCircuits.Cash.Proof.aj ℝ q4 q235 q336)
                                 have q338 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q330 q331) (RankCircuits.Cash.Proof.node q235 q336)
                                 have q339 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q332 q337 q338
                                 have q340 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q260 q326 q339
                                 have q341 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q170 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                 have q342 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q185 (⟨100, 0, 0⟩) (⟨0, 64, 0⟩) (⟨36, 0, 0⟩) rfl
                                 have q343 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q342 (@RankCircuits.Cash.Proof.aj ℝ _ _ q11)
                                 let q344 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨36, 0, 0⟩ q185) q11
                                 have q345 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q341 q343 (@RankCircuits.Cash.Proof.azl ℝ q4 q344)
                                 have q346 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨159269760562477758788067, 0, 2083324999999⟩ RankCircuits.Cash.Proof.eps) q344
                                 have q347 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q345 q346
                                 have q348 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q167 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                 have q349 := @RankCircuits.Cash.Proof.both ℝ _ q202 q177 q209 q302 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q210 q348 q132
                                 have q350 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.node q209 q302) q328 (RankCircuits.Cash.Proof.node q202 q177) RankCircuits.Cash.Proof.z q328 q349
                                   (@RankCircuits.Cash.Proof.azl ℝ q4 q328)
                                 have q351 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q350 (@RankCircuits.Cash.Proof.aj ℝ q4 q281 q328)
                                 have q352 := @RankCircuits.Cash.Proof.aj ℝ q4 q327 (RankCircuits.Cash.Proof.node q281 q328)
                                 have q353 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q351 q352
                                 have q354 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q347 q353 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q355 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 9191107623907572, 83332⟩) (⟨0, 92683147, 83332⟩) (⟨0, 9191107716590719, 83332⟩) rfl
                                 let q356 := RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ q182
                                 have q357 := @RankCircuits.Cash.Proof.aj ℝ q4 q356 (RankCircuits.Cash.Proof.leaf ⟨0, 9191107716590719, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q358 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q355 q357
                                 let q359 := RankCircuits.Cash.Proof.node q356 (RankCircuits.Cash.Proof.leaf ⟨0, 9191107716590719, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q360 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q358 (@RankCircuits.Cash.Proof.aj ℝ q4 q359 q303)
                                 let q361 := RankCircuits.Cash.Proof.node q359 q303
                                 have q362 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q360 (@RankCircuits.Cash.Proof.aj ℝ q4 q287 q361)
                                 let q363 := RankCircuits.Cash.Proof.node q204 q235
                                 let q364 := RankCircuits.Cash.Proof.node q287 q361
                                 have q365 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q204 q235) q362 (@RankCircuits.Cash.Proof.aj ℝ q4 q363 q364)
                                 have q366 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q354 q365 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q367 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q221 q340 q366
                                 have q368 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q227 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q369 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q227 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q370 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q227
                                 have q371 := @RankCircuits.Cash.Proof.left0 ℝ _ q370 q208 q234 RankCircuits.Cash.Proof.z q208 q369 (@RankCircuits.Cash.Proof.azl ℝ q4 q208)
                                 have q372 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q223 q206 q21 q368 q371
                                 have q373 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q203 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q374 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q369 q373 q132
                                 have q375 := RankCircuits.Cash.L.negD _ _ 4 q374 (RankCircuits.Cash.L.packD _ _ q372)
                                 have q376 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q227) rfl
                                 have q377 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q203) rfl
                                 let q378 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q203
                                 have q379 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q376 q377 (@RankCircuits.Cash.Proof.aj ℝ q4 q228 q378)
                                 have q380 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q261 q379 q375
                                 have q381 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q228 q378) RankCircuits.Cash.Proof.Kind.eq q380
                                 have q382 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q227) rfl
                                 have q383 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q203) rfl
                                 have q384 := @RankCircuits.Cash.Proof.mulL ℝ _ q228 q378 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q370 q208 (RankCircuits.Cash.Proof.node q370 q208) q382 q383
                                   (@RankCircuits.Cash.Proof.aj ℝ q4 q370 q208)
                                 have q385 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q32
                                 have q386 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q29
                                 let q387 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q32) 1 RankCircuits.Cash.Proof.eps
                                 have q388 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q387 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q389 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q387 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q390 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q29) 1 RankCircuits.Cash.Proof.eps
                                 let q391 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q390
                                 have q392 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q389 (@RankCircuits.Cash.Proof.azr ℝ q4 q391)
                                 have q393 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q385 q386 q30 q388 q392
                                 have q394 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q393)
                                 have q395 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q390) (@Eq.refl Bool true)
                                 have q396 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q387) (@Eq.refl Bool true)
                                 let q397 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q387
                                 have q398 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q390) q397
                                 have q399 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q395 q396 q398
                                 let q401 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q224
                                 let q402 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q391 q401) q195
                                 have q403 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q181
                                 have q404 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q390 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 let q405 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q224
                                 have q406 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q404 (@RankCircuits.Cash.Proof.azl ℝ q4 q405)
                                 have q407 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q406 q191 (@RankCircuits.Cash.Proof.azr ℝ q4 q405)
                                 have q408 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q386 q403 q222 q27 (@RankCircuits.Cash.Proof.aj ℝ q4 q391 q195) q407
                                 have q409 := @RankCircuits.Cash.L.weaken ℝ _ q26 1 3 rfl (RankCircuits.Cash.L.refute _ _ q40)
                                 have q410 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q390 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q411 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q224 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q412 := @RankCircuits.Cash.Proof.both ℝ _ q391 q401 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q390) q405 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q410 q411 q132
                                 have q413 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q412 q183 q132
                                 have q415 := fun (q400 : RankCircuits.Cash.L.D q402 3) => RankCircuits.Cash.L.orClash _ _ _ _ q408 q409 (RankCircuits.Cash.L.negD _ _ _ q413 q400)
                                 have q416 := @RankCircuits.Cash.L.unpackD ℝ q4 q402 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q415)
                                 have q417 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q182) rfl
                                 have q418 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q390) rfl
                                 have q419 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q224) rfl
                                 let q420 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q390
                                 let q421 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q224
                                 have q422 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q418 q419 (@RankCircuits.Cash.Proof.aj ℝ q4 q420 q421)
                                 have q423 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q420 q421) (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q182)
                                 have q424 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q422 q417 q423
                                 have q425 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q394 q399) (RankCircuits.Cash.Proof.heqMul _ _ _ q416 q424) (@RankCircuits.Cash.Proof.both ℝ _ _ q397 _ _ q421 _ _
                                   (@RankCircuits.Cash.Proof.right0 ℝ _ q420 q421 _ _ q421 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q390 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q421)) (@RankCircuits.Cash.Proof.aj ℝ _ q397 _)
                                   (@RankCircuits.Cash.Proof.aj ℝ _ q421 _))
                                 have q426 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q381 q384) q425 (@RankCircuits.Cash.Proof.left1 ℝ _ q370 q208 _ _ _
                                   (@RankCircuits.Cash.Proof.right0 ℝ _ q421 _ q208 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q208 q421) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q370 _))
                                 let q428 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q52) 1 RankCircuits.Cash.Proof.eps
                                 let q429 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q194 q266) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q428)
                                 have q430 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q52
                                 have q431 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q265 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q432 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q190 q431 q132
                                 let q433 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q428
                                 have q434 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q432 (@RankCircuits.Cash.Proof.azl ℝ q4 q433)
                                 have q435 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q262 q308 q430 q53 (@RankCircuits.Cash.Proof.ajs ℝ q4 q266 q194) q434
                                 have q436 := @RankCircuits.Cash.L.weaken ℝ _ q52 1 3 rfl (RankCircuits.Cash.L.refute _ _ q96)
                                 have q438 := fun (q427 : RankCircuits.Cash.L.D q429 3) => RankCircuits.Cash.L.orClash _ _ _ _ q435 q436 (@RankCircuits.Cash.L.negD ℝ _ q429 _ 3 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q433 _ _ _
                                   (@RankCircuits.Cash.Proof.both ℝ _ q194 q266 _ _ _ _ _ q186 q269 q132) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q428 _ _ (@Eq.refl Bool true)) q132) q427)
                                 have q439 := @RankCircuits.Cash.L.unpackD ℝ q4 q429 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q438)
                                 have q440 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q428) rfl
                                 have q441 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q185) rfl
                                 have q442 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q265) rfl
                                 have q443 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q441 q442 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 let q444 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q265
                                 have q445 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q185) q444) (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q428)
                                 have q446 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q443 q440 q445
                                 have q447 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q428 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q448 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q428 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q449 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q284
                                 have q450 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q448 (@RankCircuits.Cash.Proof.azl ℝ q4 q449)
                                 have q451 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q430 q283 q50 q447 q450
                                 have q452 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q284 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q453 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q428) q449 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q428) (RankCircuits.Cash.Proof.leaf
                                   ⟨0, 1, 0⟩ q284) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q448 q452 q132
                                 have q454 := RankCircuits.Cash.L.negD _ _ 4 q453 (RankCircuits.Cash.L.packD _ _ q451)
                                 have q455 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q428) rfl
                                 have q456 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q284) (@Eq.refl Bool true)
                                 let q457 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q284
                                 have q458 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q455 q456 (@RankCircuits.Cash.Proof.aj ℝ q4 q433 q457)
                                 have q459 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q261 q458 q454
                                 have q460 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q433 q457) RankCircuits.Cash.Proof.Kind.eq q459
                                 have q461 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q428) rfl
                                 have q462 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q284) rfl
                                 have q463 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q428) q288
                                 have q464 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q461 q462 q463
                                 have q465 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q439 q446) (RankCircuits.Cash.Proof.heqMul _ _ _ q460 q464) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ q288 _
                                   (@RankCircuits.Cash.Proof.right0 ℝ _ _ q288 _ _ q288 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q428 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q288)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q288))
                                 have q466 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q182 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q467 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q182 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q468 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q387)
                                 have q469 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q467 q468
                                 have q470 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q403 q385 q33 q466 q469
                                 have q471 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q470)
                                 have q472 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q387) rfl
                                 have q473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q182) rfl
                                 let q474 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q387
                                 have q475 := @RankCircuits.Cash.Proof.aj ℝ q4 q474 (RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q182)
                                 have q476 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q472 q473 q475
                                 have q477 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q465 (RankCircuits.Cash.Proof.heqMul _ _ _ q471 q476) (@RankCircuits.Cash.Proof.left1 ℝ _ _ q288 _ _ _
                                   (@RankCircuits.Cash.Proof.right0 ℝ _ q474 _ q288 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q288 q474) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                 have q479 := @RankCircuits.Cash.L.linkOne ℝ q4 RankCircuits.Cash.L.Rules.realLaw
                                 have q480 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨8, 0, 0⟩) rfl
                                 have q481 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q20 rfl
                                 have q482 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                 have q483 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl
                                 have q484 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q20 rfl
                                 have q485 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                 have q486 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q20 rfl
                                 have q487 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q488 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q150 q150 q239 q239 q486 q487
                                 have q489 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q488 q150 q483 q239 q484 q485
                                 have q490 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q489 q489 q480 q480 q481 q482
                                 have q491 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨125, 0, 0⟩) rfl
                                 have q492 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨125, 0, 0⟩) (⟨125, 0, 0⟩) (⟨15625, 0, 0⟩) q20 rfl
                                 have q493 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                 have q494 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨25, 0, 0⟩) rfl
                                 have q495 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨5, 0, 0⟩) (⟨125, 0, 0⟩) q20 rfl
                                 have q496 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                 have q497 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨25, 0, 0⟩) q20 rfl
                                 have q498 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q499 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q238 q238 q240 q240 q497 q498
                                 have q500 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q499 q238 q494 q240 q495 q496
                                 have q501 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q500 q500 q491 q491 q492 q493
                                 have q502 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨64, 0, 0⟩) rfl
                                 have q503 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨15625, 0, 0⟩) rfl
                                 have q504 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q20 rfl
                                 have q505 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q490 q501 q502 q503 q504 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                 have q506 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999⟩) rfl
                                 have q507 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000000, 0, 0⟩) rfl
                                 have q508 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
                                 have q509 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                 have q510 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                 have q511 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q509 q510 q132
                                 have q512 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q479 q505 q506 q507 q508 q511
                                 have q513 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q20 rfl
                                 have q514 := RankCircuits.Cash.L.posScaleD _ _ _ _ q506 q513 q105
                                 have q515 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                 have q516 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q20 rfl
                                 have q517 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 1000000) q516
                                 have q518 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q517 q513
                                 have q519 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 1 1000000) q518
                                 have q520 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q519 q78 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q521 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q520 (And.right (ssmall e))
                                 have q522 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q76) rfl
                                 have q523 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q508 q522 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q524 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q507 q523 (RankCircuits.Cash.L.packD _ _ q521)
                                 have q525 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q76 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                 have q526 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q130 q525 q132
                                 have q527 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q20 rfl
                                 have q528 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q76) rfl
                                 have q529 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q527 q528 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q530 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q506 q529 (RankCircuits.Cash.L.negD _ _ _ q526 q524)
                                 have q531 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨6, 0, 0⟩) rfl
                                 have q532 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q249 rfl
                                 have q533 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q182) rfl
                                 have q534 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q155 rfl
                                 have q535 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q533 q534 (@RankCircuits.Cash.Proof.aj ℝ _ q195 _)
                                 have q536 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q195 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                 have q537 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q532 q535 q536
                                 have q539 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                 have q540 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q76)
                                 have q541 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q539 q540
                                 have q542 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                 have q543 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                 have q544 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q543 (@RankCircuits.Cash.Proof.azr ℝ q4 q195)
                                 have q545 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q542 q544 (@RankCircuits.Cash.Proof.azl ℝ q4 q195)
                                 have q547 := fun (q478 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q182) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                   (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) 1) =>
                                   have q538 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q531 q537 q478 :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q403 q512 q541 q545 1 _ _ _ (RankCircuits.Cash.L.packD _ _ q34) q514 q530 q538
                                                                                                             (@Eq.refl Bool true) :)
                                 have q548 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q549 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q182 (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
                                 have q550 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q551 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q549 q550 q132
                                 have q552 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q548 q551 q132
                                 have q553 := RankCircuits.Cash.L.negD _ _ _ q552 (RankCircuits.Cash.L.refute _ _ q547)
                                 have q554 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ q182) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                   (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) RankCircuits.Cash.Proof.Kind.ge q553
                                 have q555 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨480, 0, 0⟩) rfl
                                 have q556 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨480, 0, 0⟩) (⟨0, 480, 0⟩) q249 rfl
                                 have q557 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨480, 0, 0⟩) (⟨0, 80, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q182) rfl
                                 have q558 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨480, 0, 0⟩) (⟨0, 480, 0⟩) q155 rfl
                                 have q559 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q557 q558 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 let q560 := RankCircuits.Cash.Proof.leaf ⟨0, 80, 0⟩ q182
                                 have q561 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 480, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q560 (RankCircuits.Cash.Proof.leaf ⟨0, 480, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                 have q562 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q556 q559 q561
                                 have q563 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q554 q555 q562
                                 have q564 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                 have q565 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                 have q566 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q567 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q565 q566
                                 have q568 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q150 q567)
                                 have q569 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q565 q550 q132
                                 have q570 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q20 rfl
                                 have q571 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q155 rfl
                                 have q572 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q570 q571 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q573 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q564 q572 (RankCircuits.Cash.L.negD _ _ 1 q569 q568)
                                 have q574 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                 have q575 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q130 q574 q132
                                 have q576 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                   (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                                   (RankCircuits.Cash.L.negD _ _ _ q575 q573)
                                 have q577 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨159269760562477758788067, 0, 2083324999999⟩) (⟨0, 159269760562477758788067, 2083324999999⟩) q20 rfl
                                 have q578 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨159269760562477758788067, 0, 2083324999999⟩) (⟨9191107756507226, 0, 83332⟩) q155 rfl
                                 have q579 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q577 q578 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q580 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q576 q160 q579
                                 have q581 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 480, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 159269760562477758788067, 2083324999999⟩ RankCircuits.Cash.Proof.eps)
                                 have q582 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 480, 0⟩) (⟨9191107756507226, 0, 83332⟩) (⟨9191107716507386, 0, 83332⟩) rfl
                                 have q583 := @RankCircuits.Cash.Proof.aj ℝ q4 q560 (RankCircuits.Cash.Proof.leaf ⟨9191107716507386, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q584 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q582 q583
                                 have q585 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 159269760562477758788067, 2083324999999⟩ RankCircuits.Cash.Proof.eps)
                                   (RankCircuits.Cash.Proof.leaf ⟨0, 480, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                   (RankCircuits.Cash.Proof.node q560 (RankCircuits.Cash.Proof.leaf ⟨9191107716507386, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                 have q586 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q581 q584 q585
                                 have q587 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q563 q580 q586
                                 let q589 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q194 q311) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q293)
                                 have q590 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q310 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q591 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q190 q590 q132
                                 have q592 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q293)
                                 have q593 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q591 q592
                                 have q594 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q306 q308 q292 q65 (@RankCircuits.Cash.Proof.ajs ℝ q4 q311 q194) q593
                                 have q595 := @RankCircuits.Cash.L.weaken ℝ _ q64 1 3 rfl (RankCircuits.Cash.L.refute _ _ q88)
                                 have q597 := fun (q588 : RankCircuits.Cash.L.D q589 3) => RankCircuits.Cash.L.orClash _ _ _ _ q594 q595 (@RankCircuits.Cash.L.negD ℝ _ q589 _ 3 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                   (@RankCircuits.Cash.Proof.both ℝ _ q194 q311 _ _ _ _ _ q186 q314 q132) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q293 _ _ (@Eq.refl Bool true)) q132) q588)
                                 have q598 := @RankCircuits.Cash.L.unpackD ℝ q4 q589 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q597)
                                 have q599 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q293) rfl
                                 have q600 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q185) rfl
                                 have q601 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q310) rfl
                                 have q602 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q600 q601 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 let q603 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q310
                                 let q604 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q293
                                 have q605 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q185) q603) q604
                                 have q606 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q602 q599 q605
                                 have q607 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q587 (RankCircuits.Cash.Proof.heqMul _ _ _ q598 q606) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q604 _ _ _
                                   (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q603 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q603) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                   (@RankCircuits.Cash.Proof.aj ℝ _ _ q604) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                 have q608 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q182 (⟨0, 16, 0⟩) (⟨0, 80, 0⟩) (⟨0, 96, 0⟩) rfl
                                 let q609 := RankCircuits.Cash.Proof.leaf ⟨0, 96, 0⟩ q182
                                 have q610 := @RankCircuits.Cash.Proof.aj ℝ q4 q609 (RankCircuits.Cash.Proof.leaf ⟨9191107716507386, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q611 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q608 q610
                                 let q612 := RankCircuits.Cash.Proof.node q609 (RankCircuits.Cash.Proof.leaf ⟨9191107716507386, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q613 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q611 (@RankCircuits.Cash.Proof.aj ℝ q4 q612 q604)
                                 let q614 := RankCircuits.Cash.Proof.node q288 q474
                                 let q615 := RankCircuits.Cash.Proof.node q612 q604
                                 have q616 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q613 (@RankCircuits.Cash.Proof.aj ℝ q4 q614 q615)
                                 have q617 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q185 (⟨0, 4, 0⟩) (⟨0, 32, 0⟩) (⟨0, 36, 0⟩) rfl
                                 let q618 := RankCircuits.Cash.Proof.leaf ⟨0, 36, 0⟩ q185
                                 have q619 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 159269760562477758788067, 2083324999999⟩ RankCircuits.Cash.Proof.eps) q618
                                 have q620 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q617 q619
                                 let q621 := RankCircuits.Cash.Proof.node q444 q603
                                 have q622 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 480, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q621
                                 have q623 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q444 q603) q622
                                 let q624 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 159269760562477758788067, 2083324999999⟩ RankCircuits.Cash.Proof.eps) q618
                                 let q625 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 480, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q621
                                 have q626 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q620 q623 (@RankCircuits.Cash.Proof.aj ℝ q4 q624 q625)
                                 have q627 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q624 q625) (RankCircuits.Cash.Proof.node q614 q615)
                                 have q628 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q626 q616 q627
                                 have q629 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q477 q607 q628
                                 have q630 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q387 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                 have q631 := @RankCircuits.Cash.Proof.right1 ℝ _ q288 q474 q397 RankCircuits.Cash.Proof.z q288 q630 (@RankCircuits.Cash.Proof.azr ℝ q4 q288)
                                 have q632 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q182 (⟨0, 4, 0⟩) (⟨0, 96, 0⟩) (⟨0, 100, 0⟩) rfl
                                 let q633 := RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ q182
                                 have q634 := @RankCircuits.Cash.Proof.aj ℝ q4 q633 (RankCircuits.Cash.Proof.leaf ⟨9191107716507386, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q635 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q632 q634
                                 let q636 := RankCircuits.Cash.Proof.node q633 (RankCircuits.Cash.Proof.leaf ⟨9191107716507386, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q637 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q635 (@RankCircuits.Cash.Proof.aj ℝ q4 q636 q604)
                                 let q638 := RankCircuits.Cash.Proof.node q636 q604
                                 have q639 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q631 q637 (@RankCircuits.Cash.Proof.aj ℝ q4 q288 q638)
                                 let q640 := RankCircuits.Cash.Proof.node q208 q421
                                 let q641 := RankCircuits.Cash.Proof.node q288 q638
                                 have q642 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q639 (@RankCircuits.Cash.Proof.aj ℝ q4 q640 q641)
                                 have q643 := @RankCircuits.Cash.Proof.aj ℝ q4 q370 (RankCircuits.Cash.Proof.leaf ⟨0, 480, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 let q644 := RankCircuits.Cash.Proof.node q370 (RankCircuits.Cash.Proof.leaf ⟨0, 480, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q645 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q643 (@RankCircuits.Cash.Proof.aj ℝ q4 q644 q621)
                                 let q646 := RankCircuits.Cash.Proof.node q644 q621
                                 have q647 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q645 (@RankCircuits.Cash.Proof.aj ℝ q4 q624 q646)
                                 have q648 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q624 q646) (RankCircuits.Cash.Proof.node q640 q641)
                                 have q649 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q647 q642 q648
                                 have q650 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q426 q629 q649
                                 have q651 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨159269760562477758788067, 0, 2083324999999⟩) (⟨0, 159269760562477758788067, 2083324999999⟩) rfl
                                 have q652 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q185 (⟨36, 0, 0⟩) (⟨0, 36, 0⟩) rfl
                                 have q653 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q652 (@RankCircuits.Cash.Proof.azl ℝ q4 q11)
                                 have q654 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q651 q653 (@RankCircuits.Cash.Proof.azl ℝ q4 q11)
                                 have q655 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q265 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                 have q656 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q310 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                 have q657 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q655 q656 q132
                                 have q658 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q227 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                 have q659 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨479, 0, 0⟩) (⟨0, 480, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q660 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q661 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q658 q659 q660
                                 have q662 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q663 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q661 q657 q662
                                 have q664 := @RankCircuits.Cash.Proof.aj ℝ q4 q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q665 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q654 q663 q664
                                 have q666 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q224 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                 have q667 := @RankCircuits.Cash.Proof.both ℝ _ q204 q235 q208 q421 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q212 q666 q132
                                 have q668 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q293 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                 have q669 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q182 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
                                 have q670 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 9191107716590719, 83332⟩) (⟨9191107716507386, 0, 83332⟩) (⟨0, 1, 0⟩) rfl
                                 have q671 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q669 q670 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                 have q672 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q673 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q671 q668 q672
                                 have q674 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q675 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q286 q673 q674
                                 have q676 := @RankCircuits.Cash.Proof.both ℝ _ q363 q364 q640 q641 RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q667 q675 q674
                                 have q677 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q665 q676 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q678 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q367 q650 q677
                                 have q680 := fun (q1 : ¬10 ≤ q e * t e) => have q123 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q122 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                   have q129 := (RankCircuits.Cash.L.posScaleD _ _ _ 1 q107 q128 (RankCircuits.Cash.L.packD _ _ q123) :); have q139 := (RankCircuits.Cash.L.posScaleD _ _ _ 2 q103 q138
                                   (RankCircuits.Cash.L.negD _ _ _ q134 q129) :); have q141 := (fun (q3 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                   (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                   (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) 5) =>
                                   RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q12 (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.L.linkAtom ℝ _ _ _)
                                   (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.epsL ℝ _ _) rfl)
                                   (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) q14 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ q11 _ q11 (@RankCircuits.Cash.Proof.left1 ℝ _ q11 _ _ _ q11 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                   (@RankCircuits.Cash.Proof.azr ℝ _ q11)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q11)) _ _ _ _ (RankCircuits.Cash.L.refute _ _ q102) q106 q139 q3 rfl :);
                                   have q147 := (RankCircuits.Cash.L.negD _ _ _ q146 (RankCircuits.Cash.L.refute _ _ q141) :); have q148 := (@RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node
                                   (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q147 :);
                                   have q679 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q148 q678 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ q11 _ _ _ _
                                   (@RankCircuits.Cash.Proof.cLeaf ℝ _ q10 _ _ (@Eq.refl Bool true)) q548 q132) q550 q132) :); (RankCircuits.Cash.Proof.hfalse q679 :)
                                 exact Classical.byContradiction q680)
  have a0 := T.Amin k
  have t0 := tmin e
  have g : 1 - q e/2 ≤ (1-e.s^30)^2 := by nlinarith only [a, sq_nonneg (e.s^30)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right g (mul_nonneg ((t_pos _).le.trans a0) (t_pos _).le))
  have qp : 0 ≤ q e := by unfold q; positivity
  linarith only [a0,t0,mul_nonneg qp (show 0 ≤ 1 + t e + T.A k by linarith),
    mul_le_mul_of_nonneg_right b ((t_pos _).le.trans a0)]

theorem rows_ge (k : T.Key) :
    (1 - q e) * l e * (1+t e) * (1+T.A k) ≤ T.rows k := by
  have h : _ ≤ l e * (T.tile k).mass / Z.mass := (le_div_iff₀ Z.mass_pos).mpr
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (T.relative k) (by positivity) :
      l e * ((1-e.s^30)^2 * (T.A k * t e)) * Z.mass ≤ _)
  have g := (mul_le_mul_of_nonneg_left (T.weaken k) (Nat.cast_nonneg (l e))).trans h
  have fl := Nat.lt_floor_add_one (l e * (T.tile k).mass / Z.mass)
  have : (1:ℝ) ≤ l e := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (l e))
  unfold rows
  linarith only [g,fl,this]

def rowMap : (Σ k, Fin (T.rows k)) ↪ Fin (m e Z) :=
  Nonempty.some (by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_sigma, Fintype.card_fin]
    rw [← Nat.cast_le (α := ℝ), Nat.cast_sum]
    calc
      _ ≤ ∑ k, l e * (T.tile k).mass / Z.mass :=
        Finset.sum_le_sum fun k _ => Nat.floor_le
          (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (T.tile k).mass_pos.le) Z.mass_pos.le)
      _ ≤ m e Z := by
        rw [← Finset.sum_div, ← Finset.mul_sum, div_le_iff₀ Z.mass_pos]
        exact (mul_le_of_le_one_right (Nat.cast_nonneg _) T.tiles_upper).trans (m_lower e Z))

end Target
end Huge
end OAI.NumberTheory.EllipticRank.Apex
