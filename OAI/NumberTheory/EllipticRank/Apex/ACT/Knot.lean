-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Cert
public import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

/-- Subdivision center, total width `w`. -/
def knot (w : ℝ) {n : ℕ} (i : Fin n) : ℝ :=
  (i.val + 1/2 : ℝ) * (w/n) - w/2

variable {w : ℝ} (hw : 0 < w) {n : ℕ}

include hw

theorem abs_knot_add (i : Fin n) :
    |knot w i| + w/n/2 ≤ w/2 := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := |knot w i| + w / Nat.cast n / 2
   let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q6 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast n)
   let q7 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps
   have q8 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q9 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7
   have q10 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q6 q8) (@RankCircuits.Cash.Proof.azl ℝ q5 q9)
   have q12 := fun (q4 : @Eq ℝ (Nat.cast n) 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q10 q4
   let q14 : ℝ := (Nat.cast n)⁻¹
   let q15 := RankCircuits.Cash.Proof.pre q14 1 RankCircuits.Cash.Proof.eps
   have q16 := RankCircuits.Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q15)
   have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
   have q18 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q6 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q14) q17
   let q19 := RankCircuits.Cash.Proof.pre (Nat.cast n) 1 q15
   have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q21 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q18 q20) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q23 := fun (q13 : Nat.cast n * q14 = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q21 q13
   have q24 := @RankCircuits.Cash.Rules.inv_rule ℝ q5 (Nat.cast n)
   have q25 := And.right (And.right (And.right (And.right q24)))
   have q27 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl
   have q28 := And.left (@RankCircuits.Cash.Rules.fin_bound ℝ q5 n i)
   have q29 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ q5) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q28
   have q30 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q27 q29 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q31 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast i.val)
   have q32 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q31 (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q34 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast i.val) 1 RankCircuits.Cash.Proof.eps
   have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q36 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
   have q37 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q33 q35 q36
   have q38 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast i.val) RankCircuits.Cash.Proof.eps) _ _ q32 q37
   have q39 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q40 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
   have q41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q6 q38 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q39 q40)
   have q42 := @RankCircuits.Cash.Proof.sendGap ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) i.val n rfl (@Fin.isLt n i)
   have q43 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q30 (RankCircuits.Cash.Proof.certify _ _ _ _ q41 q42) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q33
     (@RankCircuits.Cash.Proof.azl ℝ _ _)) q35 (@RankCircuits.Cash.Proof.azr ℝ _ _))
   have q44 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q46 := fun (q26 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q9) => have q45 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q26 q43 q44 :); (RankCircuits.Cash.Proof.hfalse q45 :)
   let q47 := RankCircuits.Cash.Proof.pre w 1 RankCircuits.Cash.Proof.eps
   have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q47) rfl
   have q49 := @RankCircuits.Cash.Proof.preR ℝ _ w q19 RankCircuits.Cash.Proof.eps q19 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q19)
   have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q49 (@Eq.refl Bool true)
   let q51 := RankCircuits.Cash.Proof.pre w 1 q19
   have q52 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q51)
   have q53 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q48 q50 q52
   have q54 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left (Or.imp q12 q23 q25) q46) q53
   have q55 := @RankCircuits.Cash.Rules.div_rule ℝ q5 (w / Nat.cast n) 2
   have q56 := @RankCircuits.Cash.Rules.div_rule ℝ q5 w (Nat.cast n)
   have q57 := RankCircuits.Cash.Proof.preL w _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q15)
   have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
   have q59 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 w) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q14) q58
   have q60 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
   have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q60 rfl
   have q62 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) q61
   let q63 := RankCircuits.Cash.Proof.pre w 1 q15
   have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q63) rfl
   have q65 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q56 q59) q62 q64
   let q66 := (Nat.cast i.val + 1 / 2) * (w / Nat.cast n) - w / 2
   let q67 := |q66|
   let q68 := RankCircuits.Cash.Proof.pre q67 1 RankCircuits.Cash.Proof.eps
   let q69 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q68
   let q70 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q63
   have q71 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q67) (Eq.trans q55 q65) (@RankCircuits.Cash.Proof.aj ℝ q5 q69 q70)
   have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q47) rfl
   have q73 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 w) q62 q72
   have q74 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 w 2) q73
   have q75 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q47 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q76 := RankCircuits.Cash.Proof.normSub q3 _ _ _ _ q71 (RankCircuits.Cash.Proof.normNeg _ _ _ q74 q75) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q78 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q36
   have q79 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47)
   have q80 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 w) q78 q79
   have q81 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q80 hw
   have q84 := fun (q82 : 0 < q14) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q14 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q14)
     (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q36) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q82
   have q87 := fun (q85 : @LE.le ℝ _ (Nat.cast n) 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q10 q85
   have q88 := Or.imp q84 q87 (And.left (And.right (And.right q24)))
   have q91 := fun (q89 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q9) => have q90 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q89 q43 q44 :); (RankCircuits.Cash.Proof.hfalse q90 :)
   have q92 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q81 (Or.resolve_right q88 q91) q58
   have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q63) rfl
   have q94 := RankCircuits.Cash.Proof.preR (Nat.cast n) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q15)
   have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL w _ _ _ 1 q94) (@Eq.refl Bool true)
   have q96 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q93 q95 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q97 := RankCircuits.Cash.Proof.preL q14 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q34)
   have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL w _ _ _ 1 q97) (@Eq.refl Bool true)
   have q99 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q96 q98 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q100 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q92 (RankCircuits.Cash.Proof.certify _ _ _ _ q41 q42) q99
   let q102 := |q66|
   have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q60 rfl
   have q104 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q62 q103
   have q105 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 2) q104
   have q106 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q31 q105 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q63) rfl
   have q108 := RankCircuits.Cash.Proof.preR q14 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q34)
   have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR w _ _ _ 1 q108) (@Eq.refl Bool true)
   have q110 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q107 q109 (@RankCircuits.Cash.Proof.aj ℝ _ q70 _)
   have q111 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q106 (Eq.trans q56 q59) q110
   have q112 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q111 (RankCircuits.Cash.Proof.normNeg _ _ _ q74 q75) (@RankCircuits.Cash.Proof.left1 ℝ _ q70 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q70 _))
   have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q114 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q68
   have q115 := @RankCircuits.Cash.Proof.normNeg ℝ _ q67 q69 q114 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q67) q113
   let q116 := RankCircuits.Cash.Proof.pre w 1 (RankCircuits.Cash.Proof.pre q14 1 q34)
   let q117 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q116
   let q118 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q47
   let q119 := RankCircuits.Cash.Proof.node q117 q118
   have q120 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q114 q70) q119
   have q121 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q70 q114) q120
   have q122 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q112 q115 q121
   have q124 := fun (q101 : q102 = q66) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q122 q101
   have q126 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q63 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q127 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q116 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q128 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q47 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q129 := @RankCircuits.Cash.Proof.both ℝ _ q117 q118 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q116) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 1⟩ q47) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q127 q128 q36
   have q130 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q126 q129 q36
   have q131 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q112 q130) q115 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q114 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q114)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q133 := fun (q125 : q102 = -q66) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q131 q125
   have q134 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q5 q66)
   let q136 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q63
   let q137 := RankCircuits.Cash.Proof.node q114 q136
   have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL w _ _ _ 1 q97) rfl
   have q139 := @RankCircuits.Cash.Proof.hmul ℝ _ RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q63) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q34) q117 q92 q29 q138
   have q140 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q69 q70) q119
   have q141 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q118 q117) q140
   have q143 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q144 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q63 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q145 := @RankCircuits.Cash.Proof.both ℝ _ q114 q136 q69 q70 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q143 q144 q36
   have q146 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q116 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q147 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q116) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 1⟩ q47) q117 q118 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q146 q75 q36
   have q148 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q145 q147 q36
   have q152 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q63 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q153 := @RankCircuits.Cash.Proof.right1 ℝ _ q114 q70 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q63) q136 q137 q152 (@RankCircuits.Cash.Proof.aj ℝ q5 q114 q136)
   let q154 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q51
   have q155 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q153 (@RankCircuits.Cash.Proof.aj ℝ q5 q154 q137)
   have q156 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q146 (@RankCircuits.Cash.Proof.azl ℝ q5 q118)
   have q157 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q154 q137) q118
   have q158 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q155 q156 q157
   have q160 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q47 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
   have q161 := @RankCircuits.Cash.Proof.aj ℝ q5 q154 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q47)
   have q162 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q113 q126 q36
   have q163 := @RankCircuits.Cash.Proof.right1 ℝ _ q154 q137 (RankCircuits.Cash.Proof.node q69 q70) RankCircuits.Cash.Proof.z q154 q162 (@RankCircuits.Cash.Proof.azr ℝ q5 q154)
   have q164 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q163 q160 q161
   have q167 := fun (q1 : ¬q3 ≤ w / 2) => have q77 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q76 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
     have q142 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q77 q139 q141 :); have q150 := (fun (q135 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q137
     (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q116) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q47)))) => have q149 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q135 q142 q148 :);
     (RankCircuits.Cash.Proof.hfalse q149 :) :); have q151 := (Or.resolve_right (Or.imp q124 q133 (And.right (And.right q134))) q150 :); have q159 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q100 q151 q158 :);
     have q165 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q77 q159 q164 :); have q166 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q54 q165
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ q154 _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q51 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q47 _ _ (@Eq.refl Bool true)) q36) :); (RankCircuits.Cash.Proof.hfalse q166 :)
   exact Classical.byContradiction q167)

omit hw

theorem knot_separate {i j : Fin n} (h : i ≠ j) :
    w/n ≤ |knot w i - knot w j| := by
  have : i.val ≠ j.val := fun e => h (Fin.ext e)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := knot w i - knot w j
   let q3 := |q2|
   let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q6 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast j.val)
   have q7 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast i.val)
   have q8 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q7 (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q9 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q10 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast i.val) 1 RankCircuits.Cash.Proof.eps
   have q11 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
   have q13 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q9 q11 q12
   have q14 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast i.val) RankCircuits.Cash.Proof.eps) _ _ q8 q13
   let q15 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast j.val) 1 RankCircuits.Cash.Proof.eps
   have q16 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   let q17 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
   have q18 := @RankCircuits.Cash.Proof.aj ℝ q5 q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
   have q19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q6 q14 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q16 q18)
   have q21 := fun (q4 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt i.val j.val) => have q20 := (@RankCircuits.Cash.Proof.sendGap ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) i.val j.val rfl q4 :);
     (RankCircuits.Cash.Proof.certify _ _ _ _ q19 q20 :)
   have q23 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q6 (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q25 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q9 q24 q12
   have q26 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast j.val) RankCircuits.Cash.Proof.eps) _ _ q23 q25
   let q27 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
   have q28 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10) q27
   have q29 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q7 q26 q28
   have q31 := fun (q22 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt j.val i.val) => have q30 := (@RankCircuits.Cash.Proof.sendGap ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) j.val i.val rfl q22 :);
     (RankCircuits.Cash.Proof.certify _ _ _ _ q29 q30 :)
   have q32 := Or.imp q21 q31 (RankCircuits.Cash.Proof.neCases _ _ _ this)
   have q34 := @RankCircuits.Cash.Rules.div_rule ℝ q5 w (Nat.cast n)
   let q35 : ℝ := (Nat.cast n)⁻¹
   have q36 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre q35 1 RankCircuits.Cash.Proof.eps)
   have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL w _ _ _ 1 q36) rfl
   have q38 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 w) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q35) q37
   let q39 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q41 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q40
   let q42 := RankCircuits.Cash.Proof.pre w 1 (RankCircuits.Cash.Proof.pre q35 1 RankCircuits.Cash.Proof.eps)
   let q43 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q42
   have q44 := @RankCircuits.Cash.Proof.aj ℝ q5 q43 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
   have q45 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q34 q38) q41 q44
   have q47 := And.left (@RankCircuits.Cash.Rules.abs_rule ℝ q5 q2)
   have q48 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ _) q12) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q47
   have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q42) rfl
   have q51 := RankCircuits.Cash.Proof.preL q35 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q15)
   have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL w _ _ _ 1 q51) (@Eq.refl Bool true)
   have q53 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q50 q52 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q54 := RankCircuits.Cash.Proof.preL q35 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q10)
   have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL w _ _ _ 1 q54) (@Eq.refl Bool true)
   have q56 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q53 q55 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q58 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q59 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
   have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q59 rfl
   have q61 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) q60
   have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q59 rfl
   have q63 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q61 q62
   have q64 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 2) q63
   have q65 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q7 q64 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q42) rfl
   have q67 := RankCircuits.Cash.Proof.preR q35 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q10)
   have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR w _ _ _ 1 q67) (@Eq.refl Bool true)
   have q69 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q66 q68 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q70 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q65 (Eq.trans q34 q38) q69
   have q71 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre w 1 RankCircuits.Cash.Proof.eps)
   have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q71 rfl
   have q73 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 w) q61 q72
   have q74 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 w 2) q73
   have q75 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre w 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q76 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q70 (RankCircuits.Cash.Proof.normNeg _ _ _ q74 q75) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q77 := RankCircuits.Cash.Proof.preR q35 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q15)
   have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR w _ _ _ 1 q77) (@Eq.refl Bool true)
   have q79 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q66 q78 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q80 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ q6 q64 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) (Eq.trans q34 q38) q79
   have q81 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q80 (RankCircuits.Cash.Proof.normNeg _ _ _ q74 q75) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q82 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre w 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q83 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q42 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   let q84 := RankCircuits.Cash.Proof.pre w 1 (RankCircuits.Cash.Proof.pre q35 1 q15)
   have q85 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q86 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q83 q85 q12
   have q87 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q82 q86 q12
   have q88 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q76 (RankCircuits.Cash.Proof.normNeg _ _ _ q81 q87) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q82
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q83 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q90 := RankCircuits.Cash.Proof.pre w 1 (RankCircuits.Cash.Proof.pre q35 1 q10)
   have q91 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q92 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q91 q89 q12
   have q93 := RankCircuits.Cash.Proof.normNeg (knot w i - ((Nat.cast j.val + 1 / 2) * (w / Nat.cast n) - w / 2)) _ _ q88 q92
   have q94 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q95 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q84
   let q96 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q90
   let q97 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q84
   have q98 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q90) q95 q96 q97 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q94 q85 q12
   have q99 := RankCircuits.Cash.Proof.normNeg (-q2) _ _ q93 q98
   have q100 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q99 (@RankCircuits.Cash.Proof.right1 ℝ _ q96 q97 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q97) (@RankCircuits.Cash.Proof.aj ℝ _ q96 _))
   have q101 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q5 q2)
   have q102 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q100 (And.left (And.right q101))
   have q103 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q39) q97 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q39) RankCircuits.Cash.Proof.z q97 q40 (@RankCircuits.Cash.Proof.azl ℝ q5 q97)
   have q104 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q103 (@RankCircuits.Cash.Proof.aj ℝ q5 q43 q97)
   have q105 := @RankCircuits.Cash.Proof.aj ℝ q5 q96 (RankCircuits.Cash.Proof.node q43 q97)
   have q106 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q104 q105
   have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL w _ _ _ 1 q54) rfl
   have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL w _ _ _ 1 q51) rfl
   let q113 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q42
   have q114 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q50 q112 (@RankCircuits.Cash.Proof.aj ℝ q5 q113 q97)
   have q115 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.node q113 q97) q96
   have q116 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q114 q111 q115
   have q118 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q93 (@RankCircuits.Cash.Proof.right1 ℝ _ _ q95 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q95) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))) (And.left q101)
   have q119 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q39) q95 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q39) RankCircuits.Cash.Proof.z q95 q40 (@RankCircuits.Cash.Proof.azl ℝ q5 q95)
   have q120 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q119 (@RankCircuits.Cash.Proof.aj ℝ q5 q43 q95)
   have q121 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q90) (RankCircuits.Cash.Proof.node q43 q95)
   have q122 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q120 q121
   have q126 := fun (q1 : ¬w / Nat.cast n ≤ q3) => have q46 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q45 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
     have q49 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q46 q48 (@RankCircuits.Cash.Proof.left1 ℝ _ q43 _ _ _ q43 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q39 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q43)) :);
     have q107 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q102 q46 q106 :); have q109 := (fun (q33 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.node q17
     (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 : RankCircuits.Cash.Proof.Q } q10))) => have q57 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q49 q33 q56 :);
     have q108 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q57 q107 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q96 _ _ _ _ q94 (@RankCircuits.Cash.Proof.both ℝ _ _ q95 q43 q97 _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q42 _ _ (@Eq.refl Bool true)) q85 q12) q12) :); (RankCircuits.Cash.Proof.hfalse q108 :) :); have q123 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q118 q46 q122 :); have q125 := (fun
     (q110 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.node q27 (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 : RankCircuits.Cash.Proof.Q } q10))) =>
     have q117 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q49 q110 q116 :); have q124 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q117 q123
     (@RankCircuits.Cash.Proof.both ℝ _ q96 _ _ _ _ _ _ q91 (@RankCircuits.Cash.Proof.both ℝ _ q113 q97 q43 q95 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q42 _ _ (@Eq.refl Bool true)) q89 q12) q12) :);
     (RankCircuits.Cash.Proof.hfalse q124 :) :); (Or.elim q32 q109 q125 :)
   exact Classical.byContradiction q126)

theorem knot_unique {i j : Fin n} {x : ℝ} (hi : |x - knot w i| < w/n/2)
    (hj : |x - knot w j| ≤ w/n/2) : i = j := by
  by_contra h
  (set_option backward.isDefEq.respectTransparency false in
   let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q4 := knot w j
   let q5 := knot w i - q4
   have q6 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (knot w i)
   let q7 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
   have q8 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) q8
   let q10 := RankCircuits.Cash.Proof.pre (knot w i) 1 RankCircuits.Cash.Proof.eps
   let q11 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   let q12 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7
   have q13 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q6 q9 (@RankCircuits.Cash.Proof.ajs ℝ q3 q11 q12)
   let q14 := RankCircuits.Cash.Proof.pre |q5| 1 RankCircuits.Cash.Proof.eps
   have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (|q5|)) q15
   let q17 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   let q18 := RankCircuits.Cash.Proof.node q11 q17
   have q19 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q11 q17) (@RankCircuits.Cash.Proof.aj ℝ q3 q12 q18)
   have q20 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q13 q16 q19
   have q22 := fun (q2 : |q5| = q5) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q20 q2
   have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q26 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
   have q27 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q24 q25 q26
   have q28 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10) q17
   let q29 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
   let q30 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10) q17
   have q31 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q28 (@RankCircuits.Cash.Proof.aj ℝ q3 q29 q30)
   have q32 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q13 q27) q16 q31
   have q34 := fun (q23 : |q5| = -q5) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q32 q23
   have q35 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q3 q5)
   have q37 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q38 := @RankCircuits.Cash.Rules.div_rule ℝ q3 (w / Nat.cast n) 2
   have q39 := @RankCircuits.Cash.Rules.div_rule ℝ q3 w (Nat.cast n)
   have q40 := @RankCircuits.Cash.Proof.normAtom ℝ q3 ((Nat.cast n)⁻¹)
   have q41 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast n)⁻¹ 1 RankCircuits.Cash.Proof.eps)
   have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL w _ _ _ 1 q41) rfl
   have q43 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 w) q40 q42
   have q44 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
   have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q44 rfl
   have q46 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 2) q45
   let q47 := RankCircuits.Cash.Proof.pre w 1 (RankCircuits.Cash.Proof.pre (Nat.cast n)⁻¹ 1 RankCircuits.Cash.Proof.eps)
   have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q47) rfl
   have q49 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q39 q43) q46 q48
   have q50 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (|x - q4|)
   let q51 := RankCircuits.Cash.Proof.pre |x - q4| 1 RankCircuits.Cash.Proof.eps
   have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q53 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q47
   have q54 := @RankCircuits.Cash.Proof.aj ℝ q3 q53 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q51)
   have q55 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q38 q49) (RankCircuits.Cash.Proof.normNeg _ _ _ q50 q52) q54
   have q56 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q55 hj
   let q57 := |x - knot w i|
   have q58 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 x) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q11 _ q6 q25) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q59 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q61 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q59 q60 q26
   have q62 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q63 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q62 q25 q26
   have q64 := RankCircuits.Cash.Proof.normNeg _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q58 q61) q63
   have q65 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q57) q64 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q66 := @RankCircuits.Cash.Rules.abs_rule ℝ q3 (x - knot w i)
   have q67 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q65 (And.left (And.right (And.right q66)))
   have q68 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre q57 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q69 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q57) q68
   have q70 := @RankCircuits.Cash.Proof.ajs ℝ q3 q53 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q57 1 RankCircuits.Cash.Proof.eps))
   have q71 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q38 q49) q69 q70
   have q72 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q71 hi
   let q74 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps)
   have q75 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q11 _ _ _ q68 q60 q26) (@RankCircuits.Cash.Proof.azr ℝ q3 q74)
   let q76 := RankCircuits.Cash.Proof.node q53 q17
   have q77 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q75 (@RankCircuits.Cash.Proof.aj ℝ q3 q74 q76)
   have q78 := @RankCircuits.Cash.Proof.aj ℝ q3 q12 (RankCircuits.Cash.Proof.node q74 q76)
   have q80 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q50 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ x q4 q74 q12 _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 x) q9
     (@RankCircuits.Cash.Proof.ajs ℝ _ q74 q12)) (@RankCircuits.Cash.Proof.both ℝ _ q12 q74 q29 _ _ _ _ q24 q59 q26)) (@RankCircuits.Cash.Proof.right1 ℝ _ q29 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     (@RankCircuits.Cash.Proof.aj ℝ _ q29 _))
   have q81 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q3 (x - q4))
   have q82 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q80 (And.left q81)
   have q83 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q84 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q39 q43) q83
   let q85 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   let q86 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q47
   have q87 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (|q5|)) q84 (@RankCircuits.Cash.Proof.ajs ℝ q3 q85 q86)
   have q88 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q87 (@knot_separate w _ _ _ h)
   let q89 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q51
   let q90 := RankCircuits.Cash.Proof.node q86 q89
   have q91 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q89 q86) (@RankCircuits.Cash.Proof.aj ℝ q3 q90 q85)
   let q92 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps)
   let q93 := RankCircuits.Cash.Proof.node q90 q85
   have q94 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q91 (@RankCircuits.Cash.Proof.aj ℝ q3 q92 q93)
   have q95 := @RankCircuits.Cash.Proof.aj ℝ q3 q29 (RankCircuits.Cash.Proof.node q92 q93)
   have q96 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q82 q88 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q94 q95)
   have q97 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q98 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q47 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
   let q99 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q47
   have q100 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q98 (@RankCircuits.Cash.Proof.aj ℝ q3 q99 q89)
   let q101 := RankCircuits.Cash.Proof.node q99 q89
   have q102 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q100 q97 (@RankCircuits.Cash.Proof.azr ℝ q3 q101)
   have q103 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q59 q102 (@RankCircuits.Cash.Proof.azl ℝ q3 q101)
   have q104 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q24 q103 (@RankCircuits.Cash.Proof.azl ℝ q3 q101)
   have q107 := fun (q36 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q12 q18)) => have q73 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q72 q36
     (@RankCircuits.Cash.Proof.right1 ℝ _ q12 q18 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ q53 q11 q17 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q11) (@RankCircuits.Cash.Proof.aj ℝ _ q53 q17) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     (@RankCircuits.Cash.Proof.aj ℝ _ q12 _)) :); have q79 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q67 q73 (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q77 q78) :);
     have q105 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q79 q96 q104 :); have q106 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q56 q105
     (@RankCircuits.Cash.Proof.both ℝ _ q53 _ q99 q89 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q47 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q51 _ _ rfl) q26) :); (RankCircuits.Cash.Proof.hfalse q106 :)
   have q109 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q57 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q57) (RankCircuits.Cash.Proof.normNeg _ _ _ q58 q61)
     (@RankCircuits.Cash.Proof.right1 ℝ _ q92 q11 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q11) (@RankCircuits.Cash.Proof.aj ℝ _ q92 _))) (And.left (And.right q66))
   have q111 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ q11 _ _ _ _ _ q68 q25 q26) (@RankCircuits.Cash.Proof.azr ℝ q3 q92)
   have q112 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q111 (@RankCircuits.Cash.Proof.aj ℝ q3 q92 q76)
   have q113 := @RankCircuits.Cash.Proof.aj ℝ q3 q29 (RankCircuits.Cash.Proof.node q92 q76)
   have q114 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q112 q113
   have q116 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q8 q62 q26
   have q117 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ x q4 q74 q12 _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 x) q9 (@RankCircuits.Cash.Proof.ajs ℝ _ q74 q12))
     (@RankCircuits.Cash.Proof.both ℝ _ q12 q74 q29 q92 _ _ _ q24 q59 q26)) q116
   have q118 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q50 q117 (@RankCircuits.Cash.Proof.right1 ℝ _ q12 q74 q89 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q89 q74) (@RankCircuits.Cash.Proof.aj ℝ _ q12 _))
   have q119 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q118 (And.left (And.right q81))
   have q120 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q119 q88 (@RankCircuits.Cash.Proof.left1 ℝ _ q12 _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q74 q89 _ q93 _ q91 (@RankCircuits.Cash.Proof.aj ℝ _ q74 q93))
     (@RankCircuits.Cash.Proof.aj ℝ _ q12 _))
   have q123 := fun (q108 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q29 q30)) => have q110 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q72 q108
     (@RankCircuits.Cash.Proof.right1 ℝ _ q29 q30 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ q53 _ q17 _ q76 _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q53 q17) (@RankCircuits.Cash.Proof.aj ℝ _ _ q76))
     (@RankCircuits.Cash.Proof.aj ℝ _ q29 _)) :); have q115 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q109 q110 q114 :);
     have q121 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q115 q120 (@RankCircuits.Cash.Proof.both ℝ _ q29 _ q12 _ _ q101 q101 q8
     (@RankCircuits.Cash.Proof.both ℝ _ q92 q76 q74 q93 _ q101 q101 q62 q102 (@RankCircuits.Cash.Proof.azl ℝ q3 q101)) (@RankCircuits.Cash.Proof.azl ℝ q3 q101)) :);
     have q122 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q56 q121 (@RankCircuits.Cash.Proof.both ℝ _ q53 _ q99 q89 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q47 _ _ rfl)
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q51 _ _ rfl) q26) :); (RankCircuits.Cash.Proof.hfalse q122 :)
   have q124 := Or.elim (Or.imp q22 q34 (And.right (And.right q35))) q107 q123
   exact Classical.byContradiction (fun (q1 : ¬False) => q124))

include hw in
theorem knot_cover (hn : 0 < n) {x : ℝ} (hx : |x| ≤ w/2) :
    ∃ i : Fin n, |x - knot w i| ≤ w/n/2 := by
  let i := min ⌊(x+w/2)/(w/n)⌋₊ (n-1)
  have : i < n := lt_of_le_of_lt (min_le_right ..) (by omega)
  refine ⟨⟨i,this⟩, ?_⟩
  unfold knot
  change |x - ((i + 1/2 : ℝ)*_ - w/2)| ≤ _
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := w / Nat.cast n
   let q4 := x - ((Nat.cast i + 1 / 2) * q3 - w / 2)
   let q5 := |q4|
   let q7 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q8 := |q4|
   have q9 := @RankCircuits.Cash.Proof.epsL ℝ q7 RankCircuits.Cash.Proof.eps
   have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q9 rfl
   have q11 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q7 2) q10
   have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q9 rfl
   have q13 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q7) q11 q12
   have q14 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q7 1 2) q13
   let q15 := (x + w / 2) / q3
   let q16 := ⌊q15⌋₊
   let q17 := n - 1
   let q18 : ℝ := Nat.cast q16
   let q19 := min q18 (Nat.cast q17)
   have q20 := Eq.trans (@RankCircuits.Cash.Rules.castNatMin ℝ q7 q16 q17) (@RankCircuits.Cash.Proof.normAtom ℝ q7 q19)
   let q21 := RankCircuits.Cash.Proof.pre q19 1 RankCircuits.Cash.Proof.eps
   have q22 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps)
   have q23 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q20 q14 q22
   have q24 := @RankCircuits.Cash.Rules.div_rule ℝ q7 w (Nat.cast n)
   let q25 : ℝ := (Nat.cast n)⁻¹
   let q26 := RankCircuits.Cash.Proof.pre q25 1 RankCircuits.Cash.Proof.eps
   have q27 := RankCircuits.Cash.Proof.preL w _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q26)
   have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
   have q29 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 w) (@RankCircuits.Cash.Proof.normAtom ℝ q7 q25) q28
   let q30 := RankCircuits.Cash.Proof.pre w 1 q26
   have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsL ℝ q7 q30) rfl
   have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ w q21 q26 _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q25 q21 _ q21 1 (@RankCircuits.Cash.Proof.epsR ℝ _ q21))) rfl
   have q33 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q31 q32 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q34 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q23 (Eq.trans q24 q29) q33
   let q35 := RankCircuits.Cash.Proof.pre w 1 RankCircuits.Cash.Proof.eps
   have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q35) rfl
   have q37 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 w) q11 q36
   have q38 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q7 w 2) q37
   have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q35 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q40 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q34 (RankCircuits.Cash.Proof.normNeg _ _ _ q38 q39) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q41 := @RankCircuits.Cash.Proof.azl ℝ q7 RankCircuits.Cash.Proof.z
   let q42 := RankCircuits.Cash.Proof.pre w 1 (RankCircuits.Cash.Proof.pre q25 1 q21)
   have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q44 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q30 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q45 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q35 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q46 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q44 q45 q41
   have q47 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q43 q46 q41
   have q48 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 x) (RankCircuits.Cash.Proof.normNeg _ _ _ q40 q47) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q49 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
   have q50 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q51 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q5) q50
   let q52 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q35
   let q53 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q49
   let q54 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q30
   let q55 := RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps
   let q56 := RankCircuits.Cash.Proof.node q54 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q55)
   let q57 := RankCircuits.Cash.Proof.node q52 q53
   have q58 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q52 q53) (@RankCircuits.Cash.Proof.aj ℝ q7 q56 q57)
   let q59 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q42
   let q60 := RankCircuits.Cash.Proof.node q56 q57
   have q61 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q58 (@RankCircuits.Cash.Proof.aj ℝ q7 q59 q60)
   have q62 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q48 q51 q61
   have q64 := fun (q6 : q8 = q4) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q62 q6
   have q66 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q67 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q30 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q68 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q69 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q67 q68 q41
   have q70 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q69 q39 q41
   have q71 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q66 q70 q41
   have q72 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q48 q71) q51 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q53 _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q53 _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q53) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q74 := fun (q65 : q8 = -q4) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q72 q65
   have q75 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q7 q4)
   have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q30) rfl
   have q78 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q24 q29) q11 q77
   have q79 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q7 q3 2) q78
   have q80 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q79 q44) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q54)
   have q82 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl
   have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q30) rfl
   have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q49) (@Eq.refl Bool true)
   let q85 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q30
   have q86 := @RankCircuits.Cash.Proof.aj ℝ q7 q85 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q49)
   have q87 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q83 q84 q86
   have q89 := @RankCircuits.Cash.Rules.min_rule ℝ q7 q18 (Nat.cast q17)
   have q90 := Eq.trans (@RankCircuits.Cash.Rules.castNatSub ℝ q7 n 1) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
   have q91 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q92 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q19) q91
   let q93 : ℝ := Nat.cast n - Nat.cast 1
   let q94 := RankCircuits.Cash.Proof.pre (max q93 0) 1 RankCircuits.Cash.Proof.eps
   let q95 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q94
   let q96 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q21
   have q97 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q90 q92 (@RankCircuits.Cash.Proof.aj ℝ q7 q95 q96)
   have q98 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q97 (And.left (And.right q89))
   have q99 := @RankCircuits.Cash.Proof.preL ℝ _ q25 RankCircuits.Cash.Proof.eps q94 q94 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q94)
   have q100 := @RankCircuits.Cash.Proof.preL ℝ _ w q26 q94 (RankCircuits.Cash.Proof.pre q25 1 q94) 1 q99
   have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q100 (@Eq.refl Bool true)
   have q102 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q94)
   have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q102 rfl
   let q104 := RankCircuits.Cash.Proof.pre w 1 (RankCircuits.Cash.Proof.pre q25 1 q94)
   let q105 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q104
   let q106 := RankCircuits.Cash.Proof.pre q5 1 q94
   have q107 := @RankCircuits.Cash.Proof.aj ℝ q7 q105 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q106)
   have q108 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q101 q103 q107
   have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ w q26 q21 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q25 _ q21 q21 1 (@RankCircuits.Cash.Proof.epsL ℝ _ q21))) rfl
   have q110 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q21)
   have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q110 rfl
   let q112 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q42
   let q113 := RankCircuits.Cash.Proof.pre q5 1 q21
   have q114 := @RankCircuits.Cash.Proof.aj ℝ q7 q112 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q113)
   have q115 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q109 q111 q114
   have q116 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q108 q115 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q42) rfl
   have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q30) rfl
   have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q55) rfl
   have q121 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q119 q120 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q35) rfl
   have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q49) rfl
   let q124 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q35
   let q125 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q49
   have q126 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q122 q123 (@RankCircuits.Cash.Proof.aj ℝ q7 q124 q125)
   let q127 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q30
   let q128 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q55
   let q129 := RankCircuits.Cash.Proof.node q127 q128
   have q130 := @RankCircuits.Cash.Proof.aj ℝ q7 q129 (RankCircuits.Cash.Proof.node q124 q125)
   have q131 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q121 q126 q130
   have q132 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q118 q131 (@RankCircuits.Cash.Proof.aj ℝ _ q112 _)
   have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ w _ q94 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q25 q21 q94 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q19 _ q94 q94 1
     (@RankCircuits.Cash.Proof.epsL ℝ q7 q94)))) rfl
   have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ w _ q21 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q25 q21 q21 _ 1
     (@RankCircuits.Cash.Proof.preB ℝ _ q19 _ _ _ 1 1 q9))) rfl
   have q135 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q133 q134 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q100 rfl
   have q137 := RankCircuits.Cash.Proof.preL x _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q94)
   have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q137 rfl
   let q139 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q104
   let q140 := RankCircuits.Cash.Proof.pre x 1 q94
   let q141 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q140
   have q142 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q136 q138 (@RankCircuits.Cash.Proof.aj ℝ q7 q139 q141)
   have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q102 rfl
   have q144 := RankCircuits.Cash.Proof.preL w _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q94)
   have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q144 rfl
   let q146 := RankCircuits.Cash.Proof.pre w 1 q94
   let q147 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q146
   let q148 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q106
   have q149 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q145 q143 (@RankCircuits.Cash.Proof.aj ℝ q7 q147 q148)
   let q150 := RankCircuits.Cash.Proof.node q139 q141
   have q151 := @RankCircuits.Cash.Proof.aj ℝ q7 q150 (RankCircuits.Cash.Proof.node q147 q148)
   have q152 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q142 q149 q151
   have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.preL ℝ _ w q26 q21 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q25 _ q21 q21 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q21))) rfl
   have q154 := RankCircuits.Cash.Proof.preR q19 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q7 q55)
   have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q154 rfl
   let q156 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q42
   let q157 := RankCircuits.Cash.Proof.pre q19 1 q55
   let q158 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q157
   have q159 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q153 q155 (@RankCircuits.Cash.Proof.aj ℝ q7 q156 q158)
   have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q110 rfl
   have q161 := RankCircuits.Cash.Proof.preL w _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q21)
   have q162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q161 rfl
   let q163 := RankCircuits.Cash.Proof.pre w 1 q21
   let q164 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q163
   let q165 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q113
   have q166 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q162 q160 (@RankCircuits.Cash.Proof.ajs ℝ q7 q164 q165)
   let q167 := RankCircuits.Cash.Proof.node q156 q158
   have q168 := @RankCircuits.Cash.Proof.aj ℝ q7 q167 (RankCircuits.Cash.Proof.node q165 q164)
   have q169 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q159 q166 q168
   have q170 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q152 q169 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q171 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q135 q170 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q173 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q104) (@Eq.refl Bool true)
   have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q140) (@Eq.refl Bool true)
   let q175 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q140
   have q176 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q173 q174 (@RankCircuits.Cash.Proof.aj ℝ q7 q105 q175)
   have q177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q146) (@Eq.refl Bool true)
   have q178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q106) (@Eq.refl Bool true)
   let q179 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q146
   let q180 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q106
   have q181 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q177 q178 (@RankCircuits.Cash.Proof.aj ℝ q7 q179 q180)
   let q182 := RankCircuits.Cash.Proof.node q105 q175
   let q183 := RankCircuits.Cash.Proof.node q179 q180
   have q184 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q176 q181 (@RankCircuits.Cash.Proof.aj ℝ q7 q182 q183)
   have q185 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q42) rfl
   have q186 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q157) (@Eq.refl Bool true)
   let q187 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q157
   have q188 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q185 q186 (@RankCircuits.Cash.Proof.aj ℝ q7 q112 q187)
   have q189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q113) (@Eq.refl Bool true)
   have q190 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q163) (@Eq.refl Bool true)
   let q191 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q113
   let q192 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q163
   have q193 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q189 q190 (@RankCircuits.Cash.Proof.aj ℝ q7 q191 q192)
   let q194 := RankCircuits.Cash.Proof.node q112 q187
   let q195 := RankCircuits.Cash.Proof.node q191 q192
   have q196 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q188 q193 (@RankCircuits.Cash.Proof.aj ℝ q7 q194 q195)
   have q197 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q184 q196 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q198 := RankCircuits.Cash.Proof.pre w 1 (RankCircuits.Cash.Proof.pre q25 1 (RankCircuits.Cash.Proof.pre q19 2 RankCircuits.Cash.Proof.eps))
   have q199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q198) (@Eq.refl Bool true)
   let q200 := RankCircuits.Cash.Proof.pre w 1 (RankCircuits.Cash.Proof.pre q25 1 (RankCircuits.Cash.Proof.pre q19 1 q94))
   have q201 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q200) (@Eq.refl Bool true)
   let q202 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q198
   let q203 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q200
   have q204 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q199 q201 (@RankCircuits.Cash.Proof.aj ℝ q7 q202 q203)
   let q205 := RankCircuits.Cash.Proof.node q182 q183
   have q206 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q205 (RankCircuits.Cash.Proof.node q194 q195)) (RankCircuits.Cash.Proof.node q202 q203)
   have q207 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q197 q204 q206
   have q208 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q7 x)
   have q209 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ x _ q128 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ x _ q128
     (@RankCircuits.Cash.Proof.normAtom ℝ q7 x) q68) (@RankCircuits.Cash.Proof.aj ℝ _ _ q128)) (And.left q208)
   let q210 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre |x| 1 RankCircuits.Cash.Proof.eps)
   let q211 := RankCircuits.Cash.Proof.node q210 q194
   have q212 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q194 q210) (@RankCircuits.Cash.Proof.aj ℝ q7 q211 q195)
   let q213 := RankCircuits.Cash.Proof.node q211 q195
   have q214 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q212 (@RankCircuits.Cash.Proof.aj ℝ q7 q205 q213)
   let q215 := RankCircuits.Cash.Proof.node q128 q203
   have q216 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q203 q128) (@RankCircuits.Cash.Proof.aj ℝ q7 q202 q215)
   have q217 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q205 q213) (RankCircuits.Cash.Proof.node q202 q215)
   have q218 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q214 q216 q217
   have q220 := @RankCircuits.Cash.Proof.right0 ℝ _ q112 q187 q59 RankCircuits.Cash.Proof.z q187 q66 (@RankCircuits.Cash.Proof.azl ℝ q7 q187)
   let q221 := RankCircuits.Cash.Proof.node q210 q187
   have q222 := @RankCircuits.Cash.Proof.right1 ℝ _ q210 q194 q59 q187 q221 q220 (@RankCircuits.Cash.Proof.aj ℝ q7 q210 q187)
   have q223 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q222 (@RankCircuits.Cash.Proof.aj ℝ q7 q221 q195)
   have q224 := @RankCircuits.Cash.Proof.aj ℝ q7 q205 (RankCircuits.Cash.Proof.node q221 q195)
   have q225 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q223 q224
   have q226 := @RankCircuits.Cash.Proof.left1 ℝ _ q54 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q55) q128 RankCircuits.Cash.Proof.z q54 q68 (@RankCircuits.Cash.Proof.azr ℝ q7 q54)
   let q227 := RankCircuits.Cash.Proof.node q52 q203
   have q228 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q52 q203) (@RankCircuits.Cash.Proof.aj ℝ q7 q227 q53)
   let q229 := RankCircuits.Cash.Proof.node q227 q53
   have q230 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q226 q228 (@RankCircuits.Cash.Proof.aj ℝ q7 q54 q229)
   have q231 := @RankCircuits.Cash.Proof.aj ℝ q7 q202 (RankCircuits.Cash.Proof.node q54 q229)
   have q232 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q230 q231
   have q233 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q225 q232 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q235 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) q41
   have q236 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q35)
   have q237 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 w) q235 q236
   have q238 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q237 hw
   have q241 := fun (q239 : 0 < q25) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q25 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q25)
     (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) q41) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q239
   have q243 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Nat.cast n)
   let q244 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps
   have q245 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q244 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q246 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q244
   have q247 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) (RankCircuits.Cash.Proof.normNeg _ _ _ q243 q245) (@RankCircuits.Cash.Proof.azl ℝ q7 q246)
   have q249 := fun (q242 : @LE.le ℝ _ (Nat.cast n) 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q247 q242
   have q250 := @RankCircuits.Cash.Rules.inv_rule ℝ q7 (Nat.cast n)
   have q251 := Or.imp q241 q249 (And.left (And.right (And.right q250)))
   have q253 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl
   have q254 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q255 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ q7) (@RankCircuits.Cash.Proof.normOne ℝ q7) q254
   have q256 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q257 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast 0) RankCircuits.Cash.Proof.eps) _ _ q255 q256
   let q258 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q244
   have q259 := @RankCircuits.Cash.Proof.ajs ℝ q7 q258 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q260 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q243 q257 q259
   have q261 := @RankCircuits.Cash.Proof.sendGap ℝ q7 ℕ (RankCircuits.Cash.embeddingNat ℝ) 0 n rfl hn
   have q262 := RankCircuits.Cash.Proof.certify _ _ _ _ q260 q261
   have q263 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q256 (@RankCircuits.Cash.Proof.azl ℝ q7 q258)
   have q264 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q253 q262 q263
   have q265 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q244 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q267 := fun (q252 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q246) => have q266 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q252 q264 q265 :); (RankCircuits.Cash.Proof.hfalse q266 :)
   have q268 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q238 (Or.resolve_right q251 q267) q28
   have q269 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q270 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q269 q245 q41
   have q271 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q258 _ _ q243 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ _ 1) q256) q259) q270
   have q272 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (max q93 0)
   have q273 := @RankCircuits.Cash.Proof.ajs ℝ q7 q95 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q246)
   have q274 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q272 q271 q273
   have q275 := And.left (@RankCircuits.Cash.Rules.max_rule ℝ q7 q93 0)
   have q276 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q274 q275
   have q277 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q30) rfl
   have q278 := RankCircuits.Cash.Proof.preR (Nat.cast n) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q7 q26)
   have q279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL w _ _ _ 1 q278) (@Eq.refl Bool true)
   have q280 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q277 q279 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q281 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 rfl
   let q282 := RankCircuits.Cash.Proof.pre (Nat.cast n) 1 q26
   let q283 := RankCircuits.Cash.Proof.pre w 1 q282
   let q284 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q283
   let q285 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q104
   have q286 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.node q284 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q30)) q285
   have q287 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q280 q281 q286
   have q288 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q268 q276 q287
   have q291 := fun (q289 : @Eq ℝ (Nat.cast n) 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q247 q289
   have q293 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q282 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q294 := RankCircuits.Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q26)
   have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q294 rfl
   have q296 := @RankCircuits.Cash.Proof.normMul ℝ _ (Nat.cast n) q25 q258 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q282) q243 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q25) q295
   have q297 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q7) (RankCircuits.Cash.Proof.normNeg _ _ _ q296 q293) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q299 := fun (q292 : Nat.cast n * q25 = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q297 q292
   have q300 := And.right (And.right (And.right (And.right q250)))
   have q303 := fun (q301 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q246) => have q302 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q301 q264 q265 :); (RankCircuits.Cash.Proof.hfalse q302 :)
   have q304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q7 q35) rfl
   have q305 := @RankCircuits.Cash.Proof.preR ℝ _ w q282 RankCircuits.Cash.Proof.eps q282 1 (@RankCircuits.Cash.Proof.epsR ℝ q7 q282)
   have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q305 (@Eq.refl Bool true)
   have q307 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q35) q284
   have q308 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q282) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q35) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ q35) q284 (RankCircuits.Cash.Proof.node q284 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q35)) q304 q306 q307
   have q309 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left (Or.imp q291 q299 q300) q303) q308
   have q310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q283) (@Eq.refl Bool true)
   have q311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q35) rfl
   have q312 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q283) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q35)
   have q313 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q310 q311 q312
   have q314 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q288 (RankCircuits.Cash.Proof.heqMul _ _ _ q309 q313) (@RankCircuits.Cash.Proof.left1 ℝ _ q285 _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q284 _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q283 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q285 _))
   have q315 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre |x| 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q316 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (|x|)) q315
   let q317 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre |x| 1 RankCircuits.Cash.Proof.eps)
   have q318 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q38 q316 (@RankCircuits.Cash.Proof.ajs ℝ q7 q52 q317)
   have q319 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q318 hx
   have q321 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ q18 _ _ (@RankCircuits.Cash.Rules.realNFloor q15) (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castIntToNat ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _))) q92
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q96)
   have q323 := fun (q320 : q19 = q18) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q321 q320
   have q326 := fun (q324 : q19 = Nat.cast q17) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q97 q324
   let q328 : ℝ := Int.cast ⌊q15⌋
   let q329 := max q328 0
   let q330 := RankCircuits.Cash.Proof.pre q329 1 RankCircuits.Cash.Proof.eps
   let q331 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q330
   let q332 := RankCircuits.Cash.Proof.node q331 q96
   have q333 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q330) rfl
   have q334 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q21) rfl
   have q335 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q333 q334 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q336 := @RankCircuits.Cash.Rules.div_rule ℝ q7 (x + w / 2) q3
   let q337 := q3⁻¹
   let q338 := RankCircuits.Cash.Proof.pre q337 1 RankCircuits.Cash.Proof.eps
   have q339 := RankCircuits.Cash.Proof.preL x _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q338)
   have q340 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q339 rfl
   have q341 := RankCircuits.Cash.Proof.preL w _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q338)
   have q342 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q341 rfl
   let q343 := RankCircuits.Cash.Proof.pre x 1 q338
   let q344 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q343
   let q345 := RankCircuits.Cash.Proof.pre w 1 q338
   let q346 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q345
   have q347 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q340 q342 (@RankCircuits.Cash.Proof.ajs ℝ q7 q344 q346)
   have q348 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ x _ _ q52 _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 x) q38 (@RankCircuits.Cash.Proof.aj ℝ _ _ q52))
     (@RankCircuits.Cash.Proof.normAtom ℝ q7 q337) q347
   have q349 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q345 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q350 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q343 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q351 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q345
   let q352 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q343
   have q353 := @RankCircuits.Cash.Proof.both ℝ _ q346 q344 q351 q352 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q349 q350 q41
   have q354 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q336 q348) q353
   have q355 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ q328 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q328) (@RankCircuits.Cash.Proof.normOne ℝ q7) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) q354
     (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q351 q352 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q351) (@RankCircuits.Cash.Proof.aj ℝ _ _ q352)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q356 := And.right (RankCircuits.Cash.Rules.realFloor q15)
   have q357 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q355 q356
   have q360 := fun (q358 : 0 < q337) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q337 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q337)
     (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) q41) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q358
   have q362 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) (@RankCircuits.Cash.Proof.normNeg ℝ _ q3 _ q85 (Eq.trans q24 q29) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q30 _ _ (@Eq.refl Bool true)))
     (@RankCircuits.Cash.Proof.azl ℝ q7 q85)
   have q364 := fun (q361 : q3 ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q362 q361
   have q365 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q7 q3)
   have q368 := fun (q366 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q85) => RankCircuits.Cash.Proof.hfalse (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ q85 _ _ q366 q268 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q30 _ _
     (@Eq.refl Bool true)))
   have q369 := Or.resolve_right (Or.imp q360 q364 (And.left (And.right q365))) q368
   have q370 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ w q26 q338 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q25 _ q338 q338 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q338))) rfl
   have q371 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q338)
   have q372 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q371 rfl
   let q373 := RankCircuits.Cash.Proof.pre q25 1 q338
   let q374 := RankCircuits.Cash.Proof.pre w 1 q373
   let q375 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q374
   let q376 := RankCircuits.Cash.Proof.pre q5 1 q338
   have q377 := @RankCircuits.Cash.Proof.ajs ℝ q7 q375 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q376)
   have q378 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q370 q372 q377
   have q380 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl
   have q381 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q376) (@Eq.refl Bool true)
   have q382 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q374) (@Eq.refl Bool true)
   let q383 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q376
   let q384 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q374
   have q385 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q381 q382 (@RankCircuits.Cash.Proof.aj ℝ q7 q383 q384)
   let q387 := RankCircuits.Cash.Proof.node q351 q383
   have q388 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q387
   have q389 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q351 q383) q388
   let q390 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q387
   let q391 := RankCircuits.Cash.Proof.node q384 q352
   have q392 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q389 (@RankCircuits.Cash.Proof.ajs ℝ q7 q352 q384) (@RankCircuits.Cash.Proof.aj ℝ q7 q390 q391)
   let q393 := RankCircuits.Cash.Proof.pre q328 1 RankCircuits.Cash.Proof.eps
   let q394 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q393
   have q395 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q390 q391) q394
   have q396 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q392 q395
   have q400 := fun (q398 : q3 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q362 q398
   have q402 := RankCircuits.Cash.Proof.preL q25 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q338)
   have q403 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL w _ _ _ 1 q402) rfl
   let q404 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q374
   have q405 := @RankCircuits.Cash.Proof.normMul ℝ _ q3 q337 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q30) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q338) q404 (Eq.trans q24 q29) (@RankCircuits.Cash.Proof.normAtom ℝ q7 q337) q403
   have q406 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q374 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q407 := @RankCircuits.Cash.Proof.normNeg ℝ _ (q3 * q337) q404 q375 q405 q406
   have q408 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q375
   have q409 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q7) q407 q408
   have q411 := fun (q401 : q3 * q337 = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q409 q401
   have q412 := Or.imp q400 q411 (And.right (And.right (And.right q365)))
   have q415 := fun (q413 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q85) => RankCircuits.Cash.Proof.hfalse (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ q85 _ _ q413 q268 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q30 _ _
     (@Eq.refl Bool true)))
   have q416 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q9 rfl
   have q417 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q374) rfl
   have q418 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q404
   let q419 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q404
   have q420 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q375 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q404 q419 q416 q417 q418
   have q421 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q412 q415) q420
   have q422 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q387 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q387 q256
     (@RankCircuits.Cash.Proof.azl ℝ q7 q387)
   have q423 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q374 (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) rfl
   let q424 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q374
   have q425 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q423 (@RankCircuits.Cash.Proof.aj ℝ q7 q424 q352)
   let q426 := RankCircuits.Cash.Proof.node q424 q352
   have q427 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q422 q425 (@RankCircuits.Cash.Proof.aj ℝ q7 q387 q426)
   have q428 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q387 q426) q394
   have q429 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q427 q428
   have q431 := And.left (@RankCircuits.Cash.Rules.max_rule ℝ q7 q328 0)
   have q432 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q393 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q433 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q393
   have q434 := @RankCircuits.Cash.Proof.normNeg ℝ _ q328 q394 q433 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q328) q432
   have q435 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q329) q434 (@RankCircuits.Cash.Proof.ajs ℝ q7 q331 q433)
   have q436 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q435 q431
   have q437 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q7 q244) rfl
   have q438 := @RankCircuits.Cash.Proof.preR ℝ _ (Nat.cast n) q373 RankCircuits.Cash.Proof.eps q373 1 (@RankCircuits.Cash.Proof.epsR ℝ q7 q373)
   have q439 := @RankCircuits.Cash.Proof.preL ℝ _ w q373 q244 (RankCircuits.Cash.Proof.pre (Nat.cast n) 1 q373) 1 q438
   have q440 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q439 (@Eq.refl Bool true)
   have q441 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q437 q440 (@RankCircuits.Cash.Proof.ajs ℝ _ q246 _)
   have q442 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
   have q443 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q374) rfl
   let q444 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q375
   have q445 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q375 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q375 q444 q442 q443 q408
   let q446 := RankCircuits.Cash.Proof.pre w 1 (RankCircuits.Cash.Proof.pre (Nat.cast n) 1 q373)
   let q447 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q446) q246
   have q448 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q445 q441 (@RankCircuits.Cash.Proof.aj ℝ q7 q444 q447)
   have q449 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q7 q21) rfl
   have q450 := RankCircuits.Cash.Proof.preR q19 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q7 q338)
   have q451 := RankCircuits.Cash.Proof.preL w _ _ _ 1 (RankCircuits.Cash.Proof.preL q25 _ _ _ 1 q450)
   have q452 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q451 rfl
   have q453 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q449 q452 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q454 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q448 q453 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q455 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q412 q415) q454
   have q456 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q446) (@Eq.refl Bool true)
   have q457 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q244) rfl
   let q458 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q446
   have q459 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q456 q457 (@RankCircuits.Cash.Proof.aj ℝ q7 q458 q258)
   let q460 := RankCircuits.Cash.Proof.node q458 q258
   have q461 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q420 q459 (@RankCircuits.Cash.Proof.aj ℝ q7 q419 q460)
   have q462 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q21) rfl
   let q463 := RankCircuits.Cash.Proof.pre w 1 (RankCircuits.Cash.Proof.pre q25 1 (RankCircuits.Cash.Proof.pre q19 1 q338))
   have q464 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q463) (@Eq.refl Bool true)
   let q465 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q463
   have q466 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q464 q462 (@RankCircuits.Cash.Proof.aj ℝ q7 q465 q96)
   let q467 := RankCircuits.Cash.Proof.node q465 q96
   have q468 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q419 q460) q467
   have q469 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q461 q466 q468
   let q470 := RankCircuits.Cash.Proof.node q433 q458
   have q471 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q433 q458) (@RankCircuits.Cash.Proof.aj ℝ q7 q470 q258)
   let q472 := RankCircuits.Cash.Proof.node q470 q258
   have q473 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q471 (@RankCircuits.Cash.Proof.aj ℝ q7 q419 q472)
   let q474 := RankCircuits.Cash.Proof.node q331 q467
   have q475 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q419 q472) q474
   have q476 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q473 (@RankCircuits.Cash.Proof.aj ℝ q7 q331 q467) q475
   have q477 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q436 (RankCircuits.Cash.Proof.heqMul _ _ _ q455 q469) q476
   have q478 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q269 q406 q41
   have q479 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q446 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q480 := @RankCircuits.Cash.Proof.left1 ℝ _ q433 q458 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q446) RankCircuits.Cash.Proof.z q433 q479 (@RankCircuits.Cash.Proof.azr ℝ q7 q433)
   have q481 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q480 q245 (@RankCircuits.Cash.Proof.azr ℝ q7 q433)
   have q482 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q478 q481 (@RankCircuits.Cash.Proof.azl ℝ q7 q433)
   have q483 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.node q419 q472) q474 (RankCircuits.Cash.Proof.node q444 q447) q433 (RankCircuits.Cash.Proof.node q433 q474) q482 (@RankCircuits.Cash.Proof.aj ℝ q7 q433 q474)
   have q484 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q477 (@RankCircuits.Cash.Proof.heqMul ℝ _ q444 _ _ (Or.resolve_left q412 q415) q448) q483
   have q486 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ w _ q338 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q25 q21 q338 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q19 _ q338 q338 1
     (@RankCircuits.Cash.Proof.epsL ℝ q7 q338)))) rfl
   have q487 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q486 (@RankCircuits.Cash.Proof.mulL ℝ _ q129 _ _ q426 q387 _ (@RankCircuits.Cash.Proof.mulL ℝ _ q127 q128 _ q424 q352 q426 (@RankCircuits.Cash.Proof.mLeaf ℝ _ q30 q338 q374 _ _ _
     (RankCircuits.Cash.Proof.preL w _ _ _ 1 q402) (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.mLeaf ℝ _ q55 q338 q343 _ _ _ q339 (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.aj ℝ q7 q424 q352))
     (@RankCircuits.Cash.Proof.mulL ℝ _ q124 q125 _ q351 q383 q387 (@RankCircuits.Cash.Proof.mLeaf ℝ _ q35 q338 q345 _ _ _ q341 (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.mLeaf ℝ _ q49 q338 q376 _ _ _ q371 (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.aj ℝ q7 q351 q383)) (@RankCircuits.Cash.Proof.ajs ℝ _ q426 q387)) (@RankCircuits.Cash.Proof.ajs ℝ _ q465 _)
   have q489 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q345) (@Eq.refl Bool true)
   have q490 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q376) rfl
   let q491 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q376
   have q492 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q489 q490 (@RankCircuits.Cash.Proof.aj ℝ q7 q346 q491)
   have q493 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q374) rfl
   have q494 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q343) (@Eq.refl Bool true)
   let q495 := RankCircuits.Cash.Proof.node q384 q344
   have q496 := @RankCircuits.Cash.Proof.mulL ℝ _ q424 q352 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q384 q344 q495 q493 q494 (@RankCircuits.Cash.Proof.aj ℝ q7 q384 q344)
   let q497 := RankCircuits.Cash.Proof.node q346 q491
   have q498 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q492 q496 (@RankCircuits.Cash.Proof.aj ℝ q7 q497 q495)
   have q499 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q463) rfl
   let q500 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q463
   have q501 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q497 q495) q500
   have q502 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q498 q499 q501
   have q503 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q345 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q504 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q376 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q505 := @RankCircuits.Cash.Proof.both ℝ _ q351 q383 q346 q491 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q503 q504 q41
   have q506 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q374 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q507 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q343 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q508 := @RankCircuits.Cash.Proof.both ℝ _ q424 q352 q384 q344 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q506 q507 q41
   have q509 := @RankCircuits.Cash.Proof.both ℝ _ q387 q426 q497 q495 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q505 q508 q41
   have q510 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q463 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q511 := @RankCircuits.Cash.Proof.left0 ℝ _ q465 q96 q500 RankCircuits.Cash.Proof.z q96 q510 (@RankCircuits.Cash.Proof.azl ℝ q7 q96)
   have q512 := @RankCircuits.Cash.Proof.left1 ℝ _ q331 q467 q500 q96 q332 q511 (@RankCircuits.Cash.Proof.aj ℝ q7 q331 q96)
   have q513 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q387 q426) q474 (RankCircuits.Cash.Proof.node q497 q495) q500 RankCircuits.Cash.Proof.z q332 q332 q509 q512 (@RankCircuits.Cash.Proof.azl ℝ q7 q332)
   have q518 := @RankCircuits.Cash.Proof.preR ℝ _ q19 q94 RankCircuits.Cash.Proof.eps q94 1 (@RankCircuits.Cash.Proof.epsR ℝ q7 q94)
   have q519 := @RankCircuits.Cash.Proof.preR ℝ _ q25 q94 q21 (RankCircuits.Cash.Proof.pre q19 1 q94) 1 q518
   have q520 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR w _ _ _ 1 q519) rfl
   have q521 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ w q21 _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q25 q21 q21 _ 1
     (@RankCircuits.Cash.Proof.preB ℝ _ q19 _ _ _ 1 1 q9))) rfl
   have q522 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q520 q521 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q523 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.preR ℝ _ w q94 q26 _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q25 q94 _ q94 1 (@RankCircuits.Cash.Proof.epsR ℝ q7 q94))) rfl
   have q524 := RankCircuits.Cash.Proof.preR x _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q7 q94)
   have q525 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q524 rfl
   have q526 := @RankCircuits.Cash.Proof.mulR ℝ _ q127 q128 q95 q139 q141 q150 q523 q525 (@RankCircuits.Cash.Proof.aj ℝ q7 q139 q141)
   have q527 := RankCircuits.Cash.Proof.preR w _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q7 q94)
   have q528 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q527 rfl
   have q529 := @RankCircuits.Cash.Proof.mulR ℝ _ q129 q124 q95 q150 q147 (RankCircuits.Cash.Proof.node q150 q147) q526 q528 (@RankCircuits.Cash.Proof.aj ℝ q7 q150 q147)
   have q530 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.preR ℝ _ w q21 q26 _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q25 q21 _ q21 1 (@RankCircuits.Cash.Proof.epsR ℝ q7 q21))) rfl
   have q531 := RankCircuits.Cash.Proof.preL q19 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q55)
   have q532 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q531 rfl
   have q533 := @RankCircuits.Cash.Proof.mulR ℝ _ q127 q128 q96 q156 q158 q167 q530 q532 (@RankCircuits.Cash.Proof.aj ℝ q7 q156 q158)
   have q534 := RankCircuits.Cash.Proof.preR w _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q7 q21)
   have q535 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) q534 rfl
   have q536 := @RankCircuits.Cash.Proof.mulR ℝ _ q129 q124 q96 q167 q164 (RankCircuits.Cash.Proof.node q167 q164) q533 q535 (@RankCircuits.Cash.Proof.aj ℝ q7 q167 q164)
   have q537 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q529 q536 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q538 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q522 q537 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q539 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q146) rfl
   have q540 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q104) rfl
   have q541 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q140) rfl
   let q542 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q140
   have q543 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q540 q541 (@RankCircuits.Cash.Proof.aj ℝ q7 q285 q542)
   let q544 := RankCircuits.Cash.Proof.node q285 q542
   let q545 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q146
   have q546 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q543 q539 (@RankCircuits.Cash.Proof.aj ℝ q7 q544 q545)
   have q547 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q163) rfl
   have q548 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q42) rfl
   have q549 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q157) rfl
   let q550 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q157
   have q551 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q548 q549 (@RankCircuits.Cash.Proof.aj ℝ q7 q59 q550)
   let q552 := RankCircuits.Cash.Proof.node q59 q550
   let q553 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q163
   have q554 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q551 q547 (@RankCircuits.Cash.Proof.aj ℝ q7 q552 q553)
   let q555 := RankCircuits.Cash.Proof.node q544 q545
   let q556 := RankCircuits.Cash.Proof.node q552 q553
   have q557 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q546 q554 (@RankCircuits.Cash.Proof.aj ℝ q7 q555 q556)
   have q558 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q198) rfl
   have q559 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q200) rfl
   let q560 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q198
   let q561 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q200
   have q562 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q558 q559 (@RankCircuits.Cash.Proof.aj ℝ q7 q560 q561)
   have q563 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q555 q556) (RankCircuits.Cash.Proof.node q560 q561)
   have q564 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q557 q562 q563
   let q566 := RankCircuits.Cash.Proof.node q317 q552
   have q567 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q317 q552) (@RankCircuits.Cash.Proof.aj ℝ q7 q566 q553)
   let q568 := RankCircuits.Cash.Proof.node q566 q553
   have q569 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q567 (@RankCircuits.Cash.Proof.aj ℝ q7 q555 q568)
   let q570 := RankCircuits.Cash.Proof.node q52 q561
   have q571 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q52 q561) (@RankCircuits.Cash.Proof.aj ℝ q7 q560 q570)
   let q572 := RankCircuits.Cash.Proof.node q555 q568
   have q573 := @RankCircuits.Cash.Proof.aj ℝ q7 q572 (RankCircuits.Cash.Proof.node q560 q570)
   have q574 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q569 q571 q573
   let q576 := RankCircuits.Cash.Proof.node q570 q125
   have q577 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q125 q570) (@RankCircuits.Cash.Proof.aj ℝ q7 q54 q576)
   let q578 := RankCircuits.Cash.Proof.node q54 q576
   have q579 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q577 (@RankCircuits.Cash.Proof.aj ℝ q7 q560 q578)
   have q580 := @RankCircuits.Cash.Proof.aj ℝ q7 q572 (RankCircuits.Cash.Proof.node q560 q578)
   have q581 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q579 q580
   have q583 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q104 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q584 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q104
   have q585 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q583 (@RankCircuits.Cash.Proof.aj ℝ q7 q584 q542)
   let q586 := RankCircuits.Cash.Proof.node q584 q542
   have q587 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q585 (@RankCircuits.Cash.Proof.aj ℝ q7 q586 q545)
   have q588 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q586 q545) q568
   have q589 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q587 q588
   have q590 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q30 (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q591 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q35 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   let q592 := RankCircuits.Cash.Proof.node q124 q561
   have q593 := @RankCircuits.Cash.Proof.right0 ℝ _ q52 q561 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q35) q124 q592 q591 (@RankCircuits.Cash.Proof.aj ℝ q7 q124 q561)
   have q594 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q593 (@RankCircuits.Cash.Proof.aj ℝ q7 q592 q125)
   let q595 := RankCircuits.Cash.Proof.node q592 q125
   have q596 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q590 q594 (@RankCircuits.Cash.Proof.aj ℝ q7 q127 q595)
   have q597 := @RankCircuits.Cash.Proof.aj ℝ q7 q560 (RankCircuits.Cash.Proof.node q127 q595)
   have q598 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q596 q597
   have q599 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q589 q598 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q601 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q157 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q602 := @RankCircuits.Cash.Proof.right1 ℝ _ q59 q550 q187 RankCircuits.Cash.Proof.z q59 q601 (@RankCircuits.Cash.Proof.azr ℝ q7 q59)
   have q603 := @RankCircuits.Cash.Proof.both ℝ _ q210 q187 q317 q552 RankCircuits.Cash.Proof.z q59 q59 q315 q602 (@RankCircuits.Cash.Proof.azl ℝ q7 q59)
   have q604 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q163 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q605 := @RankCircuits.Cash.Proof.left1 ℝ _ q191 q192 q553 RankCircuits.Cash.Proof.z q191 q604 (@RankCircuits.Cash.Proof.azr ℝ q7 q191)
   have q606 := @RankCircuits.Cash.Proof.both ℝ _ q221 q195 q566 q553 q59 q191 (RankCircuits.Cash.Proof.node q59 q191) q603 q605 (@RankCircuits.Cash.Proof.aj ℝ q7 q59 q191)
   have q607 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q104 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   have q608 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q140 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q609 := @RankCircuits.Cash.Proof.both ℝ _ q105 q175 q584 q542 q285 RankCircuits.Cash.Proof.z q285 q607 q608 (@RankCircuits.Cash.Proof.azr ℝ q7 q285)
   have q610 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q146 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q611 := @RankCircuits.Cash.Proof.left0 ℝ _ q179 q180 q545 RankCircuits.Cash.Proof.z q180 q610 (@RankCircuits.Cash.Proof.azl ℝ q7 q180)
   have q612 := @RankCircuits.Cash.Proof.both ℝ _ q182 q183 q586 q545 q285 q180 (RankCircuits.Cash.Proof.node q285 q180) q609 q611 (@RankCircuits.Cash.Proof.aj ℝ q7 q285 q180)
   have q613 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q285 q180) (RankCircuits.Cash.Proof.node q59 q191)
   have q614 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q612 q606 q613
   have q615 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q198 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q616 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q200 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q617 := @RankCircuits.Cash.Proof.both ℝ _ q52 q203 q124 q561 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q39 q616 q41
   have q618 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q619 := @RankCircuits.Cash.Proof.both ℝ _ q227 q53 q592 q125 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q617 q618 q41
   have q620 := @RankCircuits.Cash.Proof.both ℝ _ q54 q229 q127 q595 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q67 q619 q41
   have q621 := @RankCircuits.Cash.Proof.both ℝ _ q202 (RankCircuits.Cash.Proof.node q54 q229) q560 (RankCircuits.Cash.Proof.node q127 q595) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q615 q620 q41
   have q622 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q614 q621 (@RankCircuits.Cash.Proof.azr ℝ _ _)
   have q628 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q330 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q629 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q329) q628
   let q630 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q330
   have q631 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q328) q629 (@RankCircuits.Cash.Proof.aj ℝ q7 q394 q630)
   have q633 := fun (q627 : q329 = q328) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q631 q627
   have q635 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) q629 (@RankCircuits.Cash.Proof.azl ℝ q7 q630)
   have q637 := fun (q634 : q329 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q635 q634
   have q638 := And.right (@RankCircuits.Cash.Rules.max_rule ℝ q7 q328 0)
   have q640 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q15 q328 _ q433 _ (Eq.trans q336 q348) q434 (@RankCircuits.Cash.Proof.aj ℝ _ _ q433)) (And.left
     (RankCircuits.Cash.Rules.realFloor q15))
   have q642 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q321 (And.left q89)
   have q643 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q644 := @RankCircuits.Cash.Proof.right1 ℝ _ q500 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21) q96 RankCircuits.Cash.Proof.z q500 q643 (@RankCircuits.Cash.Proof.azr ℝ q7 q500)
   have q645 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q644 (@RankCircuits.Cash.Proof.aj ℝ q7 q331 q500)
   let q646 := RankCircuits.Cash.Proof.node q331 q500
   have q647 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q444 q447) q646
   have q648 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q645 q647
   have q649 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q642 q455 q648
   have q650 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q374 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q651 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q375 (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q404 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q256 q650 q41
   have q652 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q446 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q653 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q446) q246 q458 q258 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q652 q265 q41
   have q654 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q651 q653 q41
   have q655 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.node q444 q447) q646 (RankCircuits.Cash.Proof.node q419 q460) RankCircuits.Cash.Proof.z q646 q654 (@RankCircuits.Cash.Proof.azl ℝ q7 q646)
   have q656 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q649 (@RankCircuits.Cash.Proof.heqMul ℝ _ _ _ _ (@RankCircuits.Cash.Proof.heqMul ℝ _ q444 _ _ (Or.resolve_left q412 q415) q448) q461) q655
   have q658 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (RankCircuits.Cash.Proof.preL w _ _ _ 1 q402) rfl
   have q659 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q339 rfl
   have q660 := @RankCircuits.Cash.Proof.mulL ℝ _ q127 q128 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q338) q424 q352 q426 q658 q659 (@RankCircuits.Cash.Proof.aj ℝ q7 q424 q352)
   have q661 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q341 rfl
   have q662 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q371 rfl
   let q663 := RankCircuits.Cash.Proof.node q351 q491
   have q664 := @RankCircuits.Cash.Proof.mulL ℝ _ q124 q53 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q338) q351 q491 q663 q661 q662 (@RankCircuits.Cash.Proof.aj ℝ q7 q351 q491)
   have q665 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q660 q664 (@RankCircuits.Cash.Proof.ajs ℝ q7 q426 q663)
   have q666 := @RankCircuits.Cash.Proof.ajs ℝ q7 q465 (RankCircuits.Cash.Proof.node q663 q426)
   have q667 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q486 q665 q666
   have q668 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q349 q504 q41
   have q669 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q374 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q670 := @RankCircuits.Cash.Proof.both ℝ _ q384 q344 q424 q352 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q669 q350 q41
   have q671 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q346 q383) q495 q663 q426 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q668 q670 q41
   have q672 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q671 (@RankCircuits.Cash.Proof.azl ℝ q7 q433)
   have q673 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q463 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q674 := @RankCircuits.Cash.Proof.left1 ℝ _ q331 q500 q465 RankCircuits.Cash.Proof.z q331 q673 (@RankCircuits.Cash.Proof.azr ℝ q7 q331)
   have q675 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q346 q383) q495) q433) q646 (RankCircuits.Cash.Proof.node q663 q426) q465 q433 q331
     (RankCircuits.Cash.Proof.node q433 q331) q672 q674 (@RankCircuits.Cash.Proof.aj ℝ q7 q433 q331)
   have q677 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q330 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q678 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q432 q677 q41
   have q682 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 x) q68
   have q683 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q684 := @RankCircuits.Cash.Proof.aj ℝ q7 q210 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q55)
   have q685 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (|x|)) (RankCircuits.Cash.Proof.normNeg _ _ _ q682 q683) q684
   have q686 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q685 (And.left (And.right q208))
   have q687 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q686 q319 (@RankCircuits.Cash.Proof.both ℝ _ q210 _ q317 q52 _ _ _ q315 (@RankCircuits.Cash.Proof.aj ℝ _ _ q52) (@RankCircuits.Cash.Proof.azl ℝ _ _))
   have q688 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q687 q369 q347
   have q695 := fun (q1 : ¬q5 ≤ q3 / 2) => have q81 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q80 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
     have q88 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q81 q82 q87 :); have q117 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q88 q98 q116 :);
     have q379 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q88 q369 q378 :); have q386 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q379 q380 q385 :);
     have q397 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q357 q386 q396 :); have q430 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q397 q421 q429 :);
     have q485 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q430 q484 (@RankCircuits.Cash.Proof.right0 ℝ _ q433 q474 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ q394 q433 _ _ q432
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q474)) :); have q625 := (fun (q76 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q59 q60)) =>
     have q172 := (RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q76 q132) q171 :); have q219 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q172 q207) q209 q218 :);
     have q234 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q76 q219 q233 :); have q488 := (RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q76 q132) q487 :);
     have q514 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q485 (RankCircuits.Cash.Proof.heqMul _ _ _ q488 q502) q513 :); have q516 := (fun
     (q327 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q332) => have q515 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q327 q335) q514
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ q331 q96 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q330 _ _ (@Eq.refl Bool true)) q91 q41) :); (RankCircuits.Cash.Proof.hfalse q515 :) :); have q517 := (Or.resolve_left (Or.imp q323 q326
     (And.right (And.right q89))) q516 :); have q565 := (RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q517 q538) q564 :); have q575 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q319 q565 q574 :);
     have q582 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q81 q575 q581 :); have q600 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q314 q582 q599 :);
     have q623 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q234 q600 q622 :);
     have q624 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q117 q623 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q105 _ q285 q180 _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q104 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q106 _ _ (@Eq.refl Bool true)) q41) (@RankCircuits.Cash.Proof.both ℝ _ q112 _ q59 q191 _ _ _ q43
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q113 _ _ (@Eq.refl Bool true)) q41) q41) :); (RankCircuits.Cash.Proof.hfalse q624 :) :); have q641 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q640 q386
     (@RankCircuits.Cash.Proof.left0 ℝ _ _ q433 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q346 q344 q383 q384 _ q495 _ (@RankCircuits.Cash.Proof.aj ℝ _ q346 q383) (@RankCircuits.Cash.Proof.ajs ℝ _ q344 q384)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q495)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q433)) :); have q657 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q641 q656
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q646) :); have q689 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q386 q688 (@RankCircuits.Cash.Proof.both ℝ _ q383 q384 q346 q344 _ q495 _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q383 q346) (@RankCircuits.Cash.Proof.aj ℝ q7 q384 q344) (@RankCircuits.Cash.Proof.aj ℝ _ _ q495)) :);
     have q690 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q689 q656 (@RankCircuits.Cash.Proof.aj ℝ _ _ q646) :); have q693 := (fun
     (q626 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q112 (RankCircuits.Cash.Proof.node q129 (RankCircuits.Cash.Proof.node q124 q53)))) =>
     have q676 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q657 (RankCircuits.Cash.Proof.heqMul _ _ _ q626 q667) q675 :); have q680 := (fun (q639 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq
     (RankCircuits.Cash.Proof.node q394 q630)) => have q679 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q639 q676 q678 :); (RankCircuits.Cash.Proof.hfalse q679 :) :); have q681 := (Or.resolve_left
     (Or.imp q633 q637 (And.right q638)) q680 :); have q691 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q690 (RankCircuits.Cash.Proof.heqMul _ _ _ q626 q667)
     (@RankCircuits.Cash.Proof.both ℝ _ _ q646 _ q465 _ q331 q331 q671 q674 (@RankCircuits.Cash.Proof.azl ℝ _ q331)) :); have q692 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q681 q691 q677 :);
     (RankCircuits.Cash.Proof.hfalse q692 :) :); (Or.elim (Or.imp q64 q74 (And.right (And.right q75))) q625 q693 :)
   exact Classical.byContradiction q695)

/-- Tangent line to square function at `a`, evaluated at `x`. -/
def tangent (a x : ℝ) := 2*a*x - a^2

theorem tangent_lt {x a b : ℝ} (h : 2*|x-a| < |a-b|) :
    tangent b x < tangent a x := by
  have : |x-a| < |x-b| := by (set_option backward.isDefEq.respectTransparency false in
                              let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                              let q4 := a - b
                              have q5 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre b 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q6 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 b) q5
                              let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps)
                              let q8 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre b 1 RankCircuits.Cash.Proof.eps)
                              have q9 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 a) q6 (@RankCircuits.Cash.Proof.aj ℝ q3 q7 q8)
                              have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre |q4| 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q11 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (|q4|)) q10
                              let q12 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre |q4| 1 RankCircuits.Cash.Proof.eps)
                              let q13 := RankCircuits.Cash.Proof.node q12 q7
                              have q14 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q7 q12) (@RankCircuits.Cash.Proof.aj ℝ q3 q13 q8)
                              have q15 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q9 q11 q14
                              have q17 := fun (q2 : |q4| = q4) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q15 q2
                              have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre b 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q21 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                              have q22 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q19 q20 q21
                              let q23 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps)
                              let q24 := RankCircuits.Cash.Proof.node q12 q23
                              let q25 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre b 1 RankCircuits.Cash.Proof.eps)
                              have q26 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q23 q12) (@RankCircuits.Cash.Proof.aj ℝ q3 q24 q25)
                              have q27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q9 q22) q11 q26
                              have q29 := fun (q18 : |q4| = -q4) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q27 q18
                              have q30 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q3 q4)
                              have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q33 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q19 q32 q21
                              have q34 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ x a _ q23 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ x)
                                (@RankCircuits.Cash.Proof.normNeg ℝ _ a q7 q23 (@RankCircuits.Cash.Proof.normAtom ℝ q3 a) q19) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q23)) (@RankCircuits.Cash.Proof.both ℝ _ q23 _ q7 _ _ _ _
                                (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q21)) q33
                              have q35 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (|x - a|)) q34 (@RankCircuits.Cash.Proof.right0 ℝ _ q23 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q23)
                                (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                              have q36 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q3 (x - a))
                              have q37 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q35 (And.left (And.right q36))
                              let q38 := RankCircuits.Cash.Proof.pre |x - a| 1 RankCircuits.Cash.Proof.eps
                              have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q38 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                              have q40 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ _ 2) (@RankCircuits.Cash.Proof.normAtom ℝ q3 (|x - a|))
                                (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.epsL ℝ _ _) rfl)) q39
                              have q41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (|q4|)) q40 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                              have q42 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q41 h
                              let q43 := RankCircuits.Cash.Proof.pre |x - b| 1 RankCircuits.Cash.Proof.eps
                              have q44 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q45 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (|x - b|)) q44
                              let q46 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q38
                              have q47 := @RankCircuits.Cash.Proof.aj ℝ q3 q46 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
                              have q48 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (|x - a|)) q45 q47
                              have q50 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q51 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q50 q20 q21
                              have q52 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ x b _ q8 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ x) q6 (@RankCircuits.Cash.Proof.aj ℝ _ _ q8)) q51
                              let q53 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                              let q54 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps)
                              have q55 := @RankCircuits.Cash.Proof.aj ℝ q3 q53 (RankCircuits.Cash.Proof.node q54 q25)
                              have q56 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (|x - b|)) q52 q55
                              have q57 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q3 (x - b))
                              have q58 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q56 (And.left q57)
                              have q59 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5 (@RankCircuits.Cash.Proof.azr ℝ q3 q54)
                              have q60 := @RankCircuits.Cash.Proof.left1 ℝ _ q53 (RankCircuits.Cash.Proof.node q54 q25) q8 q54 (RankCircuits.Cash.Proof.node q53 q54) q59 (@RankCircuits.Cash.Proof.aj ℝ q3 q53 q54)
                              have q61 := @RankCircuits.Cash.Proof.aj ℝ q3 q13 (RankCircuits.Cash.Proof.node q53 q54)
                              have q64 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q38 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              let q65 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q38
                              have q66 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q64 (@RankCircuits.Cash.Proof.aj ℝ q3 q7 q65)
                              let q67 := RankCircuits.Cash.Proof.node q7 q65
                              have q68 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q10 q66 (@RankCircuits.Cash.Proof.azl ℝ q3 q67)
                              have q69 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q68 (@RankCircuits.Cash.Proof.aj ℝ q3 q67 q54)
                              have q74 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q75 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q74 q50 q21
                              have q76 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ x a _ q23 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ x) (@RankCircuits.Cash.Proof.normNeg ℝ _ a q7 q23
                                (@RankCircuits.Cash.Proof.normAtom ℝ q3 a) q19) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q23)) q75
                              have q77 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q7 q46) q54
                              have q78 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q46 q7) q77
                              have q79 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (|x - a|)) q76 q78
                              have q80 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q79 (And.left q36)
                              have q81 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q53 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (|x - b|))
                                (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ q52 (@RankCircuits.Cash.Proof.both ℝ _ q54 q25 _ q8 _ _ _ q32 q5 q21)) (@RankCircuits.Cash.Proof.aj ℝ _ q53 _)) (And.left (And.right q57))
                              let q82 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps)
                              have q83 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q20 (@RankCircuits.Cash.Proof.azr ℝ q3 q82)
                              have q84 := @RankCircuits.Cash.Proof.left1 ℝ _ q53 (RankCircuits.Cash.Proof.node q82 q8) q25 q82 (RankCircuits.Cash.Proof.node q53 q82) q83 (@RankCircuits.Cash.Proof.aj ℝ q3 q53 q82)
                              have q85 := @RankCircuits.Cash.Proof.aj ℝ q3 q24 (RankCircuits.Cash.Proof.node q53 q82)
                              let q88 := RankCircuits.Cash.Proof.node q23 q65
                              have q89 := @RankCircuits.Cash.Proof.right1 ℝ _ q23 q46 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q38) q65 q88 q64 (@RankCircuits.Cash.Proof.aj ℝ q3 q23 q65)
                              have q90 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q10 q89 (@RankCircuits.Cash.Proof.azl ℝ q3 q88)
                              have q91 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q90 (@RankCircuits.Cash.Proof.aj ℝ q3 q88 q82)
                              have q96 := fun (q1 : ¬|x - a| < |x - b|) => have q49 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q48 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :); have q72 := (fun
                                (q31 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q13 q8)) => have q62 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q58 q31
                                (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q60 q61) :); have q63 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q49 q62 (@RankCircuits.Cash.Proof.both ℝ _ q46 _ q13 _ _ q54 _
                                (@RankCircuits.Cash.Proof.right1 ℝ _ q12 q7 q46 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q46 q7) (@RankCircuits.Cash.Proof.aj ℝ _ q12 _)) (@RankCircuits.Cash.Proof.right0 ℝ _ q53 q54 _ _ q54
                                (@RankCircuits.Cash.Proof.cLeaf ℝ _ q43 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ q54)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q54)) :);
                                have q70 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q42 q63 q69 :); have q71 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q37 q70
                                (@RankCircuits.Cash.Proof.both ℝ _ _ _ q67 q54 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q23 q46 q7 q65 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                (@RankCircuits.Cash.Proof.cLeaf ℝ _ q38 _ _ rfl) q21) q50 q21) :); (RankCircuits.Cash.Proof.hfalse q71 :) :); have q94 := (fun (q73 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq
                                (RankCircuits.Cash.Proof.node q24 q25)) => have q86 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q81 q73 (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q84 q85) :);
                                have q87 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q49 q86 (@RankCircuits.Cash.Proof.both ℝ _ q46 _ q24 _ _ q82 _ (@RankCircuits.Cash.Proof.right1 ℝ _ q12 q23 q46 _ _
                                (@RankCircuits.Cash.Proof.ajs ℝ _ q46 q23) (@RankCircuits.Cash.Proof.aj ℝ _ q12 _)) (@RankCircuits.Cash.Proof.right0 ℝ _ q53 q82 _ _ q82 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q43 _ _ rfl)
                                (@RankCircuits.Cash.Proof.azl ℝ _ q82)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q82)) :); have q92 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q42 q87 q91 :);
                                have q93 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q80 q92 (@RankCircuits.Cash.Proof.both ℝ _ _ q54 q88 q82 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q7 q46 q23 q65 _ _ _ q19
                                (@RankCircuits.Cash.Proof.cLeaf ℝ _ q38 _ _ rfl) q21) q32 q21) :); (RankCircuits.Cash.Proof.hfalse q93 :) :); (Or.elim (Or.imp q17 q29 (And.right (And.right q30))) q72 q94 :)
                              exact Classical.byContradiction q96)
  unfold tangent
  nlinarith only [sq_lt_sq.mpr this]

theorem tangent_knot {i : Fin n} {x : ℝ} (h : |x-knot w i| < w/n/2)
    (j : Fin n) : tangent (knot w j) x ≤ tangent (knot w i) x ∧
      (tangent (knot w j) x = tangent (knot w i) x → i = j) := by
  by_cases e : i = j
  · simp [e]
  · have ne := tangent_lt (lt_of_lt_of_le (by linarith : 2*|x-knot w i| < w/n)
      (knot_separate e))
    exact ⟨ne.le, fun h => (ne.ne h).elim⟩

end OAI.NumberTheory.EllipticRank.Apex
