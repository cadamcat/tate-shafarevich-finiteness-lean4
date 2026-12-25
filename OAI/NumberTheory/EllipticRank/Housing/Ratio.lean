-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Cash.L

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

/-- One-sided logarithmic comparison for nonnegative reals. -/
structure Up (a x y : ℝ) : Prop where
  left : 0 ≤ x
  bound : x ≤ Real.exp a * y

/-- Two-sided logarithmic comparison. -/
structure Close (a x y : ℝ) : Prop where
  up : Up a x y
  down : Up a y x

variable {a b x y z x' y' : ℝ}

namespace Up

theorem right (h : Up a x y) : 0 ≤ y :=
  nonneg_of_mul_nonneg_right (h.left.trans h.bound) (Real.exp_pos _)

theorem lower (h : Up a x y) : (1 - a) * x ≤ y := by
  calc
    _ ≤ Real.exp (-a) * x :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-a)]) h.left
    _ ≤ _ := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      exact h.bound

theorem upper (h : Up a x y) (hb : 0 ≤ b) (hb' : b ≤ 1) (ha : a ≤ b/2) :
    x ≤ (1 + b) * y := by
  have : 1 ≤ (1+b)*(1-a) := by (set_option backward.isDefEq.respectTransparency false in
                                let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                let q3 := RankCircuits.Cash.Proof.pre b 1 RankCircuits.Cash.Proof.eps
                                have q4 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q5 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 b) q4
                                let q6 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q3
                                have q7 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q6
                                have q8 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q5 q7
                                have q9 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q8 hb'
                                have q10 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                                have q11 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                have q12 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q11
                                let q13 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3
                                have q14 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 b) q12 (@RankCircuits.Cash.Proof.azr ℝ q2 q13)
                                have q15 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q14 hb
                                have q16 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q13
                                have q17 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q10 q15 q16
                                have q18 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl
                                have q19 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q19 rfl
                                have q21 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q10 q18 q20
                                have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q3) rfl
                                have q23 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q3)
                                have q24 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q20 q22 q23
                                have q25 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q9 q18 q24
                                have q26 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q19 rfl
                                have q28 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q27
                                have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q3) rfl
                                have q30 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 b) q28 q29
                                have q31 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 b 2) q30
                                let q32 := RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps
                                have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q34 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 a) q33
                                let q35 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32
                                have q36 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q3) q35
                                have q37 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q31 q34 q36
                                have q38 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q37 ha
                                have q39 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q25 q38 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q35 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q35)
                                  (@RankCircuits.Cash.Proof.cLeaf ℝ _ q3 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ _))
                                have q40 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                                have q41 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q35
                                have q42 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q21 q39 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q40 q41)
                                have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q3) rfl
                                have q44 := RankCircuits.Cash.Proof.preL b _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q32)
                                have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q44 rfl
                                have q46 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q43 q45 (@RankCircuits.Cash.Proof.ajs ℝ _ q13 _)
                                have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                                have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q32) rfl
                                have q49 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q47 q48 q41
                                let q50 := RankCircuits.Cash.Proof.pre b 1 q32
                                have q51 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q35) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                  ⟨0, 1, 0⟩ q50) q13)
                                have q52 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q49 q46 q51
                                have q53 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q17 q42 q52
                                have q54 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ b _ q13 _ (@RankCircuits.Cash.Proof.normOne ℝ q2) (@RankCircuits.Cash.Proof.normAtom ℝ q2 b) q16)
                                  (@RankCircuits.Cash.Proof.normSub ℝ _ _ a _ q35 _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q34 q41) q52
                                have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q57 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q55 q56 q11
                                have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q59 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q58 q4 q11
                                have q60 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q57 q59 q11
                                have q61 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q54 q60) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
                                  (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q55 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                have q63 := RankCircuits.Cash.Proof.preR b _ _ _ 1 (RankCircuits.Cash.Proof.preB a _ _ _ 1 1 q19)
                                have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q63 rfl
                                have q65 := RankCircuits.Cash.Proof.preR b _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q2 q32)
                                have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q65 rfl
                                have q67 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q64 q66 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q50) rfl
                                have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q3) rfl
                                have q70 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q68 q69 (@RankCircuits.Cash.Proof.aj ℝ _ _ q6)
                                have q71 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q50 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                let q72 := RankCircuits.Cash.Proof.pre a 2 RankCircuits.Cash.Proof.eps
                                let q73 := RankCircuits.Cash.Proof.pre b 1 q72
                                let q74 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q73
                                let q75 := RankCircuits.Cash.Proof.node q74 q6
                                have q76 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q50) q75
                                have q77 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q71 (@RankCircuits.Cash.Proof.ajs ℝ q2 q6 q74) q76
                                have q78 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q70 q67 q77
                                have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q32) rfl
                                have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB a _ _ _ 1 1 q19) rfl
                                let q81 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32
                                let q82 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q72
                                have q83 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q79 q80 (@RankCircuits.Cash.Proof.ajs ℝ q2 q81 q82)
                                have q84 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node q82 q81) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q50) q75)
                                have q85 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q83 q78 q84
                                have q86 := RankCircuits.Cash.Proof.preB b _ _ _ 1 1 (RankCircuits.Cash.Proof.preB a _ _ _ 1 1 q19)
                                have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q86 rfl
                                have q88 := RankCircuits.Cash.Proof.preB b _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsR ℝ q2 q32)
                                have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q88 rfl
                                have q90 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q87 q89 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                have q91 := RankCircuits.Cash.Proof.preB b _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q32)
                                have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 rfl
                                have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB b _ _ _ 1 1 q19) rfl
                                have q94 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q92 q93 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                let q95 := RankCircuits.Cash.Proof.pre b 2 q32
                                have q96 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q95 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                let q97 := RankCircuits.Cash.Proof.pre b 2 q72
                                let q98 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q97
                                let q99 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre b 2 RankCircuits.Cash.Proof.eps)
                                let q100 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q95
                                let q101 := RankCircuits.Cash.Proof.node q98 q99
                                have q102 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q96 (@RankCircuits.Cash.Proof.aj ℝ q2 q98 q99) (@RankCircuits.Cash.Proof.aj ℝ q2 q100 q101)
                                have q103 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q90 q94 q102
                                have q104 := RankCircuits.Cash.Proof.preL b _ _ _ 1 (RankCircuits.Cash.Proof.preB a _ _ _ 1 1 q19)
                                have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q104 rfl
                                have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
                                have q107 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q105 q106 (@RankCircuits.Cash.Proof.ajs ℝ _ q74 _)
                                let q108 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q50
                                have q109 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.node q108 q74) (RankCircuits.Cash.Proof.node q100 q101)
                                have q110 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q107 q103 q109
                                let q111 := RankCircuits.Cash.Proof.node q81 q99
                                have q112 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q2 q81 q99) (@RankCircuits.Cash.Proof.aj ℝ q2 q98 q111)
                                let q113 := RankCircuits.Cash.Proof.node q100 q82
                                let q114 := RankCircuits.Cash.Proof.node q98 q111
                                have q115 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q2 q82 q100) q112 (@RankCircuits.Cash.Proof.aj ℝ q2 q113 q114)
                                have q116 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q50 (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                have q117 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q73 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                have q118 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q73) q6
                                have q119 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q117 q118
                                let q120 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q73) q6
                                have q121 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ q50) q120
                                have q122 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q116 q119 q121
                                have q123 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node q113 q114) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ q50) q120)
                                have q124 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q115 q122 q123
                                have q125 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q85 q110 q124
                                have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 rfl
                                have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q44 rfl
                                have q129 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q127 q128 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 rfl
                                have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q88 rfl
                                have q132 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q130 q131 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q91 rfl
                                have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB b _ _ _ 1 1 q19) rfl
                                have q135 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q133 q134 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q136 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q95 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                have q137 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q97) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre b 2 RankCircuits.Cash.Proof.eps))
                                let q138 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q95
                                let q139 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q97) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre b 2 RankCircuits.Cash.Proof.eps))
                                have q140 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q136 q137 (@RankCircuits.Cash.Proof.aj ℝ q2 q138 q139)
                                have q141 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q132 q135 q140
                                let q142 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q73)
                                have q143 := @RankCircuits.Cash.Proof.ajs ℝ q2 q142 (RankCircuits.Cash.Proof.node q138 q139)
                                have q144 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q129 q141 q143
                                have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB a _ _ _ 1 1 q19) rfl
                                let q146 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q72
                                have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
                                have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q65 rfl
                                have q149 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q147 q148 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                have q150 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q145 q149 (@RankCircuits.Cash.Proof.aj ℝ q2 q146 q142)
                                let q151 := RankCircuits.Cash.Proof.node q138 q146
                                have q152 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q2 q146 q138) (@RankCircuits.Cash.Proof.aj ℝ q2 q151 q139)
                                have q153 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q50 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                have q154 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q73 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q155 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q153 q154 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                let q156 := RankCircuits.Cash.Proof.node q151 q139
                                let q157 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q73
                                have q158 := @RankCircuits.Cash.Proof.aj ℝ q2 q156 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q50) q157)
                                have q159 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q152 q155 q158
                                have q160 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q150 q144 q159
                                have q162 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q15 q42 q46
                                have q163 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q50 (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨0, 3, 0⟩) rfl
                                let q164 := RankCircuits.Cash.Proof.node q157 q13
                                have q165 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ q50) q164
                                have q166 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q163 (@RankCircuits.Cash.Proof.ajs ℝ q2 q13 q157) q165
                                have q167 := @RankCircuits.Cash.Proof.aj ℝ q2 q156 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ q50) q164)
                                have q168 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q166 q167
                                have q170 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q95 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                have q171 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q172 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q170 q171 q11
                                have q173 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q97 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q174 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre b 2 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q175 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q174 (@RankCircuits.Cash.Proof.azr ℝ q2 q81)
                                have q176 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q173 q175 (@RankCircuits.Cash.Proof.azl ℝ q2 q81)
                                have q177 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q172 q176 (@RankCircuits.Cash.Proof.azl ℝ q2 q81)
                                have q178 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q50 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                have q179 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q73 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q180 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q181 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q179 q180 q11
                                have q182 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q178 q181 q11
                                have q183 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q177 q182 (@RankCircuits.Cash.Proof.azr ℝ q2 q81)
                                have q186 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q50 (⟨3, 0, 0⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q187 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q179 (@RankCircuits.Cash.Proof.azl ℝ q2 q6)
                                have q188 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q186 q187 (@RankCircuits.Cash.Proof.aj ℝ q2 q108 q6)
                                have q189 := @RankCircuits.Cash.Proof.aj ℝ q2 q81 (RankCircuits.Cash.Proof.node q108 q6)
                                have q190 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q177 q188 q189
                                have q192 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl
                                have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q32) rfl
                                have q194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q3) rfl
                                have q195 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q32) q13
                                have q196 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q193 q194 q195
                                have q197 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q38 q192 q196
                                have q198 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q32 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q199 := @RankCircuits.Cash.Proof.left1 ℝ _ q108 q6 q13 RankCircuits.Cash.Proof.z q108 q180 (@RankCircuits.Cash.Proof.azr ℝ q2 q108)
                                have q200 := @RankCircuits.Cash.Proof.both ℝ _ q81 (RankCircuits.Cash.Proof.node q108 q6) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q32) q13 q35 q108 (RankCircuits.Cash.Proof.node q35 q108) q198 q199
                                  (@RankCircuits.Cash.Proof.aj ℝ q2 q35 q108)
                                have q203 := fun (q1 : ¬1 ≤ (1 + b) * (1 - a)) => have q62 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q61 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                  have q126 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q53 q62 q125 :); have q161 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q62 q62 q160 :);
                                  have q169 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q162 q161 q168 :);
                                  have q184 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q126 q169 q183 :);
                                  have q185 := (RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q9 q184 (@RankCircuits.Cash.Proof.mulL ℝ _ _ q6 q81 q81 _ _ q79 q128 (@RankCircuits.Cash.Proof.aj ℝ _ q81 _)) :);
                                  have q191 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q126 q161 q190 :);
                                  have q201 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q191 q197 q200 :);
                                  have q202 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q185 q201 (@RankCircuits.Cash.Proof.both ℝ _ q81 _ q35 q108 _ _ _ q33 q58 q11) :);
                                  (RankCircuits.Cash.Proof.hfalse q202 :)
                                exact Classical.byContradiction q203)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q3 := RankCircuits.Cash.Proof.pre b 1 RankCircuits.Cash.Proof.eps
   have q4 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q3) rfl
   let q5 := RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps
   have q6 := RankCircuits.Cash.Proof.preL b _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q5)
   have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q6 rfl
   have q8 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q4 q7 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q9 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
   have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
   have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q5) rfl
   let q12 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5
   have q13 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q12
   have q14 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q10 q11 q13
   let q15 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3
   have q16 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre b 1 q5))
   have q17 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre b 1 q5)))
     (RankCircuits.Cash.Proof.node q15 q12)
   have q18 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q16 (@RankCircuits.Cash.Proof.ajs ℝ q2 q12 q15) q17
   have q19 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q14 q8 q18
   have q20 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ b _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ b) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     (@RankCircuits.Cash.Proof.normSub ℝ _ _ a _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ a _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ a) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q19
   have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q21
   have q23 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q20 q22 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q21 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q24 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q23 this
   have q25 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
   have q26 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
   have q27 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q26
   have q28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 b) q27 (@RankCircuits.Cash.Proof.azr ℝ q2 q15)
   have q29 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q28 hb
   have q30 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q15
   have q31 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q25 q29 q30
   let q32 := RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps
   have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q32) rfl
   have q34 := RankCircuits.Cash.Proof.preR x _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q2 q5)
   have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q34 rfl
   have q36 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q33 q35 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q37 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ a _ q12 _ (@RankCircuits.Cash.Proof.normOne ℝ q2) (@RankCircuits.Cash.Proof.normNeg ℝ _ a _ q12 (@RankCircuits.Cash.Proof.normAtom ℝ _ a)
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q5 _ _ rfl)) q13) (@RankCircuits.Cash.Proof.normAtom ℝ q2 x) q36
   have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q39 := RankCircuits.Cash.Proof.pre x 1 q5
   have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q41 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q38 q40 q26
   have q42 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 y) (RankCircuits.Cash.Proof.normNeg _ _ _ q37 q41) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q43 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q42 (lower h)
   have q44 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl
   have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q9 rfl
   have q46 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q25 q44 q45
   have q47 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q48 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 b) q47
   have q49 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
   have q50 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q48 q49
   have q51 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q50 hb'
   have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q3) rfl
   have q53 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q3)
   have q54 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q45 q52 q53
   have q55 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q51 q44 q54
   have q56 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
   have q57 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q3)
   have q58 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q46 q55 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q56 q57)
   have q59 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q9 rfl
   have q61 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q60
   have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q3) rfl
   have q63 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 b) q61 q62
   have q64 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 b 2) q63
   have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q66 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 a) q65
   have q67 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q3) q12
   have q68 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q64 q66 q67
   have q69 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q68 ha
   have q70 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q58 q69 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ q12 _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ q12 _ _ q12 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q3 _ _ rfl)
     (@RankCircuits.Cash.Proof.azl ℝ _ q12)) q13)
   let q71 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32
   have q72 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 x) q27 (@RankCircuits.Cash.Proof.azr ℝ q2 q71)
   have q73 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q72 (left h)
   have q74 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q70 q73 q36
   have q75 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q43 q74 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q71 _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q71 _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q32 _ _ rfl)
     (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q39 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ _))
   let q76 := RankCircuits.Cash.Proof.pre y 1 RankCircuits.Cash.Proof.eps
   have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q76) rfl
   have q78 := RankCircuits.Cash.Proof.preL b _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q76)
   have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q78 rfl
   have q80 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q77 q79 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q81 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q31 q75 q80
   have q82 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ b _ q15 _ (@RankCircuits.Cash.Proof.normOne ℝ q2) (@RankCircuits.Cash.Proof.normAtom ℝ q2 b) q30)
     (@RankCircuits.Cash.Proof.normAtom ℝ q2 y) q80
   have q83 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q84 := RankCircuits.Cash.Proof.pre b 1 q76
   have q85 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q86 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q83 q85 q26
   let q87 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q76
   let q88 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q84
   have q89 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node q71 q87) q88
   have q90 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q2 q71 q87) q89
   have q91 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 x) (RankCircuits.Cash.Proof.normNeg _ _ _ q82 q86) q90
   have q97 := RankCircuits.Cash.Proof.preR y _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q2 q5)
   have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL b _ _ _ 1 q97) rfl
   have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB b _ _ _ 1 1 q97) rfl
   have q100 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q98 q99 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q97 rfl
   have q102 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q79 q101 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q103 := RankCircuits.Cash.Proof.preB b _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q76)
   have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q103 rfl
   have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR b _ _ _ 1 q97) rfl
   have q106 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q104 q105 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q107 := RankCircuits.Cash.Proof.pre y 1 q5
   let q108 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q84
   let q109 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q107) q108
   let q110 := RankCircuits.Cash.Proof.pre b 2 q76
   let q111 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q110
   let q112 := RankCircuits.Cash.Proof.pre b 1 q107
   have q113 := @RankCircuits.Cash.Proof.ajs ℝ q2 q109 (RankCircuits.Cash.Proof.node q111 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q112))
   have q114 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q102 q106 q113
   have q115 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q112 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q116 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q112
   have q117 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q115 (@RankCircuits.Cash.Proof.aj ℝ q2 q111 q116)
   let q118 := RankCircuits.Cash.Proof.pre b 2 q107
   let q119 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q118
   let q120 := RankCircuits.Cash.Proof.node q111 q116
   let q121 := RankCircuits.Cash.Proof.node q109 q119
   have q122 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q117 (@RankCircuits.Cash.Proof.ajs ℝ q2 q119 q109) (@RankCircuits.Cash.Proof.aj ℝ q2 q120 q121)
   have q123 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q100 q114 q122
   have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q76) rfl
   have q126 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q33 q125 (@RankCircuits.Cash.Proof.aj ℝ q2 q71 q87)
   have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL b _ _ _ 1 q34) rfl
   have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL b _ _ _ 1 q97) rfl
   have q129 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q127 q128 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   let q130 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q112
   let q131 := RankCircuits.Cash.Proof.pre b 1 q39
   let q132 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q131
   let q133 := RankCircuits.Cash.Proof.node q130 q71
   let q134 := RankCircuits.Cash.Proof.node q132 q87
   have q135 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q2 q71 q130) (@RankCircuits.Cash.Proof.ajs ℝ q2 q87 q132) (@RankCircuits.Cash.Proof.aj ℝ q2 q133 q134)
   have q136 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q126 q129 q135
   have q137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q84) rfl
   have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB b _ _ _ 1 1 q97) rfl
   have q139 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q137 q138 (@RankCircuits.Cash.Proof.aj ℝ _ q88 _)
   let q140 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q118
   have q141 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node q133 q134) (RankCircuits.Cash.Proof.node q88 q140)
   have q142 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q136 q139 q141
   have q143 := RankCircuits.Cash.Proof.preL b _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q32)
   have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q143 rfl
   have q145 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q144 q35 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q78 rfl
   have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q97 rfl
   have q148 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q146 q147 (@RankCircuits.Cash.Proof.ajs ℝ _ q88 _)
   let q149 := RankCircuits.Cash.Proof.pre b 1 q32
   let q150 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q39) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q149)
   let q151 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q107
   let q152 := RankCircuits.Cash.Proof.node q151 q88
   have q153 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q145 q148 (@RankCircuits.Cash.Proof.ajs ℝ q2 q150 q152)
   have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q103 rfl
   have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR b _ _ _ 1 q97) rfl
   have q156 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q154 q155 (@RankCircuits.Cash.Proof.aj ℝ _ _ q130)
   let q157 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q110
   have q158 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.node q152 q150) (RankCircuits.Cash.Proof.node q157 q130)
   have q159 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q153 q156 q158
   have q160 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q112 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q161 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q112
   have q162 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q160 (@RankCircuits.Cash.Proof.aj ℝ q2 q157 q161)
   let q163 := RankCircuits.Cash.Proof.node q157 q161
   have q164 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q162 (@RankCircuits.Cash.Proof.aj ℝ q2 q163 q71)
   let q165 := RankCircuits.Cash.Proof.node q163 q71
   have q166 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q164 (@RankCircuits.Cash.Proof.aj ℝ q2 q165 q134)
   have q167 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q84 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q168 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q84
   have q169 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q167 (@RankCircuits.Cash.Proof.aj ℝ q2 q151 q168)
   let q170 := RankCircuits.Cash.Proof.node q151 q168
   let q171 := RankCircuits.Cash.Proof.node q150 q140
   have q172 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q169 (@RankCircuits.Cash.Proof.ajs ℝ q2 q140 q150) (@RankCircuits.Cash.Proof.aj ℝ q2 q170 q171)
   let q173 := RankCircuits.Cash.Proof.node q165 q134
   let q174 := RankCircuits.Cash.Proof.node q170 q171
   have q175 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q166 q172 (@RankCircuits.Cash.Proof.aj ℝ q2 q173 q174)
   have q176 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q142 q159 q175
   have q178 := RankCircuits.Cash.Proof.preL b _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q39)
   have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q178 rfl
   have q180 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q143 rfl
   have q181 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q180 q79 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q108)
   let q182 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q149
   let q183 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q131
   have q184 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.node q108 q182) q183
   have q185 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q181 q179 q184
   have q186 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q39) rfl
   have q187 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q32) rfl
   let q188 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32
   let q189 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q76
   have q190 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q187 q77 (@RankCircuits.Cash.Proof.aj ℝ q2 q188 q189)
   let q191 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q39
   have q192 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node q188 q189) q191
   have q193 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q190 q186 q192
   let q194 := RankCircuits.Cash.Proof.node q183 q189
   have q195 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q2 q189 q183) (@RankCircuits.Cash.Proof.aj ℝ q2 q188 q194)
   let q196 := RankCircuits.Cash.Proof.node q191 q182
   have q197 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q2 q191 q182) (@RankCircuits.Cash.Proof.aj ℝ q2 q108 q196)
   let q198 := RankCircuits.Cash.Proof.node q188 q194
   let q199 := RankCircuits.Cash.Proof.node q108 q196
   have q200 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q195 q197 (@RankCircuits.Cash.Proof.aj ℝ q2 q198 q199)
   have q201 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q193 q185 q200
   have q202 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q31 q43 q201
   have q203 := @RankCircuits.Cash.Proof.left1 ℝ _ q163 q71 q188 RankCircuits.Cash.Proof.z q163 q38 (@RankCircuits.Cash.Proof.azr ℝ q2 q163)
   have q204 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q131 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q205 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q206 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q204 q205 q26
   have q207 := @RankCircuits.Cash.Proof.both ℝ _ q165 q134 q188 q194 q163 RankCircuits.Cash.Proof.z q163 q203 q206 (@RankCircuits.Cash.Proof.azr ℝ q2 q163)
   have q208 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q84 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q209 := @RankCircuits.Cash.Proof.left1 ℝ _ q151 q168 q108 q88 q152 q208 (@RankCircuits.Cash.Proof.aj ℝ q2 q151 q88)
   have q210 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q149 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q211 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q40 q210 q26
   have q212 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q211 (@RankCircuits.Cash.Proof.azl ℝ q2 q140)
   let q213 := RankCircuits.Cash.Proof.node q152 q140
   have q214 := @RankCircuits.Cash.Proof.both ℝ _ q170 q171 q108 q196 q152 q140 q213 q209 q212 (@RankCircuits.Cash.Proof.aj ℝ q2 q152 q140)
   have q215 := @RankCircuits.Cash.Proof.both ℝ _ q173 q174 q198 q199 q163 q213 (RankCircuits.Cash.Proof.node q163 q213) q207 q214 (@RankCircuits.Cash.Proof.aj ℝ q2 q163 q213)
   have q217 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q110 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q218 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q112 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q219 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q217 q218 q26
   have q220 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q118 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q221 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q107 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q222 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q221 q85 q26
   have q223 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q222 q220 q26
   have q224 := @RankCircuits.Cash.Proof.both ℝ _ q120 q121 q163 q213 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q219 q223 q26
   have q226 := fun (q1 : ¬x ≤ (1 + b) * y) => have q92 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q91 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
     have q93 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q81 q92 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q88 q71 _ q71 (@RankCircuits.Cash.Proof.right1 ℝ _ q71 q87 _ _ q71 q83
     (@RankCircuits.Cash.Proof.azr ℝ q2 q71)) q85 (@RankCircuits.Cash.Proof.azr ℝ q2 q71)) :); have q94 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q70 q93 q36 :);
     have q95 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q43 q94 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q71 _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q71 _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q32 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q39 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
     have q96 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q31 q95 q80 :); have q124 := (RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q24 q96 q123 :);
     have q177 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ _ _ _ q25 q24 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q16 q17)) q92 q176 :);
     have q216 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q177 q202 q215 :);
     have q225 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q124 q216 q224 :); (RankCircuits.Cash.Proof.hfalse q225 :)
   exact Classical.byContradiction q226)

theorem widen (h : Up a x y) (hab : a ≤ b) : Up b x y :=
  ⟨h.left, h.bound.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) h.right)⟩

theorem of_le (hx : 0 ≤ x) (hle : x ≤ y) : Up 0 x y :=
  ⟨hx, by simpa⟩

theorem of_linear (hx : 0 ≤ x) (hy : 0 ≤ y) (hle : x ≤ (1+a)*y) : Up a x y :=
  ⟨hx, hle.trans (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp a]) hy)⟩

theorem refl (hx : 0 ≤ x) : Up 0 x x := of_le hx le_rfl

theorem trans (h : Up a x y) (g : Up b y z) : Up (a+b) x z :=
  ⟨h.left, by
    rw [Real.exp_add, mul_assoc]
    exact h.bound.trans (mul_le_mul_of_nonneg_left g.bound (Real.exp_pos _).le)⟩

theorem trans_le (h : Up a x y) (g : y ≤ z) : Up a x z :=
  add_zero a ▸ h.trans (of_le h.right g)

theorem of_left (h : Up a x y) (hx' : 0 ≤ x') (g : x' ≤ x) : Up a x' y :=
  ⟨hx', g.trans h.bound⟩

theorem mul (h : Up a x y) (g : Up b x' y') : Up (a+b) (x*x') (y*y') :=
  ⟨mul_nonneg h.left g.left, by
    rw [Real.exp_add, mul_mul_mul_comm]
    exact mul_le_mul h.bound g.bound g.left (h.left.trans h.bound)⟩

theorem mul_right (h : Up a x y) (hz : 0 ≤ z) : Up a (x*z) (y*z) :=
  add_zero a ▸ h.mul (refl hz)

theorem mul_left (h : Up a x y) (hz : 0 ≤ z) : Up a (z*x) (z*y) :=
  zero_add a ▸ (refl hz).mul h

theorem add (h : Up a x y) (g : Up a x' y') : Up a (x+x') (y+y') :=
  ⟨add_nonneg h.left g.left, by rw [mul_add]; exact add_le_add h.bound g.bound⟩

theorem pow (h : Up a x y) (n : ℕ) : Up (n*a) (x^n) (y^n) :=
  ⟨pow_nonneg h.left _, by
    rw [Real.exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ h.left h.bound n⟩

theorem pos (h : Up a x y) (hx : 0 < x) : 0 < y :=
  pos_of_mul_pos_right (hx.trans_le h.bound) (Real.exp_pos _).le

theorem inv (h : Up a x y) (hx : 0 < x) : Up a y⁻¹ x⁻¹ :=
  ⟨inv_nonneg.mpr h.right, by
    rw [← div_eq_mul_inv, le_div_iff₀ hx, inv_mul_le_iff₀ (h.pos hx), mul_comm]
    exact h.bound⟩

theorem sum {ι : Type*} {s : Finset ι} {f g : ι → ℝ} (h : ∀ i ∈ s, Up a (f i) (g i)) :
    Up a (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  ⟨Finset.sum_nonneg fun i hi => (h i hi).left, by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => (h i hi).bound⟩

end Up

namespace Close

theorem refl (hx : 0 ≤ x) : Close 0 x x := ⟨.refl hx, .refl hx⟩

theorem symm (h : Close a x y) : Close a y x := ⟨h.down, h.up⟩

theorem trans (h : Close a x y) (g : Close b y z) : Close (a+b) x z :=
  ⟨h.up.trans g.up, by rw [add_comm]; exact g.down.trans h.down⟩

theorem widen (h : Close a x y) (hab : a ≤ b) : Close b x y :=
  ⟨h.up.widen hab, h.down.widen hab⟩

theorem of_abs (hy : 0 ≤ y) (ha : 0 ≤ a) (ha' : a ≤ 1) (h : |x-y| ≤ a/2*y) :
    Close a x y := by
  have : y/2 ≤ x := by (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                        have q4 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                        have q5 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q4
                        let q6 := RankCircuits.Cash.Proof.pre y 1 RankCircuits.Cash.Proof.eps
                        have q7 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                        have q8 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 y) q5 q7
                        have q9 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q8 hy
                        let q10 := RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps
                        have q11 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q12 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 a) q11
                        have q13 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
                        have q14 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q12 q13
                        have q15 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q14 ha'
                        have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q6) rfl
                        have q17 := RankCircuits.Cash.Proof.preL y _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q3 q10)
                        have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q17 rfl
                        have q19 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q16 q18 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                        have q20 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q9 q15 q19
                        have q21 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                        have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q21 rfl
                        have q23 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 2) q22
                        have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q6) rfl
                        have q25 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 y) q23 q24
                        have q26 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 y 2) q25
                        let q27 := RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps
                        have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q29 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 x) q28
                        have q30 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q6) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q27)
                        have q31 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q26 q29 q30
                        have q33 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl
                        have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q6) rfl
                        have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q27) rfl
                        have q36 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q27)
                        have q37 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q34 q35 q36
                        have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q10) rfl
                        have q40 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 a) q23 q39
                        have q41 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 a 2) q40
                        have q42 := RankCircuits.Cash.Proof.preR y _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q10)
                        have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q42 rfl
                        have q44 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q41 (@RankCircuits.Cash.Proof.normAtom ℝ q3 y) q43
                        let q45 := RankCircuits.Cash.Proof.pre |x - y| 1 RankCircuits.Cash.Proof.eps
                        have q46 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q47 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (|x - y|)) q46
                        let q48 := RankCircuits.Cash.Proof.pre y 1 q10
                        have q49 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q48) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q45)
                        have q50 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q44 q47 q49
                        have q51 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q50 h
                        have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q45) rfl
                        have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q48) rfl
                        have q54 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q52 q53 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                        have q55 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q51 q33 q54
                        have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q57 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q56 q28 q4
                        have q58 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ x y _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 x) (@RankCircuits.Cash.Proof.normNeg ℝ _ y _ _
                          (@RankCircuits.Cash.Proof.normAtom ℝ q3 y) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q6 _ _ rfl)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) q57
                        have q59 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q60 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q61 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q59 q60 q4
                        have q62 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (|x - y|)) (RankCircuits.Cash.Proof.normNeg _ _ _ q58 q61) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
                          (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                        have q63 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q3 (x - y))
                        have q64 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q62 (And.left (And.right q63))
                        have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q27) rfl
                        have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q45) rfl
                        have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q6) rfl
                        have q68 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q66 q67 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                        have q69 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q45) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q6)) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q27)
                        have q70 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q68 q65 q69
                        have q71 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q64 q33 q70
                        have q72 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q55 q71 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
                          (@RankCircuits.Cash.Proof.cLeaf ℝ _ q45 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                        have q73 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q74 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q27 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                        have q75 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q48)
                        have q76 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q48)
                        have q77 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q73 (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q74 q75) q76
                        have q80 := fun (q1 : ¬y / 2 ≤ x) => have q32 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q31 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                          have q38 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q32 q33 q37 :); have q78 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q38 q72 q77 :);
                          have q79 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q20 q78 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q59
                          (@RankCircuits.Cash.Proof.cLeaf ℝ _ q48 _ _ rfl) q4) :); (RankCircuits.Cash.Proof.hfalse q79 :)
                        exact Classical.byContradiction q80)
  exact ⟨.of_linear (by (set_option backward.isDefEq.respectTransparency false in
                         let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                         have q3 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                         have q4 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q3
                         let q5 := RankCircuits.Cash.Proof.pre y 1 RankCircuits.Cash.Proof.eps
                         have q6 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                         have q7 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 y) q4 q6
                         have q8 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q7 hy
                         have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         have q10 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                         have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q10 rfl
                         have q12 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q11
                         have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q5) rfl
                         have q14 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 y) q12 q13
                         have q15 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 y 2) q14
                         have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q5 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                         let q17 := RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps
                         have q18 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q5)
                         have q19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 x) (RankCircuits.Cash.Proof.normNeg _ _ _ q15 q16) q18
                         have q20 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q19 this
                         have q21 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl
                         have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q5) rfl
                         have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q17) rfl
                         have q24 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q17)
                         have q25 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q22 q23 q24
                         have q26 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q20 q21 q25
                         have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q28 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 x) q27
                         have q29 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
                         have q30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q28 q29
                         have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q17) rfl
                         have q34 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q17 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                         have q35 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                         have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q39 := fun (q1 : ¬0 ≤ x) => have q31 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q30 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                           have q33 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q31 q21 q32 :); have q36 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q26 q33
                           (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q34 q35) :); have q38 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q8 q36 q37 :); (RankCircuits.Cash.Proof.hfalse q38 :)
                         exact Classical.byContradiction q39)) hy (by (set_option backward.isDefEq.respectTransparency false in
                                                                       let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                       have q3 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       let q4 := RankCircuits.Cash.Proof.pre y 1 RankCircuits.Cash.Proof.eps
                                                                       have q5 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q6 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                                                       have q7 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3 q5 q6
                                                                       have q8 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ x y _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ x)
                                                                         (@RankCircuits.Cash.Proof.normNeg ℝ _ y _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ y) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                                                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q7
                                                                       have q9 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (|x - y|)) q8 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                       have q10 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q2 (x - y))
                                                                       have q11 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q9 (And.left q10)
                                                                       have q12 := And.left (@RankCircuits.Cash.Rules.abs_rule ℝ q2 (x - y))
                                                                       have q13 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2
                                                                         (|x - y|)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) q6) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q12
                                                                       have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q4) rfl
                                                                       have q15 := RankCircuits.Cash.Proof.preL a _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q4)
                                                                       have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                                                                       have q17 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q14 q16 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                       have q18 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ a _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ _)
                                                                         (@RankCircuits.Cash.Proof.normAtom ℝ _ a) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.normAtom ℝ q2 y) q17
                                                                       have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       let q20 := RankCircuits.Cash.Proof.pre a 1 q4
                                                                       have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q22 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q19 q21 q6
                                                                       have q23 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 x) (RankCircuits.Cash.Proof.normNeg _ _ _ q18 q22)
                                                                         (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                       have q25 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                       have q26 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                                                       have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q26 rfl
                                                                       have q28 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q27
                                                                       have q29 := @RankCircuits.Cash.Proof.epsR ℝ q2 (RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps)
                                                                       have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q29 rfl
                                                                       have q31 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 a) q28 q30
                                                                       have q32 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 a 2) q31
                                                                       have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q15 rfl
                                                                       have q34 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q32 (@RankCircuits.Cash.Proof.normAtom ℝ q2 y) q33
                                                                       let q35 := RankCircuits.Cash.Proof.pre |x - y| 1 RankCircuits.Cash.Proof.eps
                                                                       have q36 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q37 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (|x - y|)) q36
                                                                       have q38 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q20) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q35)
                                                                       have q39 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q34 q37 q38
                                                                       have q40 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q39 h
                                                                       have q41 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl
                                                                       have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q20) rfl
                                                                       have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q35) rfl
                                                                       have q44 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q42 q43 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                       have q45 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q40 q41 q44
                                                                       have q47 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q35 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q48 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                         (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q4)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q35)
                                                                       have q51 := fun (q1 : ¬x ≤ (1 + a) * y) => have q24 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q23
                                                                         (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q46 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q24 q45
                                                                         (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q20 _ _ rfl)
                                                                         (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                         have q49 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q13 q46 (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q47 q48) :);
                                                                         have q50 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q11 q49 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                         (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q19 q6) q36 q6) :); (RankCircuits.Cash.Proof.hfalse q50 :)
                                                                       exact Classical.byContradiction q51)), .of_linear hy (by 
                                                              (set_option backward.isDefEq.respectTransparency false in
                                                               let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                               have q3 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                                               have q4 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q3
                                                               let q5 := RankCircuits.Cash.Proof.pre y 1 RankCircuits.Cash.Proof.eps
                                                               have q6 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                                               have q7 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 y) q4 q6
                                                               have q8 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q7 hy
                                                               have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                               have q10 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                                               have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q10 rfl
                                                               have q12 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q11
                                                               have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q5) rfl
                                                               have q14 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 y) q12 q13
                                                               have q15 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 y 2) q14
                                                               have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q5 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                               let q17 := RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps
                                                               have q18 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q5)
                                                               have q19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 x) (RankCircuits.Cash.Proof.normNeg _ _ _ q15 q16) q18
                                                               have q20 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q19 this
                                                               have q21 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl
                                                               have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q5) rfl
                                                               have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q17) rfl
                                                               have q24 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q17)
                                                               have q25 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q22 q23 q24
                                                               have q26 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q20 q21 q25
                                                               have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q28 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 x) q27
                                                               have q29 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
                                                               have q30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q28 q29
                                                               have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q17) rfl
                                                               have q34 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q17 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                               have q35 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                                               have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q39 := fun (q1 : ¬0 ≤ x) => have q31 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q30 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                                 have q33 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q31 q21 q32 :);
                                                                 have q36 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q26 q33 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q34 q35) :);
                                                                 have q38 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q8 q36 q37 :); (RankCircuits.Cash.Proof.hfalse q38 :)
                                                               exact Classical.byContradiction q39)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                          let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                                          have q3 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                                                                                          have q4 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q3
                                                                                                          have q5 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                            (RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps))
                                                                                                          have q6 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 a) q4 q5
                                                                                                          have q7 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q6 ha
                                                                                                          have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                          have q9 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                                                                                          have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q9 rfl
                                                                                                          have q11 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q10
                                                                                                          let q12 := RankCircuits.Cash.Proof.pre y 1 RankCircuits.Cash.Proof.eps
                                                                                                          have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q12) rfl
                                                                                                          have q14 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 y) q11 q13
                                                                                                          have q15 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 y 2) q14
                                                                                                          have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q12 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                                                          let q17 := RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps
                                                                                                          have q18 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (RankCircuits.Cash.Proof.leaf
                                                                                                            ⟨0, 1, 1⟩ q12)
                                                                                                          have q19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 x)
                                                                                                            (RankCircuits.Cash.Proof.normNeg _ _ _ q15 q16) q18
                                                                                                          have q20 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q19 this
                                                                                                          have q21 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl
                                                                                                          have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q12) rfl
                                                                                                          have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q17) rfl
                                                                                                          let q24 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q17
                                                                                                          have q25 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12) q24
                                                                                                          have q26 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q22 q23 q25
                                                                                                          have q27 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q20 q21 q26
                                                                                                          have q28 := RankCircuits.Cash.Proof.preL a _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q12)
                                                                                                          have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q28 rfl
                                                                                                          have q30 := RankCircuits.Cash.Proof.preL a _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q17)
                                                                                                          have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q30 rfl
                                                                                                          have q32 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q29 q31 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                                          have q33 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q7 q27 q32
                                                                                                          have q34 := @RankCircuits.Cash.Proof.epsR ℝ q2 (RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps)
                                                                                                          have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q34 rfl
                                                                                                          have q36 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 a) q11 q35
                                                                                                          have q37 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 a 2) q36
                                                                                                          have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q28 rfl
                                                                                                          have q39 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q37 (@RankCircuits.Cash.Proof.normAtom ℝ q2 y) q38
                                                                                                          let q40 := RankCircuits.Cash.Proof.pre |x - y| 1 RankCircuits.Cash.Proof.eps
                                                                                                          have q41 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                          have q42 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (|x - y|)) q41
                                                                                                          have q43 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ (RankCircuits.Cash.Proof.pre a 1 q12))
                                                                                                            (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
                                                                                                          have q44 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q39 q42 q43
                                                                                                          have q45 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q44 h
                                                                                                          have q46 := @RankCircuits.Cash.Proof.epsR ℝ q2 (RankCircuits.Cash.Proof.pre a 1 q12)
                                                                                                          have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
                                                                                                          have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q40) rfl
                                                                                                          have q49 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q47 q48 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                                          have q50 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q45 q21 q49
                                                                                                          have q51 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                          have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                          have q53 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q51 q52 q3
                                                                                                          have q54 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ x y _ _ _
                                                                                                            (@RankCircuits.Cash.Proof.normAtom ℝ q2 x) (@RankCircuits.Cash.Proof.normNeg ℝ _ y _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 y)
                                                                                                            (@RankCircuits.Cash.Proof.cLeaf ℝ _ q12 _ _ rfl)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) q53
                                                                                                          have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                          have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                          have q57 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q55 q56 q3
                                                                                                          have q58 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (|x - y|))
                                                                                                            (RankCircuits.Cash.Proof.normNeg _ _ _ q54 q57) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                                          have q59 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q2 (x - y))
                                                                                                          have q60 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q58 (And.left (And.right q59))
                                                                                                          have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q40) rfl
                                                                                                          have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q12) rfl
                                                                                                          have q63 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q12) q24
                                                                                                          have q64 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q62 q23 q63
                                                                                                          have q65 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q12) q24)
                                                                                                            (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q40)
                                                                                                          have q66 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q64 q61 q65
                                                                                                          have q67 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q60 q21 q66
                                                                                                          have q68 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q50 q67
                                                                                                            (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                                                                            (@RankCircuits.Cash.Proof.cLeaf ℝ _ q40 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                                          have q69 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                                            (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps))
                                                                                                          have q70 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2)
                                                                                                            (@RankCircuits.Cash.Proof.normAtom ℝ q2 a) q69
                                                                                                          have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q17) rfl
                                                                                                          have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
                                                                                                          have q73 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q71 q72 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                                          have q74 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q70 (@RankCircuits.Cash.Proof.normAtom ℝ q2 x) q73
                                                                                                          let q75 := RankCircuits.Cash.Proof.pre a 1 q17
                                                                                                          have q76 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                          have q77 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q52 q76 q3
                                                                                                          have q78 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 y)
                                                                                                            (RankCircuits.Cash.Proof.normNeg _ _ _ q74 q77) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                                            (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                                          have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q75) rfl
                                                                                                          have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q12) rfl
                                                                                                          have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q17) rfl
                                                                                                          have q83 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q12) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q17)
                                                                                                          have q84 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q81 q82 q83
                                                                                                          have q85 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q12)
                                                                                                            (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q17)) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q75)
                                                                                                          have q86 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q84 q80 q85
                                                                                                          have q90 := fun (q1 : ¬y ≤ (1 + a) * x) => have q79 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q78
                                                                                                            (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q87 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q79 q21 q86 :);
                                                                                                            have q88 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q68 q87
                                                                                                            (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ q24 _ _ _ _ _
                                                                                                            (@RankCircuits.Cash.Proof.cLeaf ℝ _ q12 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q17 _ _ rfl) q3)
                                                                                                            (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                                                                                                            have q89 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q33 q88
                                                                                                            (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q75 _ _ rfl)
                                                                                                            (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q3) :); (RankCircuits.Cash.Proof.hfalse q89 :)
                                                                                                          exact Classical.byContradiction q90))⟩

theorem of_unit (ha : a ≤ 1) (h : |x-1| ≤ a/2) : Close a x 1 :=
  of_abs zero_le_one (by (set_option backward.isDefEq.respectTransparency false in
                          let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                          have q3 := And.left (@RankCircuits.Cash.Rules.abs_rule ℝ q2 (x - 1))
                          have q4 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                            (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q3
                          have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          have q6 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                          have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q6 rfl
                          have q8 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q7
                          have q9 := @RankCircuits.Cash.Proof.epsR ℝ q2 (RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps)
                          have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q9 rfl
                          have q11 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 a) q8 q10
                          have q12 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 a 2) q11
                          have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre |x - 1| 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q14 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (|x - 1|)) q13
                          have q15 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ (RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                            (RankCircuits.Cash.Proof.pre |x - 1| 1 RankCircuits.Cash.Proof.eps))
                          have q16 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q12 q14 q15
                          have q17 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q16 h
                          have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q19 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 a) q18
                          have q20 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps))
                          have q21 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q19 q20
                          have q23 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl
                          have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q9 rfl
                          have q28 := fun (q1 : ¬0 ≤ a) => have q22 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q21 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                            have q25 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q22 q23 q24 :); have q26 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q17 q25 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                            (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q27 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q4 q26 q13 :);
                            (RankCircuits.Cash.Proof.hfalse q27 :)
                          exact Classical.byContradiction q28)) ha (by simpa)

theorem abs (h : Close a x y) (hb : 0 ≤ b) (hb' : b ≤ 1) (ha : a ≤ b/2) :
    |x-y| ≤ b*y := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := x - y
   let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q5 := RankCircuits.Cash.Proof.pre y 1 RankCircuits.Cash.Proof.eps
   have q6 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q7 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 y) q6
   let q8 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps)
   let q9 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5
   have q10 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 x) q7 (@RankCircuits.Cash.Proof.ajs ℝ q4 q8 q9)
   let q11 := RankCircuits.Cash.Proof.pre |q2| 1 RankCircuits.Cash.Proof.eps
   have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q13 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (|q2|)) q12
   let q14 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   let q15 := RankCircuits.Cash.Proof.node q14 q9
   have q16 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q9 q14) (@RankCircuits.Cash.Proof.aj ℝ q4 q15 q8)
   have q17 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q10 q13 q16
   have q19 := fun (q3 : |q2| = q2) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q17 q3
   have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
   have q24 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q21 q22 q23
   have q25 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5) q14
   have q26 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q14 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps))
   have q27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q10 q24) q13 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q25 q26)
   have q29 := fun (q20 : |q2| = -q2) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q27 q20
   have q30 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q4 q2)
   have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q5) rfl
   have q33 := RankCircuits.Cash.Proof.preL b _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q5)
   have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
   have q35 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q32 q34 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q36 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ b _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ b) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     (@RankCircuits.Cash.Proof.normAtom ℝ q4 y) q35
   have q37 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 x) q22
   have q38 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q36 q37 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q39 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q38 (Up.upper (up h) hb hb' ha)
   let q40 := RankCircuits.Cash.Proof.pre b 1 q5
   have q41 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q42 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normMul ℝ _ b y _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ b) (@RankCircuits.Cash.Proof.normAtom ℝ q4 y) q34) q41
   have q43 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
   have q44 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (|q2|)) q42 q43
   let q50 := RankCircuits.Cash.Proof.pre b 1 RankCircuits.Cash.Proof.eps
   have q51 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q52 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 b) q51
   have q53 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50)
   have q54 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q52 q53
   have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q33 rfl
   have q56 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q32 q55 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q57 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q54 (@RankCircuits.Cash.Proof.normAtom ℝ q4 y) q56
   have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q59 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6 q58 q23
   have q60 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 x) (RankCircuits.Cash.Proof.normNeg _ _ _ q57 q59) (@RankCircuits.Cash.Proof.right1 ℝ _ q9 _ q8 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q8 _)
     (@RankCircuits.Cash.Proof.aj ℝ _ q9 _))
   have q62 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q23
   have q63 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q50)
   have q64 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 b) q62 q63
   have q65 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q64 hb
   have q66 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
   let q68 := RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps
   have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q68) rfl
   have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q50) rfl
   have q71 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q68) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q50)
   have q72 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q69 q70 q71
   have q74 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q75 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
   have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q75 rfl
   have q77 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q76
   have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q50) rfl
   have q79 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 b) q77 q78
   have q80 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 b 2) q79
   have q81 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q82 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 a) q81
   have q83 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q50) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q68)
   have q84 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q80 q82 q83
   have q85 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q84 ha
   have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q68) rfl
   have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q50) rfl
   have q88 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q68) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q50)
   have q89 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q86 q87 q88
   have q90 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q85 q66 q89
   have q91 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q68 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q92 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q50 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q93 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50)
   have q94 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q91 q92 q93
   have q97 := fun (q61 : ¬a ≤ b) => have q67 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ a b _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ a) q52
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (RankCircuits.Cash.Proof.negLE _ _ _ q61) :); have q73 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q67 q66 q72 :);
     have q95 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q73 q90 q94 :); have q96 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q65 q95 q51 :);
     (RankCircuits.Cash.Proof.hfalse q96 :)
   have q98 := Up.widen (down h) (Classical.byContradiction q97)
   have q99 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q60 (Up.lower q98)
   have q102 := fun (q1 : ¬|q2| ≤ b * y) => have q45 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q44 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q46 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q39 q45
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q41 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q48 := (fun
     (q31 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q15 q8)) => have q47 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q31 q46
     (@RankCircuits.Cash.Proof.both ℝ _ q15 q8 _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q14 q9 _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q11 _ _ rfl) q21 q23) q22 q23) :); (RankCircuits.Cash.Proof.hfalse q47 :) :);
     have q49 := (Or.resolve_left (Or.imp q19 q29 (And.right (And.right q30))) q48 :); have q100 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q99 q45 (@RankCircuits.Cash.Proof.both ℝ _ q9 _ _ _ _ q8 _ (@RankCircuits.Cash.Proof.ajs ℝ _ q9 _)
     (@RankCircuits.Cash.Proof.left0 ℝ _ _ q8 _ _ q8 q41 (@RankCircuits.Cash.Proof.azl ℝ _ q8)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q8)) :); have q101 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q49 q100
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q8 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q14 _ _ q9 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q11 _ _ rfl) q6 q23) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q23) :);
     (RankCircuits.Cash.Proof.hfalse q101 :)
   exact Classical.byContradiction q102)

theorem mul (h : Close a x y) (g : Close b x' y') : Close (a+b) (x*x') (y*y') :=
  ⟨h.up.mul g.up, h.down.mul g.down⟩

theorem mul_right (h : Close a x y) (hz : 0 ≤ z) : Close a (x*z) (y*z) :=
  ⟨h.up.mul_right hz, h.down.mul_right hz⟩

theorem mul_left (h : Close a x y) (hz : 0 ≤ z) : Close a (z*x) (z*y) :=
  ⟨h.up.mul_left hz, h.down.mul_left hz⟩

theorem pow (h : Close a x y) (n : ℕ) : Close (n*a) (x^n) (y^n) :=
  ⟨h.up.pow n, h.down.pow n⟩

theorem inv (h : Close a x y) : Close a x⁻¹ y⁻¹ := by
  rcases h.up.left.eq_or_lt with hx | hx
  · have hy : 0 = y :=
      h.down.left.antisymm (by simpa [←hx] using h.down.bound)
    rw [←hx, ←hy, inv_zero]
    exact ⟨⟨le_rfl, by simp⟩, ⟨le_rfl, by simp⟩⟩
  exact ⟨h.down.inv (h.up.pos hx), h.up.inv hx⟩

theorem div (h : Close a x y) (g : Close b x' y') : Close (a+b) (x/x') (y/y') := by
  simpa only [div_eq_mul_inv] using h.mul g.inv

theorem sum {ι : Type*} {s : Finset ι} {f g : ι → ℝ} (h : ∀ i ∈ s, Close a (f i) (g i)) :
    Close a (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  ⟨.sum fun i hi => (h i hi).up, .sum fun i hi => (h i hi).down⟩

end Close
end OAI.NumberTheory.EllipticRank.Housing
