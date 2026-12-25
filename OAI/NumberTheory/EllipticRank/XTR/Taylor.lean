-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Leaf.Normal
import OAI.NumberTheory.RankCircuits.Cash
import OAI.Algebra.Order.MultiplicationBounds

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.Normal
open ProbabilityTheory MeasureTheory

local notation "ν" => gaussianReal 0 1

def curve (s x : ℝ) := (ν).real (Set.Ici (-x/s))

theorem curve_bounds (s x) : 0 ≤ curve s x ∧ curve s x ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

theorem curve_mono {s} (hs : 0 < s) : Monotone (curve s) :=
  fun _ _ h => measureReal_mono (Set.Ici_subset_Ici.mpr
    (div_le_div_of_nonneg_right (neg_le_neg h) hs.le))

private theorem density : ν ≤ volume := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
  refine le_trans (b := volume.withDensity 1) (withDensity_mono ?_) (by simp)
  refine Filter.Eventually.of_forall fun x => ?_
  change ENNReal.ofReal _ ≤ 1
  rw [ENNReal.ofReal_le_one, gaussianPDFReal]
  simp
  apply OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (by (set_option backward.isDefEq.respectTransparency false in
                                                                  let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                  have q4 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (√(2)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (√(2))) q4
                                                                  have q6 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (√(2)) 1 Cash.Proof.eps))
                                                                  have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q5 q6
                                                                  have q9 := fun (q2 : √(2) = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q7 q2
                                                                  have q11 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (√(2))) (@Cash.Proof.normAtom ℝ q3 (√(2))) (@Cash.Proof.normAtom ℝ q3 ((√(2))⁻¹))
                                                                  have q12 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (√(2))⁻¹ 1 Cash.Proof.eps)
                                                                  have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (√(2)) _ _ _ 1 q12) rfl
                                                                  have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (√(2))) q11 q13
                                                                  have q15 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (√(2)) 1 (Cash.Proof.pre (√(2))⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q14 q15) (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q18 := fun (q10 : √(2) * (√(2))⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q16 q10
                                                                  have q19 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 (√(2))))
                                                                  have q22 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                  have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q22
                                                                  have q24 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                                                  have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q23 q24
                                                                  have q27 := fun (q21 : @LE.le ℝ _ 2 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 q21
                                                                  have q30 := fun (q28 : 0 < √(2)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (√(2)))
                                                                    (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q28
                                                                  have q31 := And.right (And.right (And.right (Cash.Rules.realSqrt 2)))
                                                                  have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                  have q34 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q33
                                                                  have q35 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                  have q37 := fun (q32 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.ge (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } Cash.Proof.eps)) =>
                                                                    have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q32 q34 q35 :); (Cash.Proof.hfalse q36 :)
                                                                  have q38 := Or.resolve_left (Or.imp q27 q30 (And.right q31)) q37
                                                                  have q39 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (√(2)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q41 := fun (q20 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (√(2)) 1 Cash.Proof.eps))) => Cash.Proof.hfalse
                                                                    (Cash.Proof.hadd _ _ _ _ _ q20 q38 q39)
                                                                  have q42 := Or.resolve_left (Or.imp q9 q18 (And.right (And.right q19))) q41
                                                                  have q43 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (√Real.pi)⁻¹ 1 Cash.Proof.eps)
                                                                  have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
                                                                  have q45 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (√(2)) 1 (Cash.Proof.pre (√(2))⁻¹ 1 Cash.Proof.eps))
                                                                  have q46 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR ((√Real.pi)⁻¹) _ _ _ 1 q45) (@Eq.refl Bool true)
                                                                  have q47 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (√Real.pi)⁻¹ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (√Real.pi)⁻¹ 1
                                                                    (Cash.Proof.pre (√(2)) 1 (Cash.Proof.pre (√(2))⁻¹ 1 Cash.Proof.eps))))
                                                                  have q48 := Cash.Proof.heqMul _ _ _ q42 (Cash.Proof.mulL _ _ _ _ _ _ q44 q46 q47)
                                                                  have q50 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre Real.pi 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 Real.pi) q50
                                                                  have q52 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre Real.pi 1 Cash.Proof.eps))
                                                                  have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q51 q52
                                                                  have q55 := fun (q49 : Real.pi < 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q53 q49
                                                                  have q57 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (√Real.pi) 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q58 := Cash.Proof.preB √Real.pi _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                                  have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
                                                                  have q60 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ _ _ (@Cash.Proof.normAtom ℝ _ _)) q59
                                                                  have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 Real.pi) (Cash.Proof.normNeg _ _ _ q60 q57) (@Cash.Proof.ajs ℝ _ _ _)
                                                                  have q63 := fun (q56 : √Real.pi ^ 2 = Real.pi) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q61 q56
                                                                  have q64 := And.right (And.right (Cash.Rules.realSqrt Real.pi))
                                                                  have q66 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre Real.pi 1 Cash.Proof.eps))
                                                                  have q67 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 Real.pi) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                    (@Cash.Proof.normNat ℝ q3 2) q22) (@Cash.Proof.ajs ℝ _ _ _)) Real.two_le_pi
                                                                  have q68 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q34 q67 (Cash.Proof.right0 _ _ _ _ _ q22 q66)
                                                                  have q69 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre Real.pi 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q71 := fun (q65 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre Real.pi 1 Cash.Proof.eps))) =>
                                                                    have q70 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q65 q68 q69 :); (Cash.Proof.hfalse q70 :)
                                                                  have q72 := Or.resolve_left (Or.imp q55 q63 (And.left q64)) q71
                                                                  have q73 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (√Real.pi) 2 Cash.Proof.eps)
                                                                  have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q73 rfl
                                                                  have q75 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre Real.pi 1 Cash.Proof.eps)
                                                                  have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q75 rfl
                                                                  have q77 := Cash.Proof.mulL _ _ _ _ _ _ q74 q76 (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL √Real.pi _ _ _ 2 q43) rfl
                                                                  have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR ((√Real.pi)⁻¹) _ _ _ 1 q75) rfl
                                                                  have q80 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (√Real.pi) 2 (Cash.Proof.pre (√Real.pi)⁻¹ 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                    (Cash.Proof.pre (√Real.pi)⁻¹ 1 (Cash.Proof.pre Real.pi 1 Cash.Proof.eps)))
                                                                  have q81 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q72 q77) (Cash.Proof.mulL _ _ _ _ _ _ q78 q79 q80)
                                                                  have q82 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (√Real.pi) 2 (Cash.Proof.pre (√Real.pi)⁻¹ 1 Cash.Proof.eps))
                                                                  have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q82 (@Eq.refl Bool true)
                                                                  have q84 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (√Real.pi)⁻¹ 1 (Cash.Proof.pre Real.pi 1 Cash.Proof.eps))
                                                                  have q85 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q84 (@Eq.refl Bool true)
                                                                  have q86 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (√Real.pi) 2 (Cash.Proof.pre (√Real.pi)⁻¹ 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 2, 0⟩
                                                                    (Cash.Proof.pre (√Real.pi)⁻¹ 1 (Cash.Proof.pre Real.pi 1 Cash.Proof.eps)))
                                                                  have q87 := Cash.Proof.heqMul _ _ _ q81 (Cash.Proof.mulL _ _ _ _ _ _ q83 q85 q86)
                                                                  have q90 := fun (q88 : Real.pi ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q53 q88
                                                                  have q93 := fun (q91 : 0 < √Real.pi) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                                                                    (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q91
                                                                  have q96 := fun (q94 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre Real.pi 1 Cash.Proof.eps))) =>
                                                                    have q95 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q94 q68 q69 :); (Cash.Proof.hfalse q95 :)
                                                                  have q97 := Or.resolve_left (Or.imp q90 q93 (And.right (And.right q64))) q96
                                                                  have q98 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q99 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q98
                                                                  have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL ((√Real.pi)⁻¹) _ _ _ 1 q12) rfl
                                                                  have q101 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ((√Real.pi)⁻¹)) (@Cash.Proof.normAtom ℝ q3 ((√(2))⁻¹)) q100
                                                                  have q102 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (√Real.pi)⁻¹ 1 (Cash.Proof.pre (√(2))⁻¹ 1 Cash.Proof.eps))) (Cash.Proof.leaf
                                                                    ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                  have q104 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (√Real.pi) 1 Cash.Proof.eps)
                                                                  have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q104 rfl
                                                                  have q106 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (√Real.pi)⁻¹ 1 (Cash.Proof.pre (√(2))⁻¹ 1 Cash.Proof.eps))
                                                                  have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL √Real.pi _ _ _ 1 q106) (@Eq.refl Bool true)
                                                                  have q108 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (√Real.pi) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (√Real.pi) 1
                                                                    (Cash.Proof.pre (√Real.pi)⁻¹ 1 (Cash.Proof.pre (√(2))⁻¹ 1 Cash.Proof.eps))))
                                                                  have q110 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q104 rfl
                                                                  have q111 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (√Real.pi) 1 (Cash.Proof.pre (√Real.pi)⁻¹ 1 (Cash.Proof.pre (√(2))⁻¹ 1 Cash.Proof.eps)))
                                                                  have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q111 (@Eq.refl Bool true)
                                                                  have q113 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (√Real.pi) 1 (Cash.Proof.pre (√Real.pi)⁻¹ 1 (Cash.Proof.pre (√(2))⁻¹ 1 Cash.Proof.eps))))
                                                                    (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (√Real.pi) 1 Cash.Proof.eps))
                                                                  have q116 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (√(2)) 1 Cash.Proof.eps)
                                                                  have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q116 rfl
                                                                  have q118 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (√(2))⁻¹ 1 Cash.Proof.eps)
                                                                  have q119 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB (√(2)) _ _ _ 1 1 q118) rfl
                                                                  have q120 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (√(2)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (√(2)) 2 (Cash.Proof.pre
                                                                    (√(2))⁻¹ 1 Cash.Proof.eps)))
                                                                  have q121 := Cash.Proof.heqMul _ _ _ q42 (Cash.Proof.mulL _ _ _ _ _ _ q117 q119 q120)
                                                                  have q125 := fun (q123 : 0 < (√Real.pi)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _
                                                                    (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q3 ((√Real.pi)⁻¹))) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3)
                                                                    (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q123
                                                                  have q127 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (√Real.pi) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q128 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 √Real.pi) q127
                                                                  have q129 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (√Real.pi) 1 Cash.Proof.eps))
                                                                  have q130 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q128 q129
                                                                  have q132 := fun (q126 : √Real.pi ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q130 q126
                                                                  have q133 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 √Real.pi))
                                                                  have q136 := fun (q134 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (√Real.pi) 1 Cash.Proof.eps))) => Cash.Proof.hfalse
                                                                    (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q134 q97 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)))
                                                                  have q137 := Or.resolve_right (Or.imp q125 q132 (And.left q133)) q136
                                                                  have q138 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (√Real.pi)⁻¹ 1 Cash.Proof.eps)
                                                                  have q139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) q138 rfl
                                                                  have q140 := Cash.Proof.hmul _ _ _ _ _ q137 (@Cash.Proof.hpos ℝ q3 (⟨3, 0, 0⟩) rfl) q139
                                                                  have q142 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (√(2)) 1 Cash.Proof.eps)
                                                                  have q143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q142 rfl
                                                                  have q144 := Cash.Proof.preR ((√Real.pi)⁻¹) _ _ _ 1 (Cash.Proof.preL (√(2)) _ _ _ 1 q12)
                                                                  have q145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q144 (@Eq.refl Bool true)
                                                                  have q146 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (√(2)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (√Real.pi)⁻¹ 1
                                                                    (Cash.Proof.pre (√(2)) 1 (Cash.Proof.pre (√(2))⁻¹ 1 Cash.Proof.eps))))
                                                                  have q148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q138 rfl
                                                                  have q149 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre Real.pi 1 Cash.Proof.eps)
                                                                  have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (Cash.Proof.preL ((√Real.pi)⁻¹) _ _ _ 1 q149) rfl
                                                                  have q151 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (√Real.pi)⁻¹ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (√Real.pi)⁻¹ 1
                                                                    (Cash.Proof.pre Real.pi 1 Cash.Proof.eps)))
                                                                  have q152 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                  have q153 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q75 rfl
                                                                  have q154 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre Real.pi 1 Cash.Proof.eps))
                                                                  have q155 := Cash.Proof.hmul _ _ _ _ _ q67 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q152 q153 q154)
                                                                  have q156 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ q137 q155 (Cash.Proof.mulR _ _ _ _ _ _ q148 q150 q151)
                                                                  have q157 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) q138 rfl
                                                                  have q158 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) q84 rfl
                                                                  have q159 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (√Real.pi)⁻¹ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (√Real.pi)⁻¹ 1
                                                                    (Cash.Proof.pre Real.pi 1 Cash.Proof.eps)))
                                                                  have q160 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q156 (@Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q157 q158 q159)
                                                                  have q164 := fun (q162 : √Real.pi = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q130 q162
                                                                  have q166 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q3 √Real.pi) (@Cash.Proof.normAtom ℝ q3 √Real.pi) (@Cash.Proof.normAtom ℝ q3 ((√Real.pi)⁻¹))
                                                                  have q167 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL √Real.pi _ _ _ 1 q43) rfl
                                                                  have q168 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 √Real.pi) q166 q167
                                                                  have q169 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (√Real.pi) 1 (Cash.Proof.pre (√Real.pi)⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q170 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q168 q169) (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q172 := fun (q165 : √Real.pi * (√Real.pi)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q170 q165
                                                                  have q175 := fun (q173 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (√Real.pi) 1 Cash.Proof.eps))) => Cash.Proof.hfalse
                                                                    (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q173 q97 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)))
                                                                  have q176 := Or.resolve_left (Or.imp q164 q172 (And.right (And.right q133))) q175
                                                                  have q177 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (√Real.pi) 1 Cash.Proof.eps)
                                                                  have q178 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q177 rfl
                                                                  have q179 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB √Real.pi _ _ _ 1 1 q138) rfl
                                                                  have q180 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (√Real.pi) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (√Real.pi) 2
                                                                    (Cash.Proof.pre (√Real.pi)⁻¹ 1 Cash.Proof.eps)))
                                                                  have q181 := Cash.Proof.heqMul _ _ _ q176 (Cash.Proof.mulL _ _ _ _ _ _ q178 q179 q180)
                                                                  have q182 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q104 rfl
                                                                  have q183 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q82 rfl
                                                                  have q184 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (√Real.pi) 2 (Cash.Proof.pre (√Real.pi)⁻¹ 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨2, 0, 0⟩
                                                                    (Cash.Proof.pre (√Real.pi) 1 Cash.Proof.eps))
                                                                  have q185 := Cash.Proof.heqMul _ _ _ q181 (Cash.Proof.mulL _ _ _ _ _ _ q183 q182 q184)
                                                                  have q186 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                                                                  have q187 := Cash.Proof.preL √Real.pi _ _ _ 1 (Cash.Proof.preL ((√Real.pi)⁻¹) _ _ _ 1 q12)
                                                                  have q188 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q187 (@Eq.refl Bool true)
                                                                  have q189 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (√(2))⁻¹ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (√Real.pi) 1
                                                                    (Cash.Proof.pre (√Real.pi)⁻¹ 1 (Cash.Proof.pre (√(2))⁻¹ 1 Cash.Proof.eps))))
                                                                  have q190 := Cash.Proof.heqMul _ _ _ q176 (Cash.Proof.mulL _ _ _ _ _ _ q186 q188 q189)
                                                                  have q191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q118 rfl
                                                                  have q192 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q111 rfl
                                                                  have q193 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (√Real.pi) 1 (Cash.Proof.pre (√Real.pi)⁻¹ 1 (Cash.Proof.pre (√(2))⁻¹ 1 Cash.Proof.eps))))
                                                                    (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (√(2))⁻¹ 1 Cash.Proof.eps))
                                                                  have q194 := Cash.Proof.heqMul _ _ _ q190 (Cash.Proof.mulL _ _ _ _ _ _ q192 q191 q193)
                                                                  have q195 := Cash.Proof.hadd _ _ _ _ _ q185 q194 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                  have q198 := fun (q196 : @LT.lt ℝ _ 2 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 q196
                                                                  have q200 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (√(2)) 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q201 := Cash.Proof.preB (√(2)) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                                  have q202 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q201 rfl
                                                                  have q203 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ _ _ (@Cash.Proof.normAtom ℝ q3 (√(2)))) q202
                                                                  have q204 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (Cash.Proof.normNeg _ _ _ q203 q200) (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q206 := fun (q199 : √(2) ^ 2 = 2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q204 q199
                                                                  have q207 := And.left (And.right (And.right (Cash.Rules.realSqrt 2)))
                                                                  have q210 := fun (q208 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } Cash.Proof.eps)) =>
                                                                    have q209 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q208 q34 q35 :); (Cash.Proof.hfalse q209 :)
                                                                  have q211 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                  have q212 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (√(2)) 2 Cash.Proof.eps)
                                                                  have q213 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q212 rfl
                                                                  have q214 := Cash.Proof.mulL _ _ _ _ _ _ q211 q213 (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q215 := Cash.Proof.heqMul _ _ _ (Or.resolve_left (Or.imp q198 q206 q207) q210) q214
                                                                  have q216 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (Cash.Proof.preL (√(2)) _ _ _ 2 q12) rfl
                                                                  have q217 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (√(2))⁻¹ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (√(2)) 2 (Cash.Proof.pre
                                                                    (√(2))⁻¹ 1 Cash.Proof.eps)))
                                                                  have q218 := Cash.Proof.heqMul _ _ _ q215 (Cash.Proof.mulL _ _ _ _ _ _ q186 q216 q217)
                                                                  have q219 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q118 rfl
                                                                  have q220 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (√(2)) 2 (Cash.Proof.pre (√(2))⁻¹ 1 Cash.Proof.eps))
                                                                  have q221 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) q220 (@Eq.refl Bool true)
                                                                  have q222 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (√(2))⁻¹ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (√(2)) 2 (Cash.Proof.pre
                                                                    (√(2))⁻¹ 1 Cash.Proof.eps)))
                                                                  have q223 := Cash.Proof.heqMul _ _ _ q218 (Cash.Proof.mulL _ _ _ _ _ _ q219 q221 q222)
                                                                  have q224 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (√(2))⁻¹ 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                  have q225 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (√Real.pi) 1 Cash.Proof.eps))
                                                                  have q226 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (√Real.pi) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (√(2)) 2 (Cash.Proof.pre
                                                                    (√(2))⁻¹ 1 Cash.Proof.eps)))
                                                                  have q227 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q224 q225) q226
                                                                  have q228 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (√Real.pi) 2 (Cash.Proof.pre (√Real.pi)⁻¹ 1 Cash.Proof.eps))) (Cash.Proof.leaf
                                                                    ⟨0, 2, 0⟩ (Cash.Proof.pre (√Real.pi) 1 (Cash.Proof.pre (√Real.pi)⁻¹ 1 (Cash.Proof.pre (√(2))⁻¹ 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩
                                                                    (Cash.Proof.pre (√Real.pi) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (√(2)) 2 (Cash.Proof.pre (√(2))⁻¹ 1 Cash.Proof.eps))))
                                                                  have q229 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q195 q223 (Cash.Proof.left1 _ _ _ _ _ q227 q228)
                                                                  have q231 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre (√Real.pi)⁻¹ 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q232 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (√Real.pi) 2 (Cash.Proof.pre (√Real.pi)⁻¹ 1 Cash.Proof.eps)) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                  have q233 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (√Real.pi) 1 (Cash.Proof.pre (√Real.pi)⁻¹ 1 (Cash.Proof.pre (√(2))⁻¹ 1 Cash.Proof.eps))) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                  have q234 := Cash.Proof.both _ _ _ _ _ _ _ q232 q233 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                  have q235 := Cash.Proof.both _ _ _ _ _ _ _ q234 q4 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                  have q236 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (√Real.pi)⁻¹ 1 Cash.Proof.eps))
                                                                  have q237 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (√Real.pi)⁻¹ 1 (Cash.Proof.pre Real.pi 1 Cash.Proof.eps)) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                  have q238 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (√Real.pi)⁻¹ 1 (Cash.Proof.pre (√(2)) 1 (Cash.Proof.pre (√(2))⁻¹ 1 Cash.Proof.eps))))
                                                                  have q239 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (√Real.pi) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                  have q240 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (√(2)) 2 (Cash.Proof.pre (√(2))⁻¹ 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q241 := Cash.Proof.both _ _ _ _ _ _ _ q239 q240 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                  have q242 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q237 q238) q241 q238
                                                                  have q243 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (√Real.pi)⁻¹ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (√Real.pi)⁻¹ 1
                                                                    (Cash.Proof.pre (√(2)) 1 (Cash.Proof.pre (√(2))⁻¹ 1 Cash.Proof.eps))))
                                                                  have q244 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q235 q231 q236) q242 q243
                                                                  have q247 := fun (q1 : ¬(√Real.pi)⁻¹ * (√(2))⁻¹ ≤ 1) => have q103 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q101 q99 q102)
                                                                    (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q109 := (Cash.Proof.hmul _ _ _ _ _ q97 q103 (Cash.Proof.mulR _ _ _ _ _ _ q105 q107 q108) :);
                                                                    have q114 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q109 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q112 q110 q113) :);
                                                                    have q115 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q87 q114 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)
                                                                    (@Cash.Proof.aj ℝ _ _ _)) :); have q122 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q115 q121 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                                    (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                                    have q141 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q122 q140 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                                    have q147 := (Cash.Proof.hmul _ _ _ _ _ q38 q103 (Cash.Proof.mulR _ _ _ _ _ _ q143 q145 q146) :);
                                                                    have q161 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q147 q160 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)
                                                                    (@Cash.Proof.aj ℝ _ _ _)) :); have q230 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q161 q229 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                                    have q245 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q141 q230 q244 :); have q246 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q48 q245
                                                                    (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                                                    (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q246 :)
                                                                  exact Classical.byContradiction q247)) (by positivity)
  rw [Real.exp_le_one_iff]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q3 := Cash.Proof.preB x _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
   have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q3 rfl
   have q5 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q2 x)
   have q6 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q7 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q5 q4) q6
   have q8 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
   have q9 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q2 2) q8
   have q10 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre x 2 Cash.Proof.eps)
   have q11 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q10 rfl
   have q12 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (-x ^ 2) 2) (Cash.Proof.normMul _ _ _ _ _ q7 q9 q11)
   have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q14 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre x 2 Cash.Proof.eps))
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) q10 rfl
   have q19 := fun (q1 : ¬-x ^ 2 / 2 ≤ 0) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q12 q13 q14) (Cash.Proof.negLE _ _ _ q1) :); have q17 := (Cash.Proof.hmul _ _ _ _ _ q15
     (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q16 :); have q18 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hsq _ _ q4) q17 q6 :); (Cash.Proof.hfalse q18 :)
   exact Classical.byContradiction q19)

private theorem strip {a b : ℝ} (h : a ≤ b) :
    (ν).real (Set.Icc a b) ≤ min 1 (b - a) := by
  apply le_min measureReal_le_one
  rw [← Real.volume_real_Icc_of_le h]
  exact ENNReal.toReal_mono (by simp) (density _)

set_option maxHeartbeats 4000000 in
/-- Integrate hinge-square expansion; crossing-zero strip has probability
at most length in standard normal coordinates. -/
theorem taylor {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    |tail s (x+y)^2 - tail s x^2 - (2*y)*owe s x - curve s x * y^2|
      ≤ min 1 (2*|y|/s) * y^2 := by
  have i := (hinge_mem s (x+y)).integrable_sq
  have j := (hinge_mem s x).integrable_sq
  have k := (hinge_integrable s x).const_mul (2*y)
  have l := (integrable_const (μ:=ν) (y^2)).indicator (measurableSet_Ici (a:= -x/s))
  rw [tail_sq,tail_sq,owe,curve,← integral_const_mul,← smul_eq_mul _ (y^2),
    ← integral_indicator_const _ measurableSet_Ici,
    ← integral_sub i j,← integral_sub _ k,← integral_sub _ l]
  swap; exact (i.sub j).sub k
  swap; exact i.sub j
  apply abs_integral_le_integral_abs.trans
  have st := strip (a := (-x-|y|)/s) (b := (-x+|y|)/s)
    (div_le_div_of_nonneg_right (by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                     have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                     let q4 := Cash.Proof.pre |y| 1 Cash.Proof.eps
                                     have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                     have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|y|)) q3 q5
                                     have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (And.left (@Cash.Rules.abs_rule ℝ q2 y))
                                     have q8 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q10 := Cash.Proof.both _ _ _ _ _ _ _ q8 q9 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                     have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ x _ _ (@Cash.Proof.normAtom ℝ _ x) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.normAtom ℝ q2 (|y|))
                                       (@Cash.Proof.ajs ℝ _ _ _)) q10
                                     have q12 := @Cash.Proof.aLeaf ℝ q2 q4 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                     have q13 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 2, 0⟩ q4)
                                     have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ x _ _ (@Cash.Proof.normAtom ℝ _ x) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.normNeg ℝ _ _ _ _
                                       (@Cash.Proof.normAtom ℝ q2 (|y|)) (@Cash.Proof.cLeaf ℝ _ q4 _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q11 (Cash.Proof.both _ _ _ _ _ _ _ q12 q9 q13)
                                     have q16 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q4) rfl
                                     have q19 := fun (q1 : ¬-x - |y| ≤ -x + |y|) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 (Cash.Proof.negLE _ _ _ q1) :); have q17 := (Cash.Proof.hmul _ _ _ _ _ q15
                                       (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) q16 :); have q18 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q17 q8 :); (Cash.Proof.hfalse q18 :)
                                     exact Classical.byContradiction q19)) hs.le)
  rw [show (-x+|y|)/s - (-x-|y|)/s = 2*|y|/s by ring] at st
  apply le_trans _ (mul_le_mul_of_nonneg_right st (sq_nonneg y))
  rw [← smul_eq_mul _ (y^2),← integral_indicator_const _ measurableSet_Icc]
  apply integral_mono (((i.sub j).sub k).sub l).abs ((integrable_const _).indicator measurableSet_Icc)
  intro z
  simp [Set.indicator, div_le_iff₀ hs, le_div_iff₀ hs]
  rw [mul_comm z s,← add_assoc]
  simp only [show -x ≤ s*z ↔ 0 ≤ s*z + x by constructor <;> intro <;> (first
                                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                                          rename_i qi1
                                                                          let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                          have q3 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre z 1 Cash.Proof.eps)
                                                                          have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL s _ _ _ 1 q3) rfl
                                                                          have q5 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 s) (@Cash.Proof.normAtom ℝ q2 z) q4
                                                                          have q6 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q6
                                                                          have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have q9 := Cash.Proof.normSub _ _ _ _ _ q5 (Cash.Proof.normNeg _ _ _ q7 q8) (@Cash.Proof.ajs ℝ _ _ _)
                                                                          have q10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 qi1
                                                                          have q11 := Cash.Proof.normAdd _ _ _ _ _ q5 (@Cash.Proof.normAtom ℝ q2 x) (@Cash.Proof.ajs ℝ _ _ _)
                                                                          have q12 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre s 1 (Cash.Proof.pre z 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q13 := Cash.Proof.both _ _ _ _ _ _ _ q6 q12 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                          have q14 := @Cash.Proof.azl ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s 1
                                                                            (Cash.Proof.pre z 1 Cash.Proof.eps))))
                                                                          have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q11 q13) q14
                                                                          have q18 := fun (q1 : ¬0 ≤ s * z + x) => have q16 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q15 (Cash.Proof.negLE _ _ _ q1) :);
                                                                            (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q10 q16 q13) :)
                                                                          exact Classical.byContradiction q18)
                                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                                          rename_i qi1
                                                                          let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                          have q3 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre z 1 Cash.Proof.eps)
                                                                          have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL s _ _ _ 1 q3) rfl
                                                                          have q5 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 s) (@Cash.Proof.normAtom ℝ q2 z) q4
                                                                          have q6 := Cash.Proof.normAdd _ _ _ _ _ q5 (@Cash.Proof.normAtom ℝ q2 x) (@Cash.Proof.ajs ℝ _ _ _)
                                                                          have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                          have q8 := Cash.Proof.normSub _ _ _ _ _ q6 q7 (@Cash.Proof.azr ℝ _ _)
                                                                          have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 qi1
                                                                          have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q10
                                                                          have q12 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre s 1 (Cash.Proof.pre z 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q13 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s 1
                                                                            (Cash.Proof.pre z 1 Cash.Proof.eps)))
                                                                          have q14 := Cash.Proof.normSub _ _ _ _ _ q11 (Cash.Proof.normNeg _ _ _ q5 q12) q13
                                                                          have q17 := fun (q1 : ¬-x ≤ s * z) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 (Cash.Proof.negLE _ _ _ q1) :);
                                                                            have q16 := (Cash.Proof.hadd _ _ _ _ _ q9 q15 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q10 q12 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q16 :)
                                                                          exact Classical.byContradiction q17)),
    show -x ≤ s*z + |y| ↔ -|y| ≤ s*z+x by constructor <;> intro <;> (first
                                                                     | (set_option backward.isDefEq.respectTransparency false in
                                                                        rename_i qi1
                                                                        let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                        have q3 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre z 1 Cash.Proof.eps)
                                                                        have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL s _ _ _ 1 q3) rfl
                                                                        have q5 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 s) (@Cash.Proof.normAtom ℝ q2 z) q4
                                                                        have q6 := Cash.Proof.normAdd _ _ _ _ _ q5 (@Cash.Proof.normAtom ℝ q2 (|y|)) (@Cash.Proof.aj ℝ _ _ _)
                                                                        have q7 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                        have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q7
                                                                        have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                        have q10 := Cash.Proof.normSub _ _ _ _ _ q6 (Cash.Proof.normNeg _ _ _ q8 q9) (@Cash.Proof.ajs ℝ _ _ _)
                                                                        have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 qi1
                                                                        have q12 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |y| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                        have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (|y|)) q12
                                                                        have q14 := Cash.Proof.normAdd _ _ _ _ _ q5 (@Cash.Proof.normAtom ℝ q2 x) (@Cash.Proof.ajs ℝ _ _ _)
                                                                        have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre s 1 (Cash.Proof.pre z 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                        have q16 := Cash.Proof.both _ _ _ _ _ _ _ q7 q15 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                        have q17 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s 1
                                                                          (Cash.Proof.pre z 1 Cash.Proof.eps)))
                                                                        have q18 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s 1
                                                                          (Cash.Proof.pre z 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps)))
                                                                        have q19 := Cash.Proof.normSub _ _ _ _ _ q13 (Cash.Proof.normNeg _ _ _ q14 q16) (Cash.Proof.right1 _ _ _ _ _ q17 q18)
                                                                        have q22 := fun (q1 : ¬-|y| ≤ s * z + x) => have q20 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19 (Cash.Proof.negLE _ _ _ q1) :);
                                                                          have q21 := (Cash.Proof.hadd _ _ _ _ _ q11 q20 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q7 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q15 q12 (@Cash.Proof.azl ℝ q2 Cash.Proof.z))
                                                                          (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q21 :)
                                                                        exact Classical.byContradiction q22)
                                                                     | (set_option backward.isDefEq.respectTransparency false in
                                                                        rename_i qi1
                                                                        let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                        have q3 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre z 1 Cash.Proof.eps)
                                                                        have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL s _ _ _ 1 q3) rfl
                                                                        have q5 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 s) (@Cash.Proof.normAtom ℝ q2 z) q4
                                                                        have q6 := Cash.Proof.normAdd _ _ _ _ _ q5 (@Cash.Proof.normAtom ℝ q2 x) (@Cash.Proof.aj ℝ _ _ _)
                                                                        have q7 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |y| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                        have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (|y|)) q7
                                                                        have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |y| 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                        have q10 := Cash.Proof.normSub _ _ _ _ _ q6 (Cash.Proof.normNeg _ _ _ q8 q9) (@Cash.Proof.ajs ℝ _ _ _)
                                                                        have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 qi1
                                                                        have q12 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                        have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q12
                                                                        have q14 := Cash.Proof.normAdd _ _ _ _ _ q5 (@Cash.Proof.normAtom ℝ q2 (|y|)) (@Cash.Proof.ajs ℝ _ _ _)
                                                                        have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre s 1 (Cash.Proof.pre z 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                        have q16 := Cash.Proof.both _ _ _ _ _ _ _ q7 q15 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                        have q17 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s 1
                                                                          (Cash.Proof.pre z 1 Cash.Proof.eps)))
                                                                        have q18 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s 1
                                                                          (Cash.Proof.pre z 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)))
                                                                        have q19 := Cash.Proof.normSub _ _ _ _ _ q13 (Cash.Proof.normNeg _ _ _ q14 q16) (Cash.Proof.right1 _ _ _ _ _ q17 q18)
                                                                        have q22 := fun (q1 : ¬-x ≤ s * z + |y|) => have q20 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19 (Cash.Proof.negLE _ _ _ q1) :);
                                                                          have q21 := (Cash.Proof.hadd _ _ _ _ _ q11 q20 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q7 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q15 q12 (@Cash.Proof.azl ℝ q2 Cash.Proof.z))
                                                                          (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q21 :)
                                                                        exact Classical.byContradiction q22)), add_comm x (s*z), max_def]
  generalize s*z+x = a
  simp only [← abs_le]
  split_ifs <;> (first
                 | (set_option backward.isDefEq.respectTransparency false in
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q3 := 0 ^ 2 - 0 ^ 2 - 2 * y * 0 - y ^ 2
                    let q4 := |q3|
                    let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    have q6 := Cash.Proof.preB y _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                    have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
                    have q8 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q5 y)
                    let q9 := Cash.Proof.pre y 2 Cash.Proof.eps
                    have q10 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q11 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q8 q7) q10
                    have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q11 (@Cash.Proof.aj ℝ _ _ _)
                    have q14 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
                    let q15 := Cash.Proof.pre q4 1 Cash.Proof.eps
                    have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q15) (@Eq.refl Bool true)
                    let q17 := Cash.Proof.leaf ⟨1, 0, 1⟩ q15
                    let q18 := Cash.Proof.leaf ⟨0, 1, 1⟩ q9
                    have q19 := Cash.Proof.mulL _ _ _ _ _ _ q16 q14 (@Cash.Proof.aj ℝ q5 q17 q18)
                    let q22 := |q3|
                    have q23 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normZero ℝ q5)
                    have q24 := Cash.Proof.powDouble _ _ _ _ q23 (@Cash.Proof.mzl ℝ q5 Cash.Proof.z)
                    have q25 := Cash.Proof.normNeg _ _ _ q24 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                    have q26 := Cash.Proof.normSub _ _ _ _ _ q24 q25 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                    have q27 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre y 1 Cash.Proof.eps)
                    have q28 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q27 rfl
                    have q29 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 y) q28
                    have q30 := @Cash.Proof.mzr ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                    have q31 := Cash.Proof.normMul _ _ _ _ _ q29 (@Cash.Proof.normZero ℝ q5) q30
                    have q32 := Cash.Proof.normNeg _ _ _ q31 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                    have q33 := Cash.Proof.normSub _ _ _ _ _ q26 q32 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                    have q34 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q8 q7) q10
                    let q35 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                    have q36 := Cash.Proof.normSub _ _ _ _ _ q33 q34 (@Cash.Proof.azl ℝ q5 q35)
                    have q37 := @Cash.Proof.cLeaf ℝ q5 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
                    have q39 := @Cash.Proof.normNeg ℝ _ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) q38 (@Cash.Proof.normAtom ℝ q5 q4) q37
                    have q40 := Cash.Proof.normSub _ _ _ _ _ q36 q39 (@Cash.Proof.ajs ℝ q5 q35 q38)
                    have q42 := fun (q21 : q22 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q40 q21
                    have q44 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q45 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) q38
                    have q46 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q36 q44) q39 q45
                    have q48 := fun (q43 : q22 = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q46 q43
                    have q49 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 q3))
                    have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q15) rfl
                    let q55 := Cash.Proof.leaf ⟨0, 1, 1⟩ q15
                    have q56 := Cash.Proof.mulL _ _ _ _ _ _ q54 q14 (@Cash.Proof.aj ℝ q5 q55 q18)
                    have q57 := @Cash.Proof.cLeaf ℝ q5 q15 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                    have q58 := @Cash.Proof.aLeaf ℝ q5 q9 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
                    have q59 := @Cash.Proof.both ℝ _ q17 q18 q55 q18 Cash.Proof.z q35 q35 q57 q58 (@Cash.Proof.azl ℝ q5 q35)
                    have q62 := fun (q1 : ¬q4 ≤ y ^ 2) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :); have q20 := (Cash.Proof.hmul _ _ _ _ _ q13 (@Cash.Proof.hpos ℝ q5
                      (⟨1, 0, 1⟩) rfl) q19 :); have q52 := (fun (q50 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q38 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9))) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q50 q13
                      (@Cash.Proof.both ℝ _ q38 _ _ q35 _ _ _ (@Cash.Proof.cLeaf ℝ _ q15 _ _ (@Eq.refl Bool true)) q10 (@Cash.Proof.azl ℝ q5 Cash.Proof.z))) :); have q53 := (Or.resolve_right (Or.imp q42 q48 (And.right q49)) q52 :);
                      have q60 := (@Cash.Proof.hadd ℝ _ Cash.Proof.Kind.gt Cash.Proof.Kind.eq (Cash.Proof.node q17 q18) (Cash.Proof.node q55 q18) q35 q20 (Cash.Proof.heqMul _ _ _ q53 q56) q59 :);
                      have q61 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hsq _ _ q7) q60 q10 :); (Cash.Proof.hfalse q61 :)
                    exact Classical.byContradiction q62)
                 | (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 qi2 qi3
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    let q5 := Cash.Proof.pre |a| 1 Cash.Proof.eps
                    have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|a|)) q6
                    let q8 := Cash.Proof.pre a 1 Cash.Proof.eps
                    let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                    have q10 := @Cash.Proof.ajs ℝ q4 q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                    have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q7 q10
                    have q13 := fun (q3 : |a| = a) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q11 q3
                    have q15 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q15
                    have q17 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                    have q19 := fun (q14 : |a| = -a) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q16 q7 q17) q14
                    have q20 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 a))
                    have q22 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                    have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q16 q22
                    have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 qi1
                    have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                    have q26 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps))
                    have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|y|)) q25 q26
                    have q28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 (And.left (@Cash.Rules.abs_rule ℝ q4 y))
                    have q29 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre |y| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|y|)) q29
                    have q31 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps))
                    have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|a|)) q30 q31
                    have q33 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q32 (Cash.Proof.negLE _ _ _ qi3)
                    have q34 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                    have q35 := Cash.Proof.hadd _ _ _ _ _ q28 q33 (Cash.Proof.right1 _ _ _ _ _ q29 q34)
                    have q36 := Cash.Proof.right0 _ _ _ _ _ q6 (@Cash.Proof.azl ℝ q4 q9)
                    have q38 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q40 := fun (q21 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q5) q9)) => have q37 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q35 q21 q36 :);
                      have q39 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q37 q38 :); (Cash.Proof.hfalse q39 :)
                    have q42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                    have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q42 (@Cash.Proof.azr ℝ q4 q9)
                    have q44 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q43 qi2
                    have q46 := fun (q41 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8))) => have q45 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q44
                      (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q35 q41 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q6 q22)) q15 :); (Cash.Proof.hfalse q45 :)
                    have q47 := fun (q1 : ¬|0 ^ 2 - 0 ^ 2 - 2 * y * 0 - y ^ 2| ≤ 0) => Or.elim (Or.imp q13 q19 (And.right q20)) q40 q46
                    exact Classical.byContradiction q47)
                 | (set_option backward.isDefEq.respectTransparency false in
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q3 := 0 ^ 2 - 0 ^ 2 - 2 * y * 0 - 0
                    let q4 := |q3|
                    let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    let q7 := |q3|
                    have q8 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normZero ℝ q6)
                    have q9 := Cash.Proof.powDouble _ _ _ _ q8 (@Cash.Proof.mzl ℝ q6 Cash.Proof.z)
                    have q10 := Cash.Proof.normNeg _ _ _ q9 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q11 := Cash.Proof.normSub _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q12 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre y 1 Cash.Proof.eps)
                    have q13 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q12 rfl
                    have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.normAtom ℝ q6 y) q13
                    have q15 := @Cash.Proof.mzr ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                    have q16 := Cash.Proof.normMul _ _ _ _ _ q14 (@Cash.Proof.normZero ℝ q6) q15
                    have q17 := Cash.Proof.normNeg _ _ _ q16 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q18 := Cash.Proof.normSub _ _ _ _ _ q11 q17 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q20 := Cash.Proof.normSub _ _ _ _ _ q18 q19 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q21 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q21
                    have q23 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps))
                    have q25 := fun (q5 : q7 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q20 q22 q23) q5
                    have q28 := fun (q26 : q7 = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q4 _ _ _ (@Cash.Proof.normNeg ℝ _ q3 _ _ q20 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q22 q23) q26
                    have q29 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q3))
                    have q31 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 y)
                    have q32 := Cash.Proof.preB y _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                    have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
                    have q34 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre y 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q35 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q31 q33) q34
                    have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q35 (@Cash.Proof.aj ℝ _ _ _)
                    have q43 := fun (q1 : ¬q4 ≤ y ^ 2) => have q37 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q36 (Cash.Proof.negLE _ _ _ q1) :); have q38 := (Cash.Proof.hadd _ _ _ _ _ q37 (Cash.Proof.hsq _ _ q33)
                      (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :); have q40 := (fun (q30 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩
                      (Cash.Proof.pre q4 1 Cash.Proof.eps))) => have q39 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q30 q38 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) :); (Cash.Proof.hfalse q39 :) :); have q41 := (Or.resolve_left (Or.imp q25 q28
                      (And.right q29)) q40 :); have q42 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q41 q38 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) :); (Cash.Proof.hfalse q42 :)
                    exact Classical.byContradiction q43)
                 | (set_option backward.isDefEq.respectTransparency false in
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q3 := 0 ^ 2 - 0 ^ 2 - 2 * y * 0 - 0
                    let q4 := |q3|
                    let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    let q7 := |q3|
                    have q8 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normZero ℝ q6)
                    have q9 := Cash.Proof.powDouble _ _ _ _ q8 (@Cash.Proof.mzl ℝ q6 Cash.Proof.z)
                    have q10 := Cash.Proof.normNeg _ _ _ q9 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q11 := Cash.Proof.normSub _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q12 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre y 1 Cash.Proof.eps)
                    have q13 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q12 rfl
                    have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.normAtom ℝ q6 y) q13
                    have q15 := @Cash.Proof.mzr ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                    have q16 := Cash.Proof.normMul _ _ _ _ _ q14 (@Cash.Proof.normZero ℝ q6) q15
                    have q17 := Cash.Proof.normNeg _ _ _ q16 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q18 := Cash.Proof.normSub _ _ _ _ _ q11 q17 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q20 := Cash.Proof.normSub _ _ _ _ _ q18 q19 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q21 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q21
                    have q23 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps))
                    have q25 := fun (q5 : q7 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q20 q22 q23) q5
                    have q28 := fun (q26 : q7 = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q4 _ _ _ (@Cash.Proof.normNeg ℝ _ q3 _ _ q20 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q22 q23) q26
                    have q29 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q3))
                    have q32 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q37 := fun (q1 : ¬q4 ≤ 0) => have q31 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q19 (@Cash.Proof.azr ℝ _ _)) (Cash.Proof.negLE _ _ _ q1) :);
                      have q34 := (fun (q30 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps))) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q30 q31 q32) :);
                      have q35 := (Or.resolve_left (Or.imp q25 q28 (And.right q29)) q34 :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q35 q31 q32) :)
                    exact Classical.byContradiction q37)
                 | (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 qi2 _ _
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q3 := 0 ^ 2 - a ^ 2 - 2 * y * a - y ^ 2
                    let q4 := |q3|
                    let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    let q7 := |q3|
                    have q8 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normZero ℝ q6)
                    have q9 := Cash.Proof.powDouble _ _ _ _ q8 (@Cash.Proof.mzl ℝ q6 Cash.Proof.z)
                    have q10 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 a)
                    have q11 := Cash.Proof.preB a _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                    have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
                    let q13 := Cash.Proof.pre a 2 Cash.Proof.eps
                    have q14 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q15 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q10 q12) q14
                    have q16 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
                    have q17 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre y 1 Cash.Proof.eps)
                    have q18 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q17 rfl
                    have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.normAtom ℝ q6 y) q18
                    let q20 := Cash.Proof.pre a 1 Cash.Proof.eps
                    have q21 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q20)
                    have q22 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q21 rfl
                    have q23 := Cash.Proof.normMul _ _ _ _ _ q19 (@Cash.Proof.normAtom ℝ q6 a) q22
                    let q24 := Cash.Proof.pre y 1 q20
                    have q25 := @Cash.Proof.cLeaf ℝ q6 q24 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                    have q26 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q9 q15 q16) (Cash.Proof.normNeg _ _ _ q23 q25) (@Cash.Proof.aj ℝ _ _ _)
                    have q27 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 y)
                    have q28 := Cash.Proof.preB y _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                    have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                    let q30 := Cash.Proof.pre y 2 Cash.Proof.eps
                    have q31 := @Cash.Proof.cLeaf ℝ q6 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q32 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q27 q29) q31
                    have q33 := Cash.Proof.normSub _ _ _ _ _ q26 q32 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                    let q34 := Cash.Proof.pre q4 1 Cash.Proof.eps
                    have q35 := @Cash.Proof.cLeaf ℝ q6 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q35
                    let q37 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q30) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q24)
                    let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q34
                    have q39 := Cash.Proof.normSub _ _ _ _ _ q33 q36 (@Cash.Proof.ajs ℝ q6 q37 q38)
                    have q41 := fun (q5 : q7 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q39 q5
                    have q43 := @Cash.Proof.cLeaf ℝ q6 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q44 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q45 := Cash.Proof.both _ _ _ _ _ _ _ q43 q44 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q46 := @Cash.Proof.cLeaf ℝ q6 q24 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q47 := Cash.Proof.both _ _ _ _ _ _ _ q45 q46 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q48 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q33 q47) q36 (@Cash.Proof.ajs ℝ _ _ q38)
                    have q50 := fun (q42 : q7 = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q48 q42
                    have q51 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q3))
                    have q53 := Cash.Proof.preR y _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q20)
                    have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
                    have q55 := Cash.Proof.mulR _ _ _ _ _ _ q54 q12 (@Cash.Proof.ajs ℝ _ _ _)
                    have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
                    have q57 := Cash.Proof.mulR _ _ _ _ _ _ q29 q56 (@Cash.Proof.aj ℝ _ _ _)
                    let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                    have q59 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) q58
                    have q60 := @Cash.Proof.aLeaf ℝ q6 q24 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q61 := Cash.Proof.both _ _ _ _ _ _ _ q59 q60 (@Cash.Proof.aj ℝ _ _ _)
                    have q62 := Cash.Proof.hsq _ _ (Cash.Proof.mulL _ _ _ _ _ _ q57 q55 q61)
                    have q63 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q24) rfl
                    have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q30) rfl
                    have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
                    let q66 := Cash.Proof.leaf ⟨2, 0, 0⟩ q30
                    have q67 := @Cash.Proof.aj ℝ q6 q66 (Cash.Proof.leaf ⟨2, 0, 0⟩ q13)
                    have q68 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q66 (Cash.Proof.leaf ⟨2, 0, 0⟩ q13)) (Cash.Proof.leaf ⟨4, 0, 0⟩ q24)
                    have q69 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q64 q65 q67) q63 q68
                    have q70 := Cash.Proof.hmul _ _ _ _ _ q62 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q69
                    have q71 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q72 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q20)
                    have q73 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) q71 q72
                    have q74 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q73 (Cash.Proof.negLE _ _ _ qi2)
                    have q75 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q76 := @Cash.Proof.cLeaf ℝ q6 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q77 := Cash.Proof.both _ _ _ _ _ _ _ q75 q76 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q78 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ a y _ _ _ (@Cash.Proof.normAtom ℝ q6 a) (@Cash.Proof.normAtom ℝ q6 y) (@Cash.Proof.ajs ℝ _ _ _)) q77
                    have q79 := @Cash.Proof.azl ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q20))
                    have q80 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q78 q79
                    have q81 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q80 qi1
                    have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q20) rfl
                    have q83 := Cash.Proof.hmul _ _ _ _ _ q74 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q82
                    have q84 := @Cash.Proof.aLeaf ℝ q6 q20 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                    have q85 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ q20)
                    have q86 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q81 q83 (Cash.Proof.left1 _ _ _ _ _ q84 q85)
                    have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q53 rfl
                    have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q11 rfl
                    have q89 := Cash.Proof.mulR _ _ _ _ _ _ q87 q88 (@Cash.Proof.ajs ℝ _ _ _)
                    have q90 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q74 q86 q89
                    have q91 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
                    have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q24) rfl
                    have q93 := Cash.Proof.mulL _ _ _ _ _ _ q91 q92 (@Cash.Proof.aj ℝ _ _ _)
                    have q94 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q90 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q93
                    have q95 := @Cash.Proof.aLeaf ℝ q6 q24 (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q96 := @Cash.Proof.aLeaf ℝ q6 q13 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q97 := Cash.Proof.left1 _ _ _ _ _ q96 (@Cash.Proof.aj ℝ q6 q66 q58)
                    let q98 := Cash.Proof.leaf ⟨2, 0, 0⟩ q24
                    have q99 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q66 q58) q98
                    have q100 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q70 q94 (Cash.Proof.both _ _ _ _ _ _ _ q97 q95 q99)
                    have q101 := @Cash.Proof.aLeaf ℝ q6 q30 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                    let q102 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) q58
                    have q103 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q101 q59) (@Cash.Proof.aj ℝ q6 q102 q98)
                    have q104 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q34) (Cash.Proof.node q102 q98)
                    have q112 := fun (q1 : ¬q4 ≤ y ^ 2) => have q105 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normNeg ℝ _ _ _ _
                      (Cash.Proof.powDouble _ _ _ _ q27 q29) q31) (@Cash.Proof.aj ℝ _ _ _)) (Cash.Proof.negLE _ _ _ q1) :); have q106 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q105 q100 (Cash.Proof.left1 _ _ _ _ _ q103 q104) :);
                      have q108 := (fun (q52 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q38 q37)) => have q107 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q52 q106 (@Cash.Proof.both ℝ _ q38 q37 _ _ _ _ _
                      (@Cash.Proof.cLeaf ℝ _ q34 _ _ rfl) q47 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q107 :) :); have q109 := (Or.resolve_left (Or.imp q41 q50 (And.right q51)) q108 :);
                      have q110 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q105 q94 (@Cash.Proof.left1 ℝ _ _ _ _ q37 _ (@Cash.Proof.right0 ℝ _ _ _ _ _ q37 (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                      (@Cash.Proof.aj ℝ _ _ q37)) :); have q111 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q109 q110 (@Cash.Proof.both ℝ _ q38 _ _ q37 _ _ _ (@Cash.Proof.cLeaf ℝ _ q34 _ _ rfl) (@Cash.Proof.both ℝ _ q102 q98 _ _ _ _ _
                      (@Cash.Proof.both ℝ _ _ q58 _ _ _ _ _ q31 q14 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q25 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q111 :)
                    exact Classical.byContradiction q112)
                 | (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 qi2 _ qi3
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    let q5 := Cash.Proof.pre |a| 1 Cash.Proof.eps
                    have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|a|)) q6
                    let q8 := Cash.Proof.pre a 1 Cash.Proof.eps
                    let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                    let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
                    have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q7 (@Cash.Proof.ajs ℝ q4 q9 q10)
                    have q13 := fun (q3 : |a| = a) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q11 q3
                    have q15 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q15
                    have q17 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q10
                    have q19 := fun (q14 : |a| = -a) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q16 q7 q17) q14
                    have q20 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 a))
                    have q22 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 y) q22
                    have q24 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q25 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                    have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|y|)) (Cash.Proof.normNeg _ _ _ q23 q24) q25
                    have q27 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 y))
                    have q28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q26 (And.left q27)
                    have q29 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre |y| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|y|)) q29
                    have q31 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps))
                    have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|a|)) q30 q31
                    have q33 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q32 (Cash.Proof.negLE _ _ _ qi3)
                    have q34 := Cash.Proof.hadd _ _ _ _ _ q28 q33 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q29 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                    have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ a y q9 _ _ (@Cash.Proof.normAtom ℝ q4 a) (@Cash.Proof.normAtom ℝ q4 y)
                      (@Cash.Proof.aj ℝ _ q9 _)) (@Cash.Proof.both ℝ _ q9 _ _ _ _ _ _ q15 q22 (@Cash.Proof.azl ℝ _ _))) (@Cash.Proof.azl ℝ _ _)
                    have q36 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q35 qi1
                    have q37 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q34 q36 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q22 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                    have q38 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q39 := Cash.Proof.both _ _ _ _ _ _ _ q38 q15 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                    have q41 := fun (q21 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q10 q9)) => have q40 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q21 q37 q39 :); (Cash.Proof.hfalse q40 :)
                    have q42 := Or.resolve_left (Or.imp q13 q19 (And.right q20)) q41
                    have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                    have q44 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q43 (@Cash.Proof.azr ℝ q4 q9)
                    have q45 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q44 (Cash.Proof.negLE _ _ _ qi2)
                    have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                    have q47 := Cash.Proof.hmul _ _ _ _ _ q45 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q46
                    have q48 := @Cash.Proof.aLeaf ℝ q4 q8 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q49 := @Cash.Proof.aj ℝ q4 q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                    have q50 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q47 q36 (Cash.Proof.right0 _ _ _ _ _ q48 q49)
                    have q51 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q34 q50 (@Cash.Proof.left1 ℝ _ _ _ _ q9 _ (@Cash.Proof.right1 ℝ _ q9 _ _ _ q9 q22 (@Cash.Proof.azr ℝ q4 q9)) (@Cash.Proof.aj ℝ _ _ q9))
                    have q52 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q53 := Cash.Proof.both _ _ _ _ _ _ _ q38 q52 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                    have q54 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q42 q51 q53
                    have q55 := fun (q1 : ¬|0 ^ 2 - a ^ 2 - 2 * y * a - y ^ 2| ≤ 0) => Cash.Proof.hfalse q54
                    exact Classical.byContradiction q55)
                 | (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 qi2 _
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                    have q5 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                    have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q4 q5
                    have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (Cash.Proof.negLE _ _ _ qi1)
                    have q8 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q8
                    have q10 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                    have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q9 q10
                    have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 (Cash.Proof.negLE _ _ _ qi2)
                    have q13 := Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q7 q12 q8)
                    have q14 := fun (q1 : ¬|0 ^ 2 - a ^ 2 - 2 * y * a - 0| ≤ y ^ 2) => q13
                    exact Classical.byContradiction q14)
                 | (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 qi2 _
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                    have q5 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                    have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q4 q5
                    have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (Cash.Proof.negLE _ _ _ qi1)
                    have q8 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q8
                    have q10 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                    have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q9 q10
                    have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 (Cash.Proof.negLE _ _ _ qi2)
                    have q13 := Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q7 q12 q8)
                    have q14 := fun (q1 : ¬|0 ^ 2 - a ^ 2 - 2 * y * a - 0| ≤ 0) => q13
                    exact Classical.byContradiction q14)
                 | (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 qi2 qi3 _
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q3 := (a + y) ^ 2 - 0 ^ 2 - 2 * y * 0 - y ^ 2
                    let q4 := |q3|
                    let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    let q7 := |q3|
                    have q8 := Cash.Proof.preB y _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                    have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                    let q10 := Cash.Proof.pre a 1 Cash.Proof.eps
                    have q11 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q10)
                    have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
                    have q13 := Cash.Proof.mulR _ _ _ _ _ _ q9 q12 (@Cash.Proof.aj ℝ _ _ _)
                    have q14 := Cash.Proof.preR y _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q10)
                    have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                    have q16 := Cash.Proof.preB a _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                    have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                    have q18 := Cash.Proof.mulR _ _ _ _ _ _ q15 q17 (@Cash.Proof.ajs ℝ _ _ _)
                    let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 2 Cash.Proof.eps)
                    let q20 := Cash.Proof.pre a 2 Cash.Proof.eps
                    let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
                    let q22 := Cash.Proof.pre y 1 q10
                    have q23 := @Cash.Proof.aLeaf ℝ q6 q22 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q24 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q19 q21) q23 (@Cash.Proof.aj ℝ _ _ _)
                    have q25 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ _ _ (@Cash.Proof.normAdd ℝ _ a y _ _ _ (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.normAtom ℝ _ y) (@Cash.Proof.ajs ℝ _ _ _)))
                      (Cash.Proof.mulL _ _ _ _ _ _ q13 q18 q24)
                    have q26 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normZero ℝ q6)
                    have q27 := Cash.Proof.powDouble _ _ _ _ q26 (@Cash.Proof.mzl ℝ q6 Cash.Proof.z)
                    have q28 := Cash.Proof.normNeg _ _ _ q27 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q29 := Cash.Proof.normSub _ _ _ _ _ q25 q28 (@Cash.Proof.azr ℝ _ _)
                    have q30 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre y 1 Cash.Proof.eps)
                    have q31 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q30 rfl
                    have q32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.normAtom ℝ q6 y) q31
                    have q33 := @Cash.Proof.mzr ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                    have q34 := Cash.Proof.normMul _ _ _ _ _ q32 (@Cash.Proof.normZero ℝ q6) q33
                    have q35 := Cash.Proof.normNeg _ _ _ q34 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q36 := Cash.Proof.normSub _ _ _ _ _ q29 q35 (@Cash.Proof.azr ℝ _ _)
                    have q37 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 y)
                    have q38 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre y 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q39 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q37 q9) q38
                    have q40 := Cash.Proof.normSub _ _ _ _ _ q36 q39 (@Cash.Proof.left0 ℝ _ _ _ _ q21 _ (@Cash.Proof.left0 ℝ _ q19 q21 _ _ q21 q38 (@Cash.Proof.azl ℝ _ q21)) (@Cash.Proof.aj ℝ _ q21 _))
                    let q41 := Cash.Proof.pre q4 1 Cash.Proof.eps
                    have q42 := @Cash.Proof.cLeaf ℝ q6 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q42
                    let q44 := Cash.Proof.node q21 (Cash.Proof.leaf ⟨2, 0, 0⟩ q22)
                    let q45 := Cash.Proof.leaf ⟨0, 1, 0⟩ q41
                    have q46 := Cash.Proof.normSub _ _ _ _ _ q40 q43 (@Cash.Proof.ajs ℝ q6 q44 q45)
                    have q48 := fun (q5 : q7 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q46 q5
                    have q50 := @Cash.Proof.cLeaf ℝ q6 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q51 := @Cash.Proof.cLeaf ℝ q6 q22 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                    have q52 := Cash.Proof.both _ _ _ _ _ _ _ q50 q51 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    let q53 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
                    let q54 := Cash.Proof.leaf ⟨0, 2, 0⟩ q22
                    let q55 := Cash.Proof.node q53 q54
                    have q56 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q40 q52) q43 (@Cash.Proof.ajs ℝ q6 q55 q45)
                    have q58 := fun (q49 : q7 = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q56 q49
                    have q59 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q3))
                    have q61 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q62 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
                    have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) q61 q62
                    have q64 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q63 qi3
                    have q65 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q66 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 a) q65
                    have q67 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
                    have q68 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q66 q67
                    have q69 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q68 qi2
                    have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q16 rfl
                    have q71 := Cash.Proof.mulR _ _ _ _ _ _ q15 q70 (@Cash.Proof.ajs ℝ _ _ _)
                    have q72 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q64 q69 q65) q71
                    have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q20) rfl
                    have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q6 q22) rfl
                    have q75 := Cash.Proof.mulL _ _ _ _ _ _ q73 q74 (@Cash.Proof.aj ℝ _ _ _)
                    have q76 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ a y _ _ _ (@Cash.Proof.normAtom ℝ q6 a) (@Cash.Proof.normAtom ℝ q6 y) (@Cash.Proof.ajs ℝ _ _ _)) q61
                      (@Cash.Proof.azr ℝ _ _)) (Cash.Proof.negLE _ _ _ qi1)
                    have q77 := Cash.Proof.hmul _ _ _ _ _ q76 q76 (Cash.Proof.mulL _ _ _ _ _ _ q13 q18 q24)
                    have q78 := @Cash.Proof.aLeaf ℝ q6 q22 (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                    have q79 := @Cash.Proof.aLeaf ℝ q6 q20 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q80 := Cash.Proof.right1 _ _ _ _ _ q79 (@Cash.Proof.aj ℝ q6 q19 q53)
                    have q81 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q19 q53) q54
                    have q82 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q72 q75) q77 (Cash.Proof.both _ _ _ _ _ _ _ q80 q78 q81)
                    have q83 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre y 2 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q84 := Cash.Proof.right0 _ _ _ _ _ q83 (@Cash.Proof.azl ℝ q6 q53)
                    have q85 := @Cash.Proof.right0 ℝ _ (Cash.Proof.node q19 q53) q54 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 2 Cash.Proof.eps)) q53 q55 q84 (@Cash.Proof.aj ℝ q6 q53 q54)
                    let q86 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
                    have q87 := Cash.Proof.left1 _ _ _ _ _ q85 (@Cash.Proof.aj ℝ q6 q86 q55)
                    have q90 := @Cash.Proof.cLeaf ℝ q6 q41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q91 := Cash.Proof.both _ _ _ _ _ _ _ q90 q52 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q95 := Cash.Proof.right0 _ _ _ _ _ q83 (@Cash.Proof.azl ℝ q6 q21)
                    have q96 := @Cash.Proof.aj ℝ q6 q21 (Cash.Proof.leaf ⟨2, 0, 0⟩ q22)
                    have q97 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q95 q96) (@Cash.Proof.aj ℝ q6 q86 q44)
                    have q99 := @Cash.Proof.cLeaf ℝ q6 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q100 := @Cash.Proof.cLeaf ℝ q6 q22 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q101 := Cash.Proof.both _ _ _ _ _ _ _ q99 q100 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q102 := Cash.Proof.both _ _ _ _ _ _ _ q90 q101 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q104 := fun (q1 : ¬q4 ≤ y ^ 2) => have q88 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ q86 _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normNeg ℝ _ _ q19 _
                      (Cash.Proof.powDouble _ _ _ _ q37 q9) q38) (@Cash.Proof.aj ℝ _ q86 _)) (Cash.Proof.negLE _ _ _ q1) :); have q89 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q88 q82 q87 :); have q93 := (fun
                      (q60 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q45 q44)) => have q92 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q60 q89 q91 :); (Cash.Proof.hfalse q92 :) :); have q94 := (Or.resolve_left
                      (Or.imp q48 q58 (And.right q59)) q93 :); have q98 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q88 q77 q97 :); have q103 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q94 q98 q102 :); (Cash.Proof.hfalse q103 :)
                    exact Classical.byContradiction q104)
                 | (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 qi2 _ qi3
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    let q5 := Cash.Proof.pre |a| 1 Cash.Proof.eps
                    have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|a|)) q6
                    let q8 := Cash.Proof.pre a 1 Cash.Proof.eps
                    let q9 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
                    have q10 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) q9
                    have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q7 q10
                    have q13 := fun (q3 : |a| = a) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q11 q3
                    have q15 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q15
                    let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                    have q18 := Cash.Proof.normSub _ _ _ _ _ q16 q7 (@Cash.Proof.ajs ℝ q4 q17 q9)
                    have q20 := fun (q14 : |a| = -a) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q18 q14
                    have q21 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 a))
                    have q23 := And.left (And.right (@Cash.Rules.abs_rule ℝ q4 y))
                    have q24 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 y) q24
                    have q26 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                    have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|y|)) q25 q26
                    have q28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 q23
                    have q29 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre |y| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|y|)) q29
                    have q31 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps))
                    have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|a|)) q30 q31
                    have q33 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q32 (Cash.Proof.negLE _ _ _ qi3)
                    have q34 := Cash.Proof.hadd _ _ _ _ _ q28 q33 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q29 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                    have q35 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ a y _ _ _ (@Cash.Proof.normAtom ℝ q4 a) (@Cash.Proof.normAtom ℝ q4 y) (@Cash.Proof.aj ℝ _ _ _))
                      (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (Cash.Proof.negLE _ _ _ qi1)
                    have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q16 (@Cash.Proof.azl ℝ q4 q17)
                    have q37 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q36 qi2
                    have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                    have q39 := Cash.Proof.hmul _ _ _ _ _ q37 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q38
                    have q40 := @Cash.Proof.aLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q41 := @Cash.Proof.aj ℝ q4 q17 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                    have q42 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q35 q39 (Cash.Proof.left0 _ _ _ _ _ q40 q41)
                    have q43 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q34 q42 (@Cash.Proof.left1 ℝ _ _ _ _ q17 _ (@Cash.Proof.right1 ℝ _ q17 _ _ _ q17 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q17))
                      (@Cash.Proof.aj ℝ _ _ q17))
                    have q44 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q45 := Cash.Proof.both _ _ _ _ _ _ _ q44 q15 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                    have q47 := fun (q22 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8))) => have q46 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q22 q43 q45 :); (Cash.Proof.hfalse q46 :)
                    have q48 := Or.resolve_left (Or.imp q13 q20 (And.right q21)) q47
                    have q49 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q34 q35 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                    have q50 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q51 := Cash.Proof.both _ _ _ _ _ _ _ q44 q50 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                    have q52 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q48 q49 q51
                    have q53 := fun (q1 : ¬|(a + y) ^ 2 - 0 ^ 2 - 2 * y * 0 - y ^ 2| ≤ 0) => Cash.Proof.hfalse q52
                    exact Classical.byContradiction q53)
                 | (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 _ qi2 _
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q3 := (a + y) ^ 2 - 0 ^ 2 - 2 * y * 0 - 0
                    let q4 := |q3|
                    let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    let q7 := |q3|
                    have q8 := Cash.Proof.preB y _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                    have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                    let q10 := Cash.Proof.pre a 1 Cash.Proof.eps
                    have q11 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q10)
                    have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
                    have q13 := Cash.Proof.mulR _ _ _ _ _ _ q9 q12 (@Cash.Proof.aj ℝ _ _ _)
                    have q14 := Cash.Proof.preR y _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q10)
                    have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                    have q16 := Cash.Proof.preB a _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                    have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                    have q18 := Cash.Proof.mulR _ _ _ _ _ _ q15 q17 (@Cash.Proof.ajs ℝ _ _ _)
                    let q19 := Cash.Proof.pre y 2 Cash.Proof.eps
                    let q20 := Cash.Proof.pre a 2 Cash.Proof.eps
                    let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
                    have q22 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) q21
                    let q23 := Cash.Proof.pre y 1 q10
                    have q24 := @Cash.Proof.aLeaf ℝ q6 q23 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q25 := Cash.Proof.both _ _ _ _ _ _ _ q22 q24 (@Cash.Proof.aj ℝ _ _ _)
                    have q26 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ _ _ (@Cash.Proof.normAdd ℝ _ a y _ _ _ (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.normAtom ℝ _ y) (@Cash.Proof.ajs ℝ _ _ _)))
                      (Cash.Proof.mulL _ _ _ _ _ _ q13 q18 q25)
                    have q27 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normZero ℝ q6)
                    have q28 := Cash.Proof.powDouble _ _ _ _ q27 (@Cash.Proof.mzl ℝ q6 Cash.Proof.z)
                    have q29 := Cash.Proof.normNeg _ _ _ q28 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q30 := Cash.Proof.normSub _ _ _ _ _ q26 q29 (@Cash.Proof.azr ℝ _ _)
                    have q31 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre y 1 Cash.Proof.eps)
                    have q32 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q31 rfl
                    have q33 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.normAtom ℝ q6 y) q32
                    have q34 := @Cash.Proof.mzr ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                    have q35 := Cash.Proof.normMul _ _ _ _ _ q33 (@Cash.Proof.normZero ℝ q6) q34
                    have q36 := Cash.Proof.normNeg _ _ _ q35 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q37 := Cash.Proof.normSub _ _ _ _ _ q30 q36 (@Cash.Proof.azr ℝ _ _)
                    have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q39 := Cash.Proof.normSub _ _ _ _ _ q37 q38 (@Cash.Proof.azr ℝ _ _)
                    let q40 := Cash.Proof.pre q4 1 Cash.Proof.eps
                    have q41 := @Cash.Proof.cLeaf ℝ q6 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q41
                    let q43 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) q21
                    let q44 := Cash.Proof.leaf ⟨2, 0, 0⟩ q23
                    let q45 := Cash.Proof.node q43 q44
                    let q46 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
                    have q47 := Cash.Proof.normSub _ _ _ _ _ q39 q42 (@Cash.Proof.ajs ℝ q6 q45 q46)
                    have q49 := fun (q5 : q7 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q47 q5
                    have q51 := @Cash.Proof.cLeaf ℝ q6 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q52 := @Cash.Proof.cLeaf ℝ q6 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q53 := Cash.Proof.both _ _ _ _ _ _ _ q51 q52 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q54 := @Cash.Proof.cLeaf ℝ q6 q23 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                    have q55 := Cash.Proof.both _ _ _ _ _ _ _ q53 q54 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q56 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q39 q55) q42 (@Cash.Proof.ajs ℝ _ _ q46)
                    have q58 := fun (q50 : q7 = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q56 q50
                    have q59 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q3))
                    have q61 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 y)
                    have q62 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q61 q9) q51
                    have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q62 (@Cash.Proof.aj ℝ _ _ _)
                    have q65 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q66 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 a) q65
                    have q67 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
                    have q68 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q66 q67
                    have q69 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q68 (Cash.Proof.negLE _ _ _ qi2)
                    have q70 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ a y _ _ _ (@Cash.Proof.normAtom ℝ q6 a) (@Cash.Proof.normAtom ℝ q6 y) (@Cash.Proof.ajs ℝ _ _ _))
                      (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (Cash.Proof.negLE _ _ _ qi1)
                    have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q10) rfl
                    have q72 := Cash.Proof.hmul _ _ _ _ _ q69 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q71
                    have q73 := @Cash.Proof.aLeaf ℝ q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                    have q74 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ q10)
                    have q75 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q70 q72 (Cash.Proof.left1 _ _ _ _ _ q73 q74)
                    have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q14 rfl
                    have q77 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q16 rfl
                    have q78 := Cash.Proof.mulR _ _ _ _ _ _ q76 q77 (@Cash.Proof.ajs ℝ _ _ _)
                    have q79 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q69 q75 q78
                    have q80 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q20) rfl
                    have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q23) rfl
                    have q82 := Cash.Proof.mulL _ _ _ _ _ _ q80 q81 (@Cash.Proof.aj ℝ _ _ _)
                    have q83 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q79 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q82
                    have q88 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q23) rfl
                    have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q19) rfl
                    have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q20) rfl
                    let q91 := Cash.Proof.leaf ⟨2, 0, 0⟩ q19
                    have q92 := @Cash.Proof.aj ℝ q6 q91 (Cash.Proof.leaf ⟨2, 0, 0⟩ q20)
                    have q93 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q91 (Cash.Proof.leaf ⟨2, 0, 0⟩ q20)) (Cash.Proof.leaf ⟨4, 0, 0⟩ q23)
                    have q94 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q89 q90 q92) q88 q93
                    have q95 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (@Cash.Proof.hmul ℝ _ _ _ _ _ q45 q70 q70 (Cash.Proof.mulL _ _ _ _ _ _ q13 q18 q25)) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q94
                    have q96 := @Cash.Proof.aLeaf ℝ q6 q23 (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q97 := @Cash.Proof.aLeaf ℝ q6 q20 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q98 := Cash.Proof.right1 _ _ _ _ _ q97 (@Cash.Proof.aj ℝ q6 q91 q21)
                    have q99 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q91 q21) q44
                    have q100 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q83 q95 (Cash.Proof.both _ _ _ _ _ _ _ q98 q96 q99)
                    have q101 := @Cash.Proof.aLeaf ℝ q6 q19 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q102 := @Cash.Proof.right0 ℝ _ (Cash.Proof.node q91 q21) q44 (Cash.Proof.leaf ⟨0, 1, 0⟩ q19) q43 q45 (Cash.Proof.right0 _ _ _ _ _ q101 q22) (@Cash.Proof.aj ℝ q6 q43 q44)
                    have q103 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q40) q45
                    have q105 := @Cash.Proof.cLeaf ℝ q6 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q106 := @Cash.Proof.cLeaf ℝ q6 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q107 := @Cash.Proof.cLeaf ℝ q6 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q108 := Cash.Proof.both _ _ _ _ _ _ _ q106 q107 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q109 := @Cash.Proof.cLeaf ℝ q6 q23 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q110 := Cash.Proof.both _ _ _ _ _ _ _ q108 q109 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q111 := Cash.Proof.both _ _ _ _ _ _ _ q105 q110 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                    have q113 := fun (q1 : ¬q4 ≤ y ^ 2) => have q64 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q63 (Cash.Proof.negLE _ _ _ q1) :); have q84 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q64 q83
                      (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q86 := (fun (q60 : Cash.Proof.Holds Cash.Proof.Kind.eq
                      (Cash.Proof.node q46 q45)) => have q85 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q60 q84 (@Cash.Proof.both ℝ _ q46 q45 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q40 _ _ rfl) q55 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :);
                      (Cash.Proof.hfalse q85 :) :); have q87 := (Or.resolve_left (Or.imp q49 q58 (And.right q59)) q86 :); have q104 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q64 q100 (Cash.Proof.left1 _ _ _ _ _ q102 q103) :);
                      have q112 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q87 q104 q111 :); (Cash.Proof.hfalse q112 :)
                    exact Classical.byContradiction q113)
                 | (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 _ qi2 qi3
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    let q5 := Cash.Proof.pre |a| 1 Cash.Proof.eps
                    have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|a|)) q6
                    let q8 := Cash.Proof.pre a 1 Cash.Proof.eps
                    let q9 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
                    have q10 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) q9
                    have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q7 q10
                    have q13 := fun (q3 : |a| = a) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q11 q3
                    have q15 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q15
                    let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                    have q18 := Cash.Proof.normSub _ _ _ _ _ q16 q7 (@Cash.Proof.ajs ℝ q4 q17 q9)
                    have q20 := fun (q14 : |a| = -a) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q18 q14
                    have q21 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 a))
                    have q23 := And.left (And.right (@Cash.Rules.abs_rule ℝ q4 y))
                    have q24 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 y) q24
                    have q26 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                    have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|y|)) q25 q26
                    have q28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 q23
                    have q29 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre |y| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|y|)) q29
                    have q31 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps))
                    have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|a|)) q30 q31
                    have q33 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q32 (Cash.Proof.negLE _ _ _ qi3)
                    have q34 := Cash.Proof.hadd _ _ _ _ _ q28 q33 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q29 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                    have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q16 (@Cash.Proof.azl ℝ q4 q17)
                    have q36 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q35 (Cash.Proof.negLE _ _ _ qi2)
                    have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                    have q38 := Cash.Proof.hmul _ _ _ _ _ q36 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q37
                    have q39 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ a y _ _ _ (@Cash.Proof.normAtom ℝ q4 a) (@Cash.Proof.normAtom ℝ q4 y) (@Cash.Proof.aj ℝ _ _ _))
                      (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (Cash.Proof.negLE _ _ _ qi1)
                    have q40 := @Cash.Proof.aLeaf ℝ q4 q8 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q41 := @Cash.Proof.aj ℝ q4 q17 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                    have q42 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q38 q39 (Cash.Proof.right0 _ _ _ _ _ q40 q41)
                    have q43 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q34 q42 (@Cash.Proof.left1 ℝ _ _ _ _ q17 _ (@Cash.Proof.right1 ℝ _ q17 _ _ _ q17 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q17))
                      (@Cash.Proof.aj ℝ _ _ q17))
                    have q44 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q45 := Cash.Proof.both _ _ _ _ _ _ _ q44 q15 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                    have q47 := fun (q22 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8))) => have q46 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q22 q43 q45 :); (Cash.Proof.hfalse q46 :)
                    have q48 := Or.resolve_left (Or.imp q13 q20 (And.right q21)) q47
                    have q49 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q34 q39 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                    have q50 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q51 := Cash.Proof.both _ _ _ _ _ _ _ q44 q50 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                    have q52 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q48 q49 q51
                    have q53 := fun (q1 : ¬|(a + y) ^ 2 - 0 ^ 2 - 2 * y * 0 - 0| ≤ 0) => Cash.Proof.hfalse q52
                    exact Classical.byContradiction q53)
                 | (set_option backward.isDefEq.respectTransparency false in
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q3 := (a + y) ^ 2 - a ^ 2 - 2 * y * a - y ^ 2
                    let q4 := |q3|
                    let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    let q7 := |q3|
                    have q8 := Cash.Proof.preB y _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                    have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                    have q10 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre a 1 Cash.Proof.eps)
                    have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL y _ _ _ 1 q10) rfl
                    have q12 := Cash.Proof.mulR _ _ _ _ _ _ q9 q11 (@Cash.Proof.aj ℝ _ _ _)
                    have q13 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre a 1 Cash.Proof.eps)
                    have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR y _ _ _ 1 q13) rfl
                    have q15 := Cash.Proof.preB a _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                    have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                    have q17 := Cash.Proof.mulR _ _ _ _ _ _ q14 q16 (@Cash.Proof.ajs ℝ _ _ _)
                    have q18 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 2 Cash.Proof.eps))
                    have q19 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre y 1 (Cash.Proof.pre a 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.aj ℝ _ _ _)
                    have q21 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ _ _ (@Cash.Proof.normAdd ℝ _ a y _ _ _ (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.normAtom ℝ _ y) (@Cash.Proof.ajs ℝ _ _ _)))
                      (Cash.Proof.mulL _ _ _ _ _ _ q12 q17 q20)
                    have q22 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 a)
                    have q23 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre a 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q24 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q22 q16) q23
                    have q25 := Cash.Proof.normSub _ _ _ _ _ q21 q24 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q23 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                    have q26 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre y 1 Cash.Proof.eps)
                    have q27 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q26 rfl
                    have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.normAtom ℝ q6 y) q27
                    have q29 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL y _ _ _ 1 q10) rfl
                    have q30 := Cash.Proof.normMul _ _ _ _ _ q28 (@Cash.Proof.normAtom ℝ q6 a) q29
                    have q31 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre y 1 (Cash.Proof.pre a 1 Cash.Proof.eps)) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                    have q32 := Cash.Proof.normSub _ _ _ _ _ q25 (Cash.Proof.normNeg _ _ _ q30 q31) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q31 (@Cash.Proof.azr ℝ _ _))
                    have q33 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 y)
                    have q34 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre y 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q35 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q33 q9) q34
                    let q36 := Cash.Proof.pre q4 1 Cash.Proof.eps
                    have q37 := @Cash.Proof.cLeaf ℝ q6 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q37
                    let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ q36
                    have q40 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q32 q35 q34) q38 (@Cash.Proof.azl ℝ q6 q39)
                    have q42 := fun (q5 : q7 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q40 q5
                    have q45 := fun (q43 : q7 = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q4 _ q39 q39 (@Cash.Proof.normNeg ℝ _ q3 _ _ (Cash.Proof.normSub _ _ _ _ _ q32 q35 q34)
                      (@Cash.Proof.azl ℝ _ _)) q38 (@Cash.Proof.azl ℝ q6 q39)) q43
                    have q46 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q3))
                    have q49 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre y 2 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q50 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q36)
                    have q52 := @Cash.Proof.cLeaf ℝ q6 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q57 := fun (q1 : ¬q4 ≤ y ^ 2) => have q48 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normNeg ℝ _ _ _ _
                      (Cash.Proof.powDouble _ _ _ _ q33 q9) q34) (@Cash.Proof.aj ℝ _ _ _)) (Cash.Proof.negLE _ _ _ q1) :); have q51 := (Cash.Proof.hadd _ _ _ _ _ q48 (Cash.Proof.hsq _ _ q9) (Cash.Proof.left1 _ _ _ _ _ q49 q50) :);
                      have q54 := (fun (q47 : Cash.Proof.Holds Cash.Proof.Kind.eq q39) => have q53 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q47 q51 q52 :); (Cash.Proof.hfalse q53 :) :); have q55 := (Or.resolve_left (Or.imp q42 q45
                      (And.right q46)) q54 :); have q56 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q55 q51 q52 :); (Cash.Proof.hfalse q56 :)
                    exact Classical.byContradiction q57)
                 | (set_option backward.isDefEq.respectTransparency false in
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q3 := (a + y) ^ 2 - a ^ 2 - 2 * y * a - y ^ 2
                    let q4 := |q3|
                    let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    let q7 := |q3|
                    have q8 := Cash.Proof.preB a _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                    have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                    have q10 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre y 1 Cash.Proof.eps)
                    have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q10) rfl
                    have q12 := Cash.Proof.mulR _ _ _ _ _ _ q9 q11 (@Cash.Proof.ajs ℝ _ _ _)
                    have q13 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre y 1 Cash.Proof.eps)
                    have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR a _ _ _ 1 q13) rfl
                    have q15 := Cash.Proof.preB y _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                    have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                    have q17 := Cash.Proof.mulR _ _ _ _ _ _ q14 q16 (@Cash.Proof.aj ℝ _ _ _)
                    have q18 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre a 1 (Cash.Proof.pre y 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q19 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 2 Cash.Proof.eps))
                    have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.aj ℝ _ _ _)
                    have q21 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ _ _ (@Cash.Proof.normAdd ℝ _ a y _ _ _ (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.normAtom ℝ _ y) (@Cash.Proof.aj ℝ _ _ _)))
                      (Cash.Proof.mulL _ _ _ _ _ _ q12 q17 q20)
                    have q22 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 a)
                    have q23 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre a 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q24 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q22 q9) q23
                    have q25 := Cash.Proof.normSub _ _ _ _ _ q21 q24 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q23 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                    have q26 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre a 1 (Cash.Proof.pre y 1 Cash.Proof.eps)) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                    have q27 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q10 rfl
                    have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.normAtom ℝ q6 y) q27
                    have q29 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preR a _ _ _ 1 q13) rfl
                    have q30 := Cash.Proof.normMul _ _ _ _ _ q28 (@Cash.Proof.normAtom ℝ q6 a) q29
                    have q31 := Cash.Proof.normSub _ _ _ _ _ q25 (Cash.Proof.normNeg _ _ _ q30 q26) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q26 (@Cash.Proof.azl ℝ _ _))
                    have q32 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 y)
                    have q33 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre y 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q34 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q32 q16) q33
                    let q35 := Cash.Proof.pre q4 1 Cash.Proof.eps
                    have q36 := @Cash.Proof.cLeaf ℝ q6 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q36
                    let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q35
                    have q39 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q31 q34 q33) q37 (@Cash.Proof.azl ℝ q6 q38)
                    have q41 := fun (q5 : q7 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q39 q5
                    have q44 := fun (q42 : q7 = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q4 _ q38 q38 (@Cash.Proof.normNeg ℝ _ q3 _ _ (Cash.Proof.normSub _ _ _ _ _ q31 q34 q33)
                      (@Cash.Proof.azl ℝ _ _)) q37 (@Cash.Proof.azl ℝ q6 q38)) q42
                    have q45 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q3))
                    have q48 := @Cash.Proof.cLeaf ℝ q6 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q53 := fun (q1 : ¬q4 ≤ 0) => have q47 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                      (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (Cash.Proof.negLE _ _ _ q1) :); have q50 := (fun (q46 : Cash.Proof.Holds Cash.Proof.Kind.eq q38) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q46 q47 q48) :);
                      have q51 := (Or.resolve_left (Or.imp q41 q44 (And.right q45)) q50 :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q51 q47 q48) :)
                    exact Classical.byContradiction q53)
                 | (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 qi2 _
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                    have q5 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                    have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q4 q5
                    have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (Cash.Proof.negLE _ _ _ qi1)
                    have q8 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q8
                    have q10 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                    have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q9 q10
                    have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 (Cash.Proof.negLE _ _ _ qi2)
                    have q13 := Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q7 q12 q8)
                    have q14 := fun (q1 : ¬|(a + y) ^ 2 - a ^ 2 - 2 * y * a - 0| ≤ y ^ 2) => q13
                    exact Classical.byContradiction q14)
                 | (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 qi2 _
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                    have q5 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                    have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q4 q5
                    have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (Cash.Proof.negLE _ _ _ qi1)
                    have q8 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q8
                    have q10 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                    have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q9 q10
                    have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 (Cash.Proof.negLE _ _ _ qi2)
                    have q13 := Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q7 q12 q8)
                    have q14 := fun (q1 : ¬|(a + y) ^ 2 - a ^ 2 - 2 * y * a - 0| ≤ 0) => q13
                    exact Classical.byContradiction q14))

private def scaled (s : ℝ) := Measure.map (s * ·) ν
private instance (s : ℝ) : SFinite (scaled s) := by unfold scaled; infer_instance

private theorem tail_cv (s : ℝ) : Continuous (tail s) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [Real.dist_eq] using tail_lip s x s y

private theorem image (s x) :
    tail s x ^ 2 = ∫ z, max (z+x) 0 ^ 2 ∂scaled s := by
  rw [scaled, integral_map (by fun_prop) (by fun_prop), tail_sq]

private theorem combo (s x t u : ℝ) (e : t^2+s^2=u^2) :
    tail u x ^ 2 = ∫ z, tail s (x+t*z) ^ 2 ∂ν := by
  have p : (scaled t).conv (scaled s) = scaled u := by
    simp [scaled, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal]
    congr
    ext; exact e
  rw [image, ← p,integral_conv]
  · have h z : (∫ y, max (z + y + x) 0 ^ 2 ∂scaled s) = tail s (x+z)^2 := by
      simp [image, add_comm, add_left_comm]
    simp_rw [h]
    have c := tail_cv s
    rw [scaled,integral_map (by fun_prop) (by fun_prop)]
  · rw [p, scaled, integrable_map_measure (by fun_prop) (by fun_prop)]
    exact (hinge_mem ..).integrable_sq

def taylorC := 2 * ∫ z, |z|^3 ∂ν

/-- Expansion for variance increase, by `taylor` and Gaussian convolution. -/
theorem heat {s : ℝ} (hs : 0 < s) (x t u : ℝ) (e : t^2+s^2=u^2) :
    |tail u x^2 - tail s x^2 - curve s x * t^2|
      ≤ taylorC * (|t|/s)*t^2 := by
  let D := 2*(|t|/s)*t^2
  let A := 2*t*owe s x
  let B := curve s x * t^2
  let diff z := tail s (x+t*z)^2 - tail s x^2 - A*z - B*z^2
  have err z : |diff z| ≤ D * |z|^3 := by
    rw [show diff z = tail s (x+t*z)^2 - tail s x^2 -
        (2*(t*z))*owe s x - curve s x * (t*z)^2 by unfold diff A B; ring]
    apply (taylor hs x (t*z)).trans
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)) (le_of_eq ?_)
    rw [show |z|^3 = |z| * |z|^2 by ring,sq_abs,abs_mul]
    unfold D; ring
  have htail := tail_cv s
  have integrable : Integrable (fun z => D * |z|^3) ν := by
    have h : MemLp id (↑(3:ℕ)) ν := by
      simpa using memLp_id_gaussianReal (μ:=0) (v:=1) 3
    exact (h.integrable_norm_pow (by decide)).const_mul _
  have i : Integrable diff ν := integrable.mono' (by unfold diff; fun_prop)
    (Filter.Eventually.of_forall err)
  have m : MemLp id 2 ν := by simpa using memLp_id_gaussianReal (μ:=0) (v:=1) 2
  have j : Integrable (fun z => B*z^2) ν := m.integrable_sq.const_mul _
  have k : Integrable (fun z => A*z) ν := (m.integrable (by norm_num)).const_mul _
  have v : ∫ z, z^2 ∂ν = 1 := by
    have h := variance_fun_id_gaussianReal (μ:=0) (v:=1)
    rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at h
    simpa using h
  have p z : tail s (x+t*z)^2 = diff z + B*z^2 + A*z + tail s x^2 := by
    unfold diff; ring
  rw [combo _ _ _ _ e]
  simp_rw [p]
  rw [integral_add _ (integrable_const _), integral_add _ k, integral_add i j,
    integral_const_mul, integral_const_mul, integral_id_gaussianReal, v]
  · have h := abs_integral_le_integral_abs.trans (integral_mono i.abs integrable err)
    rw [integral_const_mul] at h
    convert h using 1 <;> (try exact (rfl : (Real.instLE : LE ℝ) = _)) <;> simp [B, taylorC, D] ; ring
  · exact i.add j
  · exact (i.add j).add k

end OAI.NumberTheory.RankCircuits.Normal
