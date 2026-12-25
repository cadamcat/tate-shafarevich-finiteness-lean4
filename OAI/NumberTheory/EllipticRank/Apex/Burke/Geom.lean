-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.Burke.Mean
public import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke
open Die

def ratio (a : ℝ) : ℝ := max a 0 / (max a 0 + 1)

theorem ratio_nonneg (a : ℝ) : 0 ≤ ratio a := by (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                  have q3 := And.right (@RankCircuits.Cash.Rules.max_rule ℝ q2 a 0)
                                                  let q4 := max a 0
                                                  have q5 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                                  have q6 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q5
                                                  let q7 := RankCircuits.Cash.Proof.pre q4 (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                  let q8 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q7
                                                  have q9 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) q6 (@RankCircuits.Cash.Proof.azr ℝ q2 q8)
                                                  have q10 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q9 (And.left q3)
                                                  let q12 := q4 + 1
                                                  let q13 := q12⁻¹
                                                  have q15 := fun (q11 : 0 < q13) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q13 _ _ _ _
                                                    (@RankCircuits.Cash.Proof.normAtom ℝ _ q13) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q5) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q11
                                                  have q17 := @RankCircuits.Cash.Proof.ajs ℝ q2 q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                  have q18 := @RankCircuits.Cash.Proof.normAdd ℝ q2 q4 1 q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                    ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q8) (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) (@RankCircuits.Cash.Proof.normOne ℝ q2) q17
                                                  have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q21 := @RankCircuits.Cash.Proof.both _ q2 _ _ _ _ _ _ _ q19 q20 q5
                                                  have q22 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ q18 q21
                                                  let q23 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } RankCircuits.Cash.Proof.eps)
                                                    (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q7)
                                                  have q24 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q22 (@RankCircuits.Cash.Proof.azl ℝ q2 q23)
                                                  have q26 := fun (q16 : q12 ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q24 q16
                                                  have q27 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q2 q12)
                                                  have q29 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                                                  have q30 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q8
                                                  have q31 := @RankCircuits.Cash.Proof.hadd ℝ q2 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q8
                                                    (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q8) q29 q10 q30
                                                  have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q34 := @RankCircuits.Cash.Proof.both _ q2 _ _ _ _ _ _ _ q32 q33 q5
                                                  have q36 := fun (q28 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q23) => have q35 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q28 q31 q34 :);
                                                    (RankCircuits.Cash.Proof.hfalse q35 :)
                                                  have q37 := Or.resolve_right (Or.imp q15 q26 (And.left (And.right q27))) q36
                                                  let q38 := RankCircuits.Cash.Proof.pre q13 (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                  have q39 := @RankCircuits.Cash.Proof.preL _ q2 q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q38)
                                                  have q40 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 (@Eq.refl Bool true)
                                                  have q41 := @RankCircuits.Cash.Proof.hmul _ q2 _ _ _ _ _ q10 q37 q40
                                                  have q42 := @RankCircuits.Cash.Proof.normMul _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q2 q13) q40
                                                  have q43 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 q4 q12) q42
                                                  let q44 := RankCircuits.Cash.Proof.pre q4 (nat_lit 1) q38
                                                  have q45 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q46 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ q43 q45
                                                  have q47 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q44)
                                                  have q48 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q46 q47
                                                  have q51 := fun (q1 : ¬0 ≤ ratio a) => have q49 := (@RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ q48 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                    have q50 := (@RankCircuits.Cash.Proof.hadd _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q41 q49 q45 :); (@RankCircuits.Cash.Proof.hfalse _ q2 q50 :)
                                                  exact Classical.byContradiction q51)

theorem ratio_lt (a : ℝ) : |ratio a| < 1 := by (set_option backward.isDefEq.respectTransparency false in
                                                let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                have q3 := And.right (@RankCircuits.Cash.Rules.max_rule ℝ q2 a 0)
                                                let q4 := max a 0
                                                have q5 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                                have q6 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q5
                                                let q7 := RankCircuits.Cash.Proof.pre q4 (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                let q8 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q7
                                                have q9 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) q6 (@RankCircuits.Cash.Proof.azr ℝ q2 q8)
                                                have q10 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q9 (And.left q3)
                                                let q12 := q4 + 1
                                                let q13 := q12⁻¹
                                                have q15 := fun (q11 : 0 < q13) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q13 _ _ _ _
                                                  (@RankCircuits.Cash.Proof.normAtom ℝ _ q13) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q5) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q11
                                                have q17 := @RankCircuits.Cash.Proof.ajs ℝ q2 q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                have q18 := @RankCircuits.Cash.Proof.normAdd ℝ q2 q4 1 q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                  ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q8) (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) (@RankCircuits.Cash.Proof.normOne ℝ q2) q17
                                                have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q21 := @RankCircuits.Cash.Proof.both _ q2 _ _ _ _ _ _ _ q19 q20 q5
                                                have q22 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ q18 q21
                                                let q23 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } RankCircuits.Cash.Proof.eps)
                                                  (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q7)
                                                have q24 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q22 (@RankCircuits.Cash.Proof.azl ℝ q2 q23)
                                                have q26 := fun (q16 : q12 ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q24 q16
                                                have q27 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q2 q12)
                                                have q29 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                                                have q30 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q8
                                                have q31 := @RankCircuits.Cash.Proof.hadd ℝ q2 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q8
                                                  (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q8) q29 q10 q30
                                                have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q34 := @RankCircuits.Cash.Proof.both _ q2 _ _ _ _ _ _ _ q32 q33 q5
                                                have q36 := fun (q28 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q23) => have q35 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q28 q31 q34 :);
                                                  (RankCircuits.Cash.Proof.hfalse q35 :)
                                                have q37 := Or.resolve_right (Or.imp q15 q26 (And.left (And.right q27))) q36
                                                let q38 := RankCircuits.Cash.Proof.pre q13 (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                have q39 := @RankCircuits.Cash.Proof.preL _ q2 q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q38)
                                                have q40 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 (@Eq.refl Bool true)
                                                have q41 := @RankCircuits.Cash.Proof.hmul _ q2 _ _ _ _ _ q10 q37 q40
                                                let q43 := q4 / q12
                                                let q44 := |q43|
                                                have q45 := @RankCircuits.Cash.Proof.normMul _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q2 q13) q40
                                                have q46 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 q4 q12) q45
                                                let q47 := |q43|
                                                let q48 := RankCircuits.Cash.Proof.pre q47 (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                have q49 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q50 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q47) q49
                                                let q51 := RankCircuits.Cash.Proof.pre q4 (nat_lit 1) q38
                                                let q52 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q51
                                                let q53 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q48
                                                have q54 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ q46 q50 (@RankCircuits.Cash.Proof.aj ℝ q2 q52 q53)
                                                have q56 := fun (q42 : q44 = q43) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q54 q42
                                                have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                let q59 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q51
                                                have q60 := @RankCircuits.Cash.Proof.normNeg ℝ q2 q43 q52 q59 q46 q58
                                                have q61 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ q60 q50 (@RankCircuits.Cash.Proof.aj ℝ q2 q59 q53)
                                                have q63 := fun (q57 : q44 = -q43) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q61 q57
                                                have q64 := @And.right (0 ≤ q44) (q43 ≤ q44 ∧ -q43 ≤ q44 ∧ (q44 = q43 ∨ q44 = -q43)) (@RankCircuits.Cash.Rules.abs_rule ℝ q2 q43)
                                                have q68 := fun (q66 : q12 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q24 q66
                                                have q70 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q38) rfl
                                                let q71 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q38
                                                have q72 := @RankCircuits.Cash.Proof.mulL _ q2 _ _ _ _ _ _ q70 q40 (@RankCircuits.Cash.Proof.aj ℝ q2 q71 q52)
                                                have q73 := @RankCircuits.Cash.Proof.normMul _ q2 _ _ _ _ _ q18 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q13) q72
                                                have q74 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                let q75 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q38
                                                have q76 := @RankCircuits.Cash.Proof.both ℝ q2 q71 q52 q75 q59 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q74 q58 q5
                                                have q77 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ q73 q76
                                                have q78 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q75
                                                have q79 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q75) q59
                                                have q80 := @RankCircuits.Cash.Proof.right0 _ q2 _ _ _ _ _ q78 q79
                                                have q81 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q77 q80
                                                have q83 := fun (q69 : q12 * q13 = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q81 q69
                                                have q84 := Or.imp q68 q83 (And.right (And.right (And.right q27)))
                                                have q87 := fun (q85 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q23) => RankCircuits.Cash.Proof.hfalse (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ q23 _ _ q85 q31 q34)
                                                have q88 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                have q89 := @RankCircuits.Cash.Proof.right1 _ q2 _ _ _ _ _ q74 q88
                                                have q90 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q59
                                                have q91 := @RankCircuits.Cash.Proof.right0 ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q75) q59 q71 (RankCircuits.Cash.Proof.leaf
                                                  ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q59) q89 q90
                                                have q92 := @RankCircuits.Cash.Proof.hadd _ q2 _ _ _ _ _ q37 (Or.resolve_left q84 q87) q91
                                                have q93 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q19
                                                let q94 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q48
                                                have q95 := @RankCircuits.Cash.Proof.ajs ℝ q2 q94 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                have q96 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q47) q93 q95
                                                have q98 := @RankCircuits.Cash.Proof.left0 ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q59 (RankCircuits.Cash.Proof.leaf
                                                  ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q59 q19 (@RankCircuits.Cash.Proof.azl ℝ q2 q59)
                                                have q99 := @RankCircuits.Cash.Proof.right0 ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q94 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                  ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q59) q59 (RankCircuits.Cash.Proof.node q59 q94) q98 (@RankCircuits.Cash.Proof.aj ℝ q2 q59 q94)
                                                have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q102 := @RankCircuits.Cash.Proof.both ℝ q2 q52 q53 q59 q94 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q58 q101 q5
                                                have q106 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q59) q53
                                                have q107 := @RankCircuits.Cash.Proof.right0 _ q2 _ _ _ _ _ q90 q106
                                                have q109 := @RankCircuits.Cash.Proof.both ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q59) q53 (RankCircuits.Cash.Proof.leaf
                                                  ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q94 q59 RankCircuits.Cash.Proof.z q59 q98 q101 (@RankCircuits.Cash.Proof.azr ℝ q2 q59)
                                                have q112 := fun (q1 : ¬|ratio a| < 1) => have q97 := (@RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q96 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                                                  have q100 := (@RankCircuits.Cash.Proof.hadd _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q92 q97 q99 :); have q104 := (fun
                                                  (q65 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q52 q53)) =>
                                                  have q103 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q65 q100 q102 :); (RankCircuits.Cash.Proof.hfalse q103 :) :); have q105 := (Or.resolve_left (Or.imp q56 q63
                                                  (And.right (And.right q64))) q104 :); have q108 := (@RankCircuits.Cash.Proof.hadd _ q2 _ _ _ _ _ q29 q105 q107 :);
                                                  have q110 := (@RankCircuits.Cash.Proof.hadd _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q108 q97 q109 :);
                                                  have q111 := (@RankCircuits.Cash.Proof.hadd _ q2 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q41 q110 q58 :); (@RankCircuits.Cash.Proof.hfalse _ q2 q111 :)
                                                exact Classical.byContradiction q112)

/-- Geometric on ℕ, parametrized by mean (clamped below at zero). -/
def geom (a : ℝ) : Die ℕ where
  w n := (1-ratio a) * ratio a ^ n
  nn n := mul_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                          have q2 := @RankCircuits.Cash.Proof.normOne ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })
                          have q3 := @RankCircuits.Cash.Proof.normAtom ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (|ratio a|)
                          have q4 := @RankCircuits.Cash.Proof.cLeaf ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.pre ℝ
                            ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (|ratio a|) (nat_lit 1) (@RankCircuits.Cash.Proof.eps ℝ
                            ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q5 := @RankCircuits.Cash.Proof.normNeg _ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) _ _ _ q3 q4
                          have q6 := @RankCircuits.Cash.Proof.aj ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.leaf ℝ
                            ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.eps ℝ
                            ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }))) (@RankCircuits.Cash.Proof.leaf ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })
                            (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.pre ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (|ratio a|) (nat_lit 1) (@RankCircuits.Cash.Proof.eps ℝ
                            ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }))))
                          have q7 := @RankCircuits.Cash.Proof.normSub _ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) _ _ _ _ _ q2 q5 q6
                          have q8 := @RankCircuits.Cash.Proof.certify _ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) RankCircuits.Cash.Proof.Kind.gt _ _ _ q7 (ratio_lt a)
                          have q9 := @RankCircuits.Cash.Rules.abs_rule ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (ratio a)
                          have q10 := @RankCircuits.Cash.Proof.normAtom ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (ratio a)
                          have q11 := @RankCircuits.Cash.Proof.cLeaf ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.pre ℝ
                            ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (ratio a) (nat_lit 1) (@RankCircuits.Cash.Proof.eps ℝ
                            ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q12 := @RankCircuits.Cash.Proof.normNeg _ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) _ _ _ q10 q11
                          have q13 := @RankCircuits.Cash.Proof.aj ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.leaf ℝ
                            ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.pre ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })
                            (|ratio a|) (nat_lit 1) (@RankCircuits.Cash.Proof.eps ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })))) (@RankCircuits.Cash.Proof.leaf ℝ
                            ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.pre ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })
                            (ratio a) (nat_lit 1) (@RankCircuits.Cash.Proof.eps ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }))))
                          have q14 := @RankCircuits.Cash.Proof.normSub _ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) _ _ _ _ _ q3 q12 q13
                          have q15 := @RankCircuits.Cash.Proof.certify _ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) RankCircuits.Cash.Proof.Kind.ge _ _ _ q14 (And.left (And.right q9))
                          have q16 := @RankCircuits.Cash.Proof.normZero ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })
                          have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.eps ℝ
                            ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.pre ℝ
                            ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (ratio a) (nat_lit 1) (@RankCircuits.Cash.Proof.eps ℝ
                            ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q19 := @RankCircuits.Cash.Proof.azl ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.z ℝ
                            ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }))
                          have q20 := @RankCircuits.Cash.Proof.both _ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) _ _ _ _ _ _ _ q17 q18 q19
                          have q21 := @RankCircuits.Cash.Proof.aj ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.leaf ℝ
                            ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.eps ℝ
                            ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }))) (@RankCircuits.Cash.Proof.leaf ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })
                            (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.pre ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (ratio a) (nat_lit 1) (@RankCircuits.Cash.Proof.eps ℝ
                            ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }))))
                          have q22 := @RankCircuits.Cash.Proof.normSub _ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) _ _ _ _ _ q2 q12 q21
                          have q23 := @RankCircuits.Cash.Proof.normNeg _ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) _ _ _ q22 q20
                          have q24 := @RankCircuits.Cash.Proof.azl ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.node ℝ
                            ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.leaf ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (⟨0, 1, 0⟩)
                            (@RankCircuits.Cash.Proof.eps ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }))) (@RankCircuits.Cash.Proof.leaf ℝ
                            ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.pre ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })
                            (ratio a) (nat_lit 1) (@RankCircuits.Cash.Proof.eps ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })))))
                          have q25 := @RankCircuits.Cash.Proof.normSub _ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) _ _ _ _ _ q16 q23 q24
                          have q27 := @RankCircuits.Cash.Proof.ajs ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.leaf ℝ
                            ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.pre ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })
                            (|ratio a|) (nat_lit 1) (@RankCircuits.Cash.Proof.eps ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })))) (@RankCircuits.Cash.Proof.leaf ℝ
                            ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.eps ℝ
                            ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })))
                          have q28 := @RankCircuits.Cash.Proof.azr ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.node ℝ
                            ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.leaf ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (⟨0, 1, 0⟩)
                            (@RankCircuits.Cash.Proof.eps ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }))) (@RankCircuits.Cash.Proof.leaf ℝ
                            ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.pre ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })
                            (|ratio a|) (nat_lit 1) (@RankCircuits.Cash.Proof.eps ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })))))
                          have q29 := @RankCircuits.Cash.Proof.both _ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) _ _ _ _ _ _ _ q27 q18 q28
                          have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.pre ℝ
                            ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (|ratio a|) (nat_lit 1) (@RankCircuits.Cash.Proof.eps ℝ
                            ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q32 := @RankCircuits.Cash.Proof.both _ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) _ _ _ _ _ _ _ q17 q31 q19
                          have q35 := fun (q1 : ¬0 ≤ 1 - ratio a) => have q26 := (@RankCircuits.Cash.Proof.certify _
                            ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) RankCircuits.Cash.Proof.Kind.gt _ _ _ q25 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                            have q30 := (@RankCircuits.Cash.Proof.hadd _ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) _ _ _ _ _ q15 q26 q29 :); have q33 := (@RankCircuits.Cash.Proof.hadd _
                            ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q8 q30 q32 :);
                            (@RankCircuits.Cash.Proof.hfalse _ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) q33 :)
                          exact Classical.byContradiction q35)) (pow_nonneg (ratio_nonneg a) _)
  total := by
    have h := (hasSum_geometric_of_abs_lt_one (ratio_lt a)).mul_left (1-ratio a)
    rwa [mul_inv_cancel₀ (by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @RankCircuits.Cash.Proof.normOne ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })
                              have q3 := @RankCircuits.Cash.Proof.normAtom ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (|ratio a|)
                              have q4 := @RankCircuits.Cash.Proof.cLeaf ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.pre ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (|ratio a|) (nat_lit 1) (@RankCircuits.Cash.Proof.eps ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q5 := @RankCircuits.Cash.Proof.normNeg _ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) _ _ _ q3 q4
                              have q6 := @RankCircuits.Cash.Proof.aj ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.leaf ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.eps ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }))) (@RankCircuits.Cash.Proof.leaf ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })
                                (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.pre ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (|ratio a|) (nat_lit 1) (@RankCircuits.Cash.Proof.eps ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }))))
                              have q7 := @RankCircuits.Cash.Proof.normSub _ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) _ _ _ _ _ q2 q5 q6
                              have q8 := @RankCircuits.Cash.Proof.certify _ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) RankCircuits.Cash.Proof.Kind.gt _ _ _ q7 (ratio_lt a)
                              have q9 := @RankCircuits.Cash.Rules.abs_rule ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (ratio a)
                              have q10 := @RankCircuits.Cash.Proof.normAtom ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (ratio a)
                              have q11 := @RankCircuits.Cash.Proof.cLeaf ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.pre ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (ratio a) (nat_lit 1) (@RankCircuits.Cash.Proof.eps ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q12 := @RankCircuits.Cash.Proof.normNeg _ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) _ _ _ q10 q11
                              have q13 := @RankCircuits.Cash.Proof.aj ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.leaf ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.pre ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (|ratio a|) (nat_lit 1) (@RankCircuits.Cash.Proof.eps ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })))) (@RankCircuits.Cash.Proof.leaf ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })
                                (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.pre ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (ratio a) (nat_lit 1) (@RankCircuits.Cash.Proof.eps ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }))))
                              have q14 := @RankCircuits.Cash.Proof.normSub _ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) _ _ _ _ _ q3 q12 q13
                              have q15 := @RankCircuits.Cash.Proof.certify _ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) RankCircuits.Cash.Proof.Kind.ge _ _ _ q14 (And.left (And.right q9))
                              have q16 := @RankCircuits.Cash.Proof.normZero ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })
                              have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.eps ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.pre ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (ratio a) (nat_lit 1) (@RankCircuits.Cash.Proof.eps ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q19 := @RankCircuits.Cash.Proof.azl ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.z ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }))
                              have q20 := @RankCircuits.Cash.Proof.both _ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) _ _ _ _ _ _ _ q17 q18 q19
                              have q21 := @RankCircuits.Cash.Proof.aj ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.leaf ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.eps ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }))) (@RankCircuits.Cash.Proof.leaf ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })
                                (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.pre ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (ratio a) (nat_lit 1) (@RankCircuits.Cash.Proof.eps ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }))))
                              have q22 := @RankCircuits.Cash.Proof.normSub _ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) _ _ _ _ _ q2 q12 q21
                              have q23 := @RankCircuits.Cash.Proof.normNeg _ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) _ _ _ q22 q20
                              have q24 := @RankCircuits.Cash.Proof.azl ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.node ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.leaf ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })
                                (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.eps ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }))) (@RankCircuits.Cash.Proof.leaf ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.pre ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (ratio a) (nat_lit 1) (@RankCircuits.Cash.Proof.eps ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })))))
                              have q25 := @RankCircuits.Cash.Proof.normSub _ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) _ _ _ _ _ q16 q23 q24
                              have q27 := @RankCircuits.Cash.Proof.ajs ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.leaf ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.pre ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (|ratio a|) (nat_lit 1) (@RankCircuits.Cash.Proof.eps ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })))) (@RankCircuits.Cash.Proof.leaf ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })
                                (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.eps ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })))
                              have q28 := @RankCircuits.Cash.Proof.azr ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.node ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.leaf ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })
                                (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.eps ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }))) (@RankCircuits.Cash.Proof.leaf ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.pre ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (|ratio a|) (nat_lit 1) (@RankCircuits.Cash.Proof.eps ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing })))))
                              have q29 := @RankCircuits.Cash.Proof.both _ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) _ _ _ _ _ _ _ q27 q18 q28
                              have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (@RankCircuits.Cash.Proof.pre ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (|ratio a|) (nat_lit 1) (@RankCircuits.Cash.Proof.eps ℝ
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q32 := @RankCircuits.Cash.Proof.both _ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) _ _ _ _ _ _ _ q17 q31 q19
                              have q35 := fun (q1 : ¬1 - ratio a ≠ 0) => have q26 := (@RankCircuits.Cash.Proof.certify _
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) RankCircuits.Cash.Proof.Kind.eq _ _ _ q25 (Classical.byContradiction q1) :); have q30 := (@RankCircuits.Cash.Proof.hadd _
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) _ _ _ _ _ q15 q26 q29 :); have q33 := (@RankCircuits.Cash.Proof.hadd _
                                ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q8 q30 q32 :);
                                (@RankCircuits.Cash.Proof.hfalse _ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) q33 :)
                              exact Classical.byContradiction q35))] at h

variable {a : ℝ}

theorem geom_first (ha : 0 ≤ a) : (geom a).Mean (fun n => n) a := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖ratio a‖ < 1 by simpa using ratio_lt a)).mul_left (1-ratio a)
  simp only [Mean,geom]
  convert! h using 1
  · ext; ring
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := (1 - ratio a) ^ 2
     let q3 := (1 - ratio a) * (ratio a / q2)
     let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q6 := max a 0
     let q7 := q6 + 1
     let q8 := q7⁻¹
     let q9 := RankCircuits.Cash.Proof.pre q8 1 RankCircuits.Cash.Proof.eps
     have q10 := RankCircuits.Cash.Proof.preL q6 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q9)
     have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 (@Eq.refl Bool true)
     have q12 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q8) q11
     have q13 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 q6 q7) q12
     let q14 := RankCircuits.Cash.Proof.pre q6 1 q9
     have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q16 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q13 q15) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q17 := @RankCircuits.Cash.Rules.div_rule ℝ q5 (ratio a) q2
     let q18 := q2⁻¹
     let q19 := RankCircuits.Cash.Proof.pre q18 1 RankCircuits.Cash.Proof.eps
     have q20 := RankCircuits.Cash.Proof.preL q8 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q19)
     have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q6 _ _ _ 1 q20) (@Eq.refl Bool true)
     have q22 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q13 (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q21
     let q23 := RankCircuits.Cash.Proof.pre q6 1 (RankCircuits.Cash.Proof.pre q8 1 q19)
     let q24 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q23
     have q25 := @Eq.trans ℝ (ratio a / q2) (ratio a * q18) q24 q17 q22
     have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q23) (@Eq.refl Bool true)
     have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q6 q9 _ _ 1 1 (@RankCircuits.Cash.Proof.preB ℝ _ q8 _ q19 q19 1 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q19))) rfl
     let q28 := RankCircuits.Cash.Proof.pre q8 2 q19
     let q29 := RankCircuits.Cash.Proof.pre q6 2 q28
     let q30 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q29
     have q31 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q26 q27 (@RankCircuits.Cash.Proof.aj ℝ q5 q24 q30)
     have q32 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q16 q25 q31
     have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q34 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 a) q33
     have q35 := RankCircuits.Cash.Proof.normSub q3 _ _ _ _ q32 q34 (@RankCircuits.Cash.Proof.left1 ℝ _ q24 q30 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q30 _) (@RankCircuits.Cash.Proof.aj ℝ _ q24 _))
     have q36 := fun (q4 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt a q3) => RankCircuits.Cash.Proof.certify _ _ _ _ q35 q4
     have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q40 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
     have q41 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q38 q39 q40
     let q42 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps)
     let q43 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q29
     let q44 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q23
     let q45 := RankCircuits.Cash.Proof.node q43 q42
     have q46 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q42 q43) (@RankCircuits.Cash.Proof.aj ℝ q5 q44 q45)
     have q47 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 a) (RankCircuits.Cash.Proof.normNeg q3 _ _ q32 q41) q46
     have q48 := fun (q37 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q3 a) => RankCircuits.Cash.Proof.certify _ _ _ _ q47 q37
     let q51 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps)
     let q52 := RankCircuits.Cash.Proof.node q30 q51
     let q54 := RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps
     have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q56 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) q55
     let q57 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q54
     have q58 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 a) q56 (@RankCircuits.Cash.Proof.ajs ℝ q5 q42 q57)
     have q60 := fun (q53 : max a 0 = a) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q58 q53
     have q62 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q56 (@RankCircuits.Cash.Proof.azl ℝ q5 q57)
     have q64 := fun (q61 : max a 0 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q62 q61
     have q65 := And.right (@RankCircuits.Cash.Rules.max_rule ℝ q5 a 0)
     have q68 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q69 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q70 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q69 q55 q40
     let q71 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q57
     have q72 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q68 q70) (@RankCircuits.Cash.Proof.azl ℝ q5 q71)
     have q74 := fun (q67 : q7 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q72 q67
     have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q9) rfl
     let q77 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9
     let q78 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14
     have q79 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q76 q11 (@RankCircuits.Cash.Proof.aj ℝ q5 q77 q78)
     have q80 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q68 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q8) q79
     have q81 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q82 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q9
     let q83 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14
     have q84 := @RankCircuits.Cash.Proof.both ℝ _ q77 q78 q82 q83 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q81 q15 q40
     have q85 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q80 q84) (@RankCircuits.Cash.Proof.right0 ℝ _ q82 q83 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q82)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ q83))
     have q87 := fun (q75 : q7 * q8 = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q85 q75
     have q88 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q5 q7)
     have q89 := Or.imp q74 q87 (And.right (And.right (And.right q88)))
     have q91 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl
     have q92 := And.left (@RankCircuits.Cash.Rules.max_rule ℝ q5 a 0)
     have q93 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q6 a _ q51 _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) q34 (@RankCircuits.Cash.Proof.aj ℝ _ _ q51)) q92
     have q94 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q91 q93 (@RankCircuits.Cash.Proof.right0 ℝ _ _ q51 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q51))
     have q95 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q40
     have q96 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 a) q95 (@RankCircuits.Cash.Proof.azr ℝ q5 q42)
     have q97 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q96 ha
     have q98 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q94 q97 (@RankCircuits.Cash.Proof.left1 ℝ _ _ q51 q42 _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
       (@RankCircuits.Cash.Proof.azr ℝ _ _))
     have q100 := fun (q90 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q71) => have q99 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q90 q98 (@RankCircuits.Cash.Proof.both ℝ _ _ q57 _ _ _ _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q54 _ _ (@Eq.refl Bool true)) q40) :); (RankCircuits.Cash.Proof.hfalse q99 :)
     have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q14) (@Eq.refl Bool true)
     have q102 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
     have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q102 rfl
     have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q9) (@Eq.refl Bool true)
     have q105 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q77
     have q106 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q82 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q77 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q77) q103 q104 q105
     have q107 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q77) q78
     have q108 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q106 q101 q107
     have q109 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q89 q100) q108
     have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q14) rfl
     have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q6 q9 q9 _ 1 1 (@RankCircuits.Cash.Proof.preB ℝ _ q8 _ _ _ 1 1 q102)) rfl
     let q113 := RankCircuits.Cash.Proof.pre q6 2 (RankCircuits.Cash.Proof.pre q8 2 RankCircuits.Cash.Proof.eps)
     let q114 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q113
     have q115 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q111 q112 (@RankCircuits.Cash.Proof.ajs ℝ q5 q83 q114)
     have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q102 rfl
     have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q14) (@Eq.refl Bool true)
     have q118 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q83
     have q119 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q83 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q83 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q83) q116 q117 q118
     have q120 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q114
     have q121 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q14 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     let q122 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q14
     have q123 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q114) q122
     have q124 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q120 q121 q123
     have q125 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q119 q115 q124
     have q126 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ q83 _ (@RankCircuits.Cash.Proof.normOne ℝ q5)
       (RankCircuits.Cash.Proof.normNeg _ _ _ q13 q15) (@RankCircuits.Cash.Proof.aj ℝ _ _ q83))) q125
     have q127 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q14 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q128 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q113 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q129 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q114 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q113) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q69 q128 q40
     have q130 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q129 q127 q40
     have q131 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) (RankCircuits.Cash.Proof.normNeg q2 _ _ q126 q130) (@RankCircuits.Cash.Proof.azl ℝ _ _)
     have q133 := fun (q110 : q2 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q131 q110
     have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q19) rfl
     have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q6 _ q19 q28 2 (@RankCircuits.Cash.Proof.preL ℝ _ q8 _ q19 q19 2 (@RankCircuits.Cash.Proof.epsL ℝ q5 q19))) rfl
     let q137 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19
     have q138 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q135 q136 (@RankCircuits.Cash.Proof.ajs ℝ q5 q137 q43)
     have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (RankCircuits.Cash.Proof.preL q6 _ _ _ 1 q20) rfl
     let q140 := RankCircuits.Cash.Proof.node q43 q137
     let q141 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q23
     have q142 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q138 q139 (@RankCircuits.Cash.Proof.ajs ℝ q5 q140 q141)
     have q143 := RankCircuits.Cash.Proof.normMul q2 _ _ _ _ q126 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q18) q142
     have q144 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q23 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q145 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q146 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q147 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q145 q146 q40
     have q148 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q144 q147 q40
     have q149 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q143 q148) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q151 := fun (q134 : q2 * q18 = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q149 q134
     have q152 := @And.right (0 ≤ q18 ∨ q2 < 0) ((q18 ≤ 0 ∨ 0 < q2) ∧ (0 < q18 ∨ q2 ≤ 0) ∧ (q18 < 0 ∨ 0 ≤ q2) ∧ (q2 = 0 ∨ q2 * q18 = 1)) (@RankCircuits.Cash.Rules.inv_rule ℝ q5 q2)
     have q153 := Or.imp q133 q151 (And.right (And.right (And.right q152)))
     let q155 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q14
     have q157 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q40
     have q158 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q8) q157 (@RankCircuits.Cash.Proof.azr ℝ q5 q77)
     have q160 := fun (q156 : 0 < q8) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q158 q156
     have q163 := fun (q161 : q7 ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q72 q161
     have q166 := fun (q164 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q71) => RankCircuits.Cash.Proof.hfalse (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ q71 _ _ q164 q98 (@RankCircuits.Cash.Proof.both ℝ _ _ q57 _ _ _ _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q54 _ _ (@Eq.refl Bool true)) q40))
     have q167 := Or.resolve_right (Or.imp q160 q163 (And.left (And.right q88))) q166
     have q168 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (Or.resolve_left q89 q100) q167 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q83 q77 _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ q82 q77 _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q9 _ _
       (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q118)
     have q169 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q168 q168 q125
     have q171 := fun (q154 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
       (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q113)) q155)) => have q170 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q154 q169 (@RankCircuits.Cash.Proof.both ℝ _ _ q155 _ q122 _ _ _
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q114 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q113 _ _ (@Eq.refl Bool true)) q40) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q14 _ _
       (@Eq.refl Bool true)) q40) :); (RankCircuits.Cash.Proof.hfalse q170 :)
     have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q23) rfl
     have q173 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q6 _ q9 q28 1 1 (@RankCircuits.Cash.Proof.preB ℝ _ q8 q19 _ q19 1 1 (@RankCircuits.Cash.Proof.epsR ℝ _ q19))) rfl
     have q174 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q172 q173 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q6 q28 q9 _ 2 1 (@RankCircuits.Cash.Proof.preB ℝ _ q8 q19 _ q19 2 1 (@RankCircuits.Cash.Proof.epsR ℝ _ q19))) rfl
     have q176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q6 q19 q9 _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q8 q19 _ q19 1 (@RankCircuits.Cash.Proof.epsR ℝ _ q19))) rfl
     have q177 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q175 q176 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q24)
     have q178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q29) rfl
     have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q19) rfl
     have q180 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q178 q179 (@RankCircuits.Cash.Proof.aj ℝ _ q30 _)
     let q181 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q19
     let q182 := RankCircuits.Cash.Proof.node q30 q181
     let q183 := RankCircuits.Cash.Proof.pre q8 3 q19
     let q184 := RankCircuits.Cash.Proof.pre q6 3 q183
     let q185 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q184
     let q186 := RankCircuits.Cash.Proof.node q24 q185
     have q187 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q180 q177 (@RankCircuits.Cash.Proof.ajs ℝ q5 q182 q186)
     have q188 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q23 (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
     let q189 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ q23
     have q190 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q188 (@RankCircuits.Cash.Proof.aj ℝ q5 q189 q185)
     have q191 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q29 (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) rfl
     let q192 := RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ q29
     have q193 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q191 (@RankCircuits.Cash.Proof.aj ℝ q5 q192 q181)
     let q194 := RankCircuits.Cash.Proof.node q189 q185
     have q195 := @RankCircuits.Cash.Proof.aj ℝ q5 q194 (RankCircuits.Cash.Proof.node q192 q181)
     have q196 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q190 q193 q195
     have q197 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q174 q187 q196
     have q198 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q119 q197 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q199 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q153 q171) q198
     have q200 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q23) rfl
     have q201 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q184) (@Eq.refl Bool true)
     let q202 := RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ q23
     let q203 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q184
     have q204 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q200 q201 (@RankCircuits.Cash.Proof.aj ℝ q5 q202 q203)
     have q205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q29) rfl
     have q206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q19) rfl
     have q207 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q205 q206 (@RankCircuits.Cash.Proof.aj ℝ _ _ q137)
     let q208 := RankCircuits.Cash.Proof.node q202 q203
     let q209 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ q29
     let q210 := RankCircuits.Cash.Proof.node q209 q137
     have q211 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q204 q207 (@RankCircuits.Cash.Proof.aj ℝ q5 q208 q210)
     have q212 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ (@RankCircuits.Cash.Proof.mulL ℝ _ _ q83 _ _ q78 _ q103 q101 (@RankCircuits.Cash.Proof.aj ℝ _ _ q78)) q211 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q213 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q14 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q214 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     have q215 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q77
     let q216 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q77
     have q217 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q77 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q216 q214 q215
     have q218 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q217 q213 (@RankCircuits.Cash.Proof.aj ℝ q5 q216 q155)
     let q219 := RankCircuits.Cash.Proof.node q216 q155
     have q220 := @RankCircuits.Cash.Proof.aj ℝ q5 q219 (RankCircuits.Cash.Proof.node q208 q210)
     have q221 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q218 q220
     have q222 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q109 (RankCircuits.Cash.Proof.heqMul _ _ _ q199 q212) q221
     have q223 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q9) rfl
     have q224 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q82
     have q225 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q82 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q82 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q82) q116 q223 q224
     have q226 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q54) rfl
     have q227 := RankCircuits.Cash.Proof.preR q6 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q9)
     have q228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q227 rfl
     let q229 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q54
     have q230 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q226 q228 (@RankCircuits.Cash.Proof.ajs ℝ q5 q229 q83)
     have q231 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q82) (RankCircuits.Cash.Proof.node q83 q229)
     have q232 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q225 q230 q231
     have q233 := RankCircuits.Cash.Proof.preB q6 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q9)
     have q234 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q233 rfl
     let q235 := RankCircuits.Cash.Proof.pre q6 2 q9
     let q236 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q235
     have q237 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q111 q234 (@RankCircuits.Cash.Proof.ajs ℝ q5 q83 q236)
     have q238 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q236
     let q239 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q236
     have q240 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q238 (@RankCircuits.Cash.Proof.aj ℝ q5 q239 q82)
     let q241 := RankCircuits.Cash.Proof.node q122 q229
     have q242 := @RankCircuits.Cash.Proof.left0 ℝ _ q83 q229 q83 q122 q241 q121 (@RankCircuits.Cash.Proof.aj ℝ q5 q122 q229)
     have q243 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q239 q82) q241
     have q244 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q240 q242 q243
     have q245 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q232 q237 q244
     have q246 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q89 q100) q245
     have q247 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q248 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q236
     let q249 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q236
     have q250 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q236 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q249 q247 q248
     have q251 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q250 (@RankCircuits.Cash.Proof.aj ℝ q5 q249 q82)
     let q252 := RankCircuits.Cash.Proof.node q249 q82
     have q253 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q251 (@RankCircuits.Cash.Proof.aj ℝ q5 q252 q241)
     let q254 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q23
     have q255 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q252 q241) (RankCircuits.Cash.Proof.node q254 q182)
     have q256 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q253 q255
     have q257 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q246 (Or.resolve_left q153 q171) q256
     have q258 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) q95 (@RankCircuits.Cash.Proof.azr ℝ q5 q229)
     have q259 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q258 (And.left q65)
     have q260 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q259 q167 q11
     have q261 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q233 rfl
     have q262 := RankCircuits.Cash.Proof.preR a _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q14)
     have q263 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q262 rfl
     let q264 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q235
     let q265 := RankCircuits.Cash.Proof.pre a 1 q14
     let q266 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q265
     have q267 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q261 q263 (@RankCircuits.Cash.Proof.aj ℝ q5 q264 q266)
     have q268 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q260 q93 q267
     have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q29) rfl
     have q270 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps)
     have q271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q270 rfl
     have q272 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q269 q271 (@RankCircuits.Cash.Proof.aj ℝ q5 q30 q51)
     have q273 := @RankCircuits.Cash.Proof.mulR ℝ _ q24 q52 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q24 q52 (RankCircuits.Cash.Proof.node q24 q52) q26 q272 (@RankCircuits.Cash.Proof.aj ℝ q5 q24 q52)
     have q274 := RankCircuits.Cash.Proof.preB q8 _ _ _ 1 2 (@RankCircuits.Cash.Proof.epsL ℝ q5 q19)
     have q275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 2 q274) rfl
     have q276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q262 rfl
     let q277 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q265
     have q278 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q275 q276 (@RankCircuits.Cash.Proof.ajs ℝ q5 q185 q277)
     have q279 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q27 q278 (@RankCircuits.Cash.Proof.ajs ℝ _ q30 _)
     let q280 := RankCircuits.Cash.Proof.node q277 q24
     have q281 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q24 q277) (@RankCircuits.Cash.Proof.aj ℝ q5 q280 q185)
     have q282 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q29 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     let q283 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q29
     have q284 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q282 (@RankCircuits.Cash.Proof.aj ℝ q5 q283 q51)
     let q285 := RankCircuits.Cash.Proof.node q283 q51
     have q286 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q280 q185) q285
     have q287 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q281 q284 q286
     have q288 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q273 q279 q287
     have q290 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q265 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q291 := @RankCircuits.Cash.Proof.right0 ℝ _ q277 q24 q266 RankCircuits.Cash.Proof.z q24 q290 (@RankCircuits.Cash.Proof.azl ℝ q5 q24)
     have q292 := @RankCircuits.Cash.Proof.right0 ℝ _ q280 q185 q266 q24 q186 q291 (@RankCircuits.Cash.Proof.aj ℝ q5 q24 q185)
     have q293 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.node q280 q185) q285 q266 q186 (RankCircuits.Cash.Proof.node q186 q285) q292 (@RankCircuits.Cash.Proof.aj ℝ q5 q186 q285)
     have q294 := @RankCircuits.Cash.Proof.aj ℝ q5 q264 (RankCircuits.Cash.Proof.node q186 q285)
     have q295 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q293 q294
     have q297 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q235 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q298 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q299 := @RankCircuits.Cash.Proof.left1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q236 q264 RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q297 q298
     have q300 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q82
     let q301 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q82
     have q302 := @RankCircuits.Cash.Proof.left0 ℝ _ q249 q82 q264 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q301 q299 q300
     have q303 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q302 (@RankCircuits.Cash.Proof.aj ℝ q5 q301 q241)
     have q304 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q29 (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨0, 3, 0⟩) rfl
     let q305 := RankCircuits.Cash.Proof.node q51 q181
     have q306 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q304 (@RankCircuits.Cash.Proof.ajs ℝ q5 q181 q51) (@RankCircuits.Cash.Proof.aj ℝ q5 q192 q305)
     let q307 := RankCircuits.Cash.Proof.node q192 q305
     have q308 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q190 q306 (@RankCircuits.Cash.Proof.aj ℝ q5 q194 q307)
     have q309 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q301 q241) (RankCircuits.Cash.Proof.node q194 q307)
     have q310 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q303 q308 q309
     have q312 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q313 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q312 q81 q40
     have q314 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q14 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q315 := @RankCircuits.Cash.Proof.right0 ℝ _ q122 q229 q155 RankCircuits.Cash.Proof.z q229 q314 (@RankCircuits.Cash.Proof.azl ℝ q5 q229)
     have q316 := @RankCircuits.Cash.Proof.both ℝ _ q216 q155 q301 q241 RankCircuits.Cash.Proof.z q229 q229 q313 q315 (@RankCircuits.Cash.Proof.azl ℝ q5 q229)
     have q317 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q23 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
     have q318 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q184 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q319 := @RankCircuits.Cash.Proof.both ℝ _ q202 q203 q189 q185 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q317 q318 q40
     have q320 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q29 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
     have q321 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q146 (@RankCircuits.Cash.Proof.azr ℝ q5 q51)
     have q322 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q320 q321 (@RankCircuits.Cash.Proof.azl ℝ q5 q51)
     have q323 := @RankCircuits.Cash.Proof.both ℝ _ q208 q210 q194 q307 RankCircuits.Cash.Proof.z q51 q51 q319 q322 (@RankCircuits.Cash.Proof.azl ℝ q5 q51)
     have q324 := @RankCircuits.Cash.Proof.both ℝ _ q219 (RankCircuits.Cash.Proof.node q208 q210) (RankCircuits.Cash.Proof.node q301 q241) (RankCircuits.Cash.Proof.node q194 q307) q229 q51 (RankCircuits.Cash.Proof.node q229 q51) q316 q323
       (@RankCircuits.Cash.Proof.aj ℝ q5 q229 q51)
     have q326 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q327 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q326 q33 q40
     let q331 := RankCircuits.Cash.Proof.node q42 q137
     have q332 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q137 q42) (@RankCircuits.Cash.Proof.aj ℝ q5 q209 q331)
     let q333 := RankCircuits.Cash.Proof.node q209 q331
     have q334 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q332 (@RankCircuits.Cash.Proof.aj ℝ q5 q208 q333)
     have q335 := @RankCircuits.Cash.Proof.aj ℝ q5 q219 (RankCircuits.Cash.Proof.node q208 q333)
     have q336 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q334 q335
     have q337 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q222 q97 q336
     have q338 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q33 q146 q40
     have q339 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q320 q338 q40
     have q340 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q319 q339 q40
     have q341 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q316 q340 (@RankCircuits.Cash.Proof.azr ℝ q5 q229)
     have q344 := fun (q50 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.node q24 q52)) => have q289 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q168 q50 q288 :);
       have q296 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q268 q289 q295 :);
       have q311 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q257 q296 q310 :);
       have q325 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q222 q311 q324 :); have q329 := (fun (q66 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq
       (RankCircuits.Cash.Proof.node q57 q42)) => have q328 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q66 q325 q327 :); (RankCircuits.Cash.Proof.hfalse q328 :) :); have q330 := (Or.resolve_left (Or.imp q60 q64
       (And.right q65)) q329 :); have q342 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q337 q311 q341 :);
       have q343 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q330 q342 q326 :); (RankCircuits.Cash.Proof.hfalse q343 :)
     have q346 := RankCircuits.Cash.Proof.preL a _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q9)
     have q347 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q346 rfl
     let q348 := RankCircuits.Cash.Proof.pre a 1 q9
     have q349 := @RankCircuits.Cash.Proof.aj ℝ q5 q78 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q348)
     have q350 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q11 q347 q349
     have q351 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q93 q167 q350
     have q352 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q6 q9 _ q28 1 (@RankCircuits.Cash.Proof.preB ℝ _ q8 _ q19 q19 1 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q19))) rfl
     let q353 := RankCircuits.Cash.Proof.pre q6 1 q28
     let q354 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q353
     have q355 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q26 q352 (@RankCircuits.Cash.Proof.aj ℝ q5 q24 q354)
     have q356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q6 _ _ _ 2 q274) rfl
     let q357 := RankCircuits.Cash.Proof.pre q6 2 q183
     let q358 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q357
     have q359 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q269 q356 (@RankCircuits.Cash.Proof.aj ℝ q5 q30 q358)
     have q360 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q24 q354) (RankCircuits.Cash.Proof.node q30 q358)
     have q361 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q355 q359 q360
     have q362 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q361 (@RankCircuits.Cash.Proof.mulR ℝ _ q24 q30 q83 q30 q185 _ q27 q275 (@RankCircuits.Cash.Proof.ajs ℝ _ q30 q185)) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q185 q30 _ _ _
       (@RankCircuits.Cash.Proof.left1 ℝ _ q24 q354 q185 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q354 q185) (@RankCircuits.Cash.Proof.aj ℝ _ q24 _)) (@RankCircuits.Cash.Proof.left0 ℝ _ q30 q358 q30 q283 _ q282
       (@RankCircuits.Cash.Proof.aj ℝ _ q283 q358)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q363 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q89 q100) q362
     have q364 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q23) rfl
     have q365 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q353) (@Eq.refl Bool true)
     let q366 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q353
     have q367 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q365 q201 (@RankCircuits.Cash.Proof.aj ℝ q5 q366 q203)
     let q368 := RankCircuits.Cash.Proof.node q366 q203
     have q369 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q364 q367 (@RankCircuits.Cash.Proof.aj ℝ q5 q44 q368)
     have q370 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q29) rfl
     have q371 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q357) (@Eq.refl Bool true)
     let q372 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q29
     let q373 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q357
     have q374 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q370 q371 (@RankCircuits.Cash.Proof.aj ℝ q5 q372 q373)
     have q375 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q44 q368) (RankCircuits.Cash.Proof.node q372 q373)
     have q376 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q369 q374 q375
     have q377 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q23 (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q378 := @RankCircuits.Cash.Proof.left1 ℝ _ q366 q203 q185 RankCircuits.Cash.Proof.z q366 q318 (@RankCircuits.Cash.Proof.azr ℝ q5 q366)
     let q379 := RankCircuits.Cash.Proof.node q254 q366
     have q380 := @RankCircuits.Cash.Proof.both ℝ _ q44 q368 q189 q185 q254 q366 q379 q377 q378 (@RankCircuits.Cash.Proof.aj ℝ q5 q254 q366)
     have q381 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q29 (⟨2, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 1, 0⟩) rfl
     let q382 := RankCircuits.Cash.Proof.node q373 q181
     have q383 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q381 (@RankCircuits.Cash.Proof.aj ℝ q5 q373 q181) (@RankCircuits.Cash.Proof.aj ℝ q5 q30 q382)
     let q384 := RankCircuits.Cash.Proof.node q30 q382
     have q385 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q380 q383 (@RankCircuits.Cash.Proof.aj ℝ q5 q379 q384)
     have q386 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q83) (RankCircuits.Cash.Proof.node q379 q384)
     have q387 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q385 q386
     have q388 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q363 q376) q199 q387
     have q389 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q23) rfl
     have q390 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q29) rfl
     have q391 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q390 q206 (@RankCircuits.Cash.Proof.aj ℝ q5 q43 q137)
     have q392 := @RankCircuits.Cash.Proof.mulL ℝ _ q254 q182 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q141 q140 (RankCircuits.Cash.Proof.node q141 q140) q389 q391 (@RankCircuits.Cash.Proof.aj ℝ q5 q141 q140)
     have q393 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q141 q140)
     have q394 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q103 q392 q393
     have q395 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q153 q171) q394
     have q396 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q6 q9 _ q28 1 1 (@RankCircuits.Cash.Proof.preB ℝ _ q8 _ q19 q19 1 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q19))) rfl
     have q397 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 2 q274) rfl
     have q398 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q262 rfl
     have q399 := @RankCircuits.Cash.Proof.mulR ℝ _ q43 q42 q83 q203 q266 (RankCircuits.Cash.Proof.node q266 q203) q397 q398 (@RankCircuits.Cash.Proof.ajs ℝ q5 q203 q266)
     have q400 := @RankCircuits.Cash.Proof.ajs ℝ q5 q43 (RankCircuits.Cash.Proof.node q266 q203)
     have q401 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q396 q399 q400
     have q402 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q23) rfl
     have q403 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q29) rfl
     have q404 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q270 rfl
     have q405 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q403 q404 (@RankCircuits.Cash.Proof.aj ℝ q5 q43 q42)
     have q406 := @RankCircuits.Cash.Proof.mulR ℝ _ q44 q45 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q44 q45 (RankCircuits.Cash.Proof.node q44 q45) q402 q405 (@RankCircuits.Cash.Proof.aj ℝ q5 q44 q45)
     let q407 := RankCircuits.Cash.Proof.node q266 q44
     have q408 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q44 q266) (@RankCircuits.Cash.Proof.aj ℝ q5 q407 q203)
     have q409 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q29 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q410 := @RankCircuits.Cash.Proof.left0 ℝ _ q43 q42 q43 q372 (RankCircuits.Cash.Proof.node q372 q42) q409 (@RankCircuits.Cash.Proof.aj ℝ q5 q372 q42)
     have q411 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q407 q203) (RankCircuits.Cash.Proof.node q372 q42)
     have q412 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q408 q410 q411
     have q413 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q406 q401 q412
     have q415 := RankCircuits.Cash.Proof.preR a _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q9)
     have q416 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q415 rfl
     let q417 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q348
     have q418 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q356 q416 (@RankCircuits.Cash.Proof.ajs ℝ q5 q358 q417)
     let q419 := RankCircuits.Cash.Proof.node q51 q358
     have q420 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q417 q30) q419
     have q421 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q30 q417) (@RankCircuits.Cash.Proof.aj ℝ q5 q51 q358) q420
     have q422 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q272 q418 q421
     have q423 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q355 q422 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q424 := RankCircuits.Cash.Proof.node q354 q185
     have q425 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q24 q277) (@RankCircuits.Cash.Proof.aj ℝ q5 q354 q185) (@RankCircuits.Cash.Proof.aj ℝ q5 q280 q424)
     let q426 := RankCircuits.Cash.Proof.node q417 q283
     have q427 := @RankCircuits.Cash.Proof.left1 ℝ _ q417 q30 q30 q283 q426 q282 (@RankCircuits.Cash.Proof.aj ℝ q5 q417 q283)
     have q428 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q427 (@RankCircuits.Cash.Proof.aj ℝ q5 q426 q419)
     have q429 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q280 q424) (RankCircuits.Cash.Proof.node q426 q419)
     have q430 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q425 q428 q429
     have q431 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q423 q279 q430
     have q432 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q89 q100) q431
     have q433 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q434 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q290 q433 q40
     have q435 := @RankCircuits.Cash.Proof.right1 ℝ _ q354 q185 q203 RankCircuits.Cash.Proof.z q354 q318 (@RankCircuits.Cash.Proof.azr ℝ q5 q354)
     have q436 := @RankCircuits.Cash.Proof.both ℝ _ q407 q203 q280 q424 RankCircuits.Cash.Proof.z q354 q354 q434 q435 (@RankCircuits.Cash.Proof.azl ℝ q5 q354)
     have q437 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q29 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q438 := @RankCircuits.Cash.Proof.right1 ℝ _ q417 q283 q372 RankCircuits.Cash.Proof.z q417 q437 (@RankCircuits.Cash.Proof.azr ℝ q5 q417)
     have q439 := @RankCircuits.Cash.Proof.right0 ℝ _ q51 q358 q42 RankCircuits.Cash.Proof.z q358 q33 (@RankCircuits.Cash.Proof.azl ℝ q5 q358)
     have q440 := @RankCircuits.Cash.Proof.both ℝ _ q372 q42 q426 q419 q417 q358 (RankCircuits.Cash.Proof.node q417 q358) q438 q439 (@RankCircuits.Cash.Proof.aj ℝ q5 q417 q358)
     have q441 := @RankCircuits.Cash.Proof.aj ℝ q5 q354 (RankCircuits.Cash.Proof.node q417 q358)
     have q442 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q436 q440 q441
     let q444 := RankCircuits.Cash.Proof.node q417 q43
     let q445 := RankCircuits.Cash.Proof.node q358 q137
     have q446 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q43 q417) (@RankCircuits.Cash.Proof.ajs ℝ q5 q137 q358) (@RankCircuits.Cash.Proof.aj ℝ q5 q444 q445)
     let q447 := RankCircuits.Cash.Proof.node q141 q354
     let q448 := RankCircuits.Cash.Proof.node q444 q445
     have q449 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q141 q354) q446 (@RankCircuits.Cash.Proof.aj ℝ q5 q447 q448)
     have q450 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q447 q448)
     have q451 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q449 q450
     have q453 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q83 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q83 q69
       (@RankCircuits.Cash.Proof.azl ℝ q5 q83)
     have q454 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q23 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q455 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q353 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q456 := @RankCircuits.Cash.Proof.both ℝ _ q254 q366 q141 q354 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q454 q455 q40
     have q457 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q39 (@RankCircuits.Cash.Proof.azr ℝ q5 q417)
     have q458 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q357 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q459 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q460 := @RankCircuits.Cash.Proof.both ℝ _ q373 q181 q358 q137 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q458 q459 q40
     have q461 := @RankCircuits.Cash.Proof.both ℝ _ q30 q382 q444 q445 q417 RankCircuits.Cash.Proof.z q417 q457 q460 (@RankCircuits.Cash.Proof.azr ℝ q5 q417)
     have q462 := @RankCircuits.Cash.Proof.both ℝ _ q379 q384 q447 q448 RankCircuits.Cash.Proof.z q417 q417 q456 q461 (@RankCircuits.Cash.Proof.azl ℝ q5 q417)
     have q463 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q83) (RankCircuits.Cash.Proof.node q379 q384) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q447 q448) q83 q417 (RankCircuits.Cash.Proof.node q83 q417) q453 q462 (@RankCircuits.Cash.Proof.aj ℝ q5 q83 q417)
     have q466 := fun (q345 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.node q44 q45)) => have q414 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q168 q345 q413 :);
       have q443 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q414 q432 q442 :); have q452 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q395 q443 q451 :);
       have q464 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q388 q452 q463 :);
       have q465 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q351 q464 (@RankCircuits.Cash.Proof.both ℝ _ q78 _ q83 q417 _ _ _ q15 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q348 _ _
       (@Eq.refl Bool true)) q40) :); (RankCircuits.Cash.Proof.hfalse q465 :)
     have q467 := fun (q1 : ¬a = q3) => have q49 := (Or.imp q36 q48 (RankCircuits.Cash.Proof.neCases _ _ _ q1) :); (Or.elim q49 q344 q466 :)
     exact Classical.byContradiction q467)

theorem geom_second (ha : 0 ≤ a) : (geom a).Mean (fun n => ((n:ℝ)-a)^2) (a*(a+1)) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one 2
    (show ‖ratio a‖ < 1 by simpa using ratio_lt a)
  have k : (geom a).Mean (fun n => ((n:ℝ)+2)*(n+1)) (2*(a+1)^2) := by
    simp only [Mean,geom]
    convert! h.mul_left (2*(1-ratio a)) using 1
    · ext n
      have eq : (n+2).choose 2 * 2 = (n+2)*(n+1) := by
        simpa [mul_comm] using (Nat.add_one_mul_choose_eq (n+1) 1).symm
      rw [← show (((n+2).choose 2:ℕ):ℝ)*2 = ((n:ℝ)+2)*(n+1) by exact_mod_cast eq]
      ring
    · rw [show 1-ratio a = 1/(a+1) by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := 1 - ratio a
                                       let q3 := a + 1
                                       let q4 := 1 / q3
                                       let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                       let q7 := q3⁻¹
                                       let q8 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
                                       have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q8) rfl
                                       have q10 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q7) q9
                                       have q11 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 1 q3) q10
                                       let q12 := max a 0
                                       let q13 := q12 + 1
                                       let q14 := q13⁻¹
                                       let q15 := RankCircuits.Cash.Proof.pre q14 1 RankCircuits.Cash.Proof.eps
                                       have q16 := RankCircuits.Cash.Proof.preL q12 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q15)
                                       have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 (@Eq.refl Bool true)
                                       have q18 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q12) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q14) q17
                                       have q19 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 q12 q13) q18
                                       let q20 := RankCircuits.Cash.Proof.pre q12 1 q15
                                       have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q22 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) (RankCircuits.Cash.Proof.normNeg _ _ _ q19 q21) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q25 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
                                       have q26 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q23 q24 q25
                                       have q27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q11 (RankCircuits.Cash.Proof.normNeg _ _ _ q22 q26) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q28 := fun (q5 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q2 q4) => RankCircuits.Cash.Proof.certify _ _ _ _ q27 q5
                                       have q30 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       let q31 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q20
                                       let q32 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                       let q33 := RankCircuits.Cash.Proof.node q31 q32
                                       have q34 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q33
                                       have q35 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q31 q32) q34
                                       have q36 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q22 (RankCircuits.Cash.Proof.normNeg _ _ _ q11 q30) q35
                                       have q37 := fun (q29 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q4 q2) => RankCircuits.Cash.Proof.certify _ _ _ _ q36 q29
                                       let q40 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q20
                                       let q41 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                       let q43 := RankCircuits.Cash.Proof.pre q12 1 RankCircuits.Cash.Proof.eps
                                       have q44 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q45 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q12) q44
                                       let q46 := RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps
                                       let q47 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q46
                                       let q48 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43
                                       have q49 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 a) q45 (@RankCircuits.Cash.Proof.aj ℝ q6 q47 q48)
                                       have q51 := fun (q42 : max a 0 = a) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q49 q42
                                       have q53 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q45 (@RankCircuits.Cash.Proof.azl ℝ q6 q48)
                                       have q55 := fun (q52 : max a 0 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q53 q52
                                       have q56 := And.right (@RankCircuits.Cash.Rules.max_rule ℝ q6 a 0)
                                       have q59 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) (@RankCircuits.Cash.Proof.normNeg ℝ _ q13 _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ q12 _ _ _ _
                                         (@RankCircuits.Cash.Proof.normAtom ℝ q6 q12) (@RankCircuits.Cash.Proof.normOne ℝ q6) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q48 _ _ _ q23 q44 q25))
                                         (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                       have q61 := fun (q58 : q13 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q59 q58
                                       have q63 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q12) (@RankCircuits.Cash.Proof.normOne ℝ q6) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                       have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q15) rfl
                                       let q65 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15
                                       have q66 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q64 q17 (@RankCircuits.Cash.Proof.aj ℝ q6 q65 q40)
                                       have q67 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q63 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q14) q66
                                       have q68 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       let q69 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q15
                                       have q70 := @RankCircuits.Cash.Proof.both ℝ _ q65 q40 q69 q31 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q68 q21 q25
                                       have q71 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) (RankCircuits.Cash.Proof.normNeg _ _ _ q67 q70) (@RankCircuits.Cash.Proof.right0 ℝ _ q69 q31 _ _ _
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ q69) (@RankCircuits.Cash.Proof.aj ℝ _ _ q31))
                                       have q73 := fun (q62 : q13 * q14 = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q71 q62
                                       have q74 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q6 q13)
                                       have q75 := Or.imp q61 q73 (And.right (And.right (And.right q74)))
                                       let q77 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q48
                                       have q78 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl
                                       have q79 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q25
                                       have q80 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 a) q79 (@RankCircuits.Cash.Proof.azr ℝ q6 q47)
                                       have q81 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q80 ha
                                       have q82 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q47
                                       have q83 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q78 q81 q82
                                       have q84 := And.left (@RankCircuits.Cash.Rules.max_rule ℝ q6 a 0)
                                       have q85 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q86 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 a) q85
                                       have q87 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q12) q86 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                       have q88 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q87 q84
                                       have q89 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q83 q88 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ q47 _ _ _ q85
                                         (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q91 := fun (q76 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q77) => have q90 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q76 q89
                                         (@RankCircuits.Cash.Proof.both ℝ _ _ q48 _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q43 _ _ (@Eq.refl Bool true)) q25) :);
                                         (RankCircuits.Cash.Proof.hfalse q90 :)
                                       have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q43) rfl
                                       have q93 := @RankCircuits.Cash.Proof.preR ℝ _ q12 q15 RankCircuits.Cash.Proof.eps q15 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q15)
                                       have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q93 (@Eq.refl Bool true)
                                       let q95 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                                       have q96 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q92 q94 (@RankCircuits.Cash.Proof.ajs ℝ q6 q95 q31)
                                       have q97 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
                                       have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
                                       have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q15) rfl
                                       have q100 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q69
                                       have q101 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q69 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                         (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q69 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q69) q98 q99 q100
                                       have q102 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q69) (RankCircuits.Cash.Proof.node q31 q95)
                                       have q103 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q101 q96 q102
                                       have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q20) rfl
                                       have q105 := RankCircuits.Cash.Proof.preB q12 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q15)
                                       have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q105 (@Eq.refl Bool true)
                                       let q107 := RankCircuits.Cash.Proof.pre q12 2 q15
                                       let q108 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q107
                                       have q109 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q104 q106 (@RankCircuits.Cash.Proof.ajs ℝ q6 q31 q108)
                                       have q110 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q108
                                       let q111 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q108
                                       have q112 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q110 (@RankCircuits.Cash.Proof.aj ℝ q6 q111 q69)
                                       have q113 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q20 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                       let q114 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q20
                                       have q115 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q113 (@RankCircuits.Cash.Proof.aj ℝ q6 q114 q95)
                                       have q116 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q111 q69) (RankCircuits.Cash.Proof.node q114 q95)
                                       have q117 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q112 q115 q116
                                       have q118 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q103 q109 q117
                                       have q119 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q75 q91) q118
                                       have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q20) rfl
                                       have q121 := RankCircuits.Cash.Proof.preR q14 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q46)
                                       have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q12 _ _ _ 1 q121) (@Eq.refl Bool true)
                                       have q123 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q120 q122 (@RankCircuits.Cash.Proof.ajs ℝ _ q40 _)
                                       have q124 := RankCircuits.Cash.Proof.preL a _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q8)
                                       have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q124 rfl
                                       let q126 := RankCircuits.Cash.Proof.pre a 1 q8
                                       let q127 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q126
                                       have q128 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q9 q125 (@RankCircuits.Cash.Proof.ajs ℝ q6 q41 q127)
                                       let q129 := RankCircuits.Cash.Proof.pre q14 1 q46
                                       let q130 := RankCircuits.Cash.Proof.pre q12 1 q129
                                       let q131 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q130
                                       let q132 := RankCircuits.Cash.Proof.node q131 q40
                                       let q133 := RankCircuits.Cash.Proof.node q127 q41
                                       have q134 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q123 q128 (@RankCircuits.Cash.Proof.aj ℝ q6 q132 q133)
                                       have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q97 rfl
                                       have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q46) rfl
                                       let q137 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q46
                                       have q138 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q137
                                       have q139 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q135 q136 q138
                                       let q140 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q137
                                       have q141 := @RankCircuits.Cash.Proof.aj ℝ q6 q140 (RankCircuits.Cash.Proof.node q132 q133)
                                       have q142 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q139 q134 q141
                                       let q144 := RankCircuits.Cash.Proof.node q108 q137
                                       have q145 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q23 (@RankCircuits.Cash.Proof.aj ℝ q6 q108 q137) (@RankCircuits.Cash.Proof.azl ℝ q6 q144)
                                       have q146 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q145 (@RankCircuits.Cash.Proof.aj ℝ q6 q144 q69)
                                       have q147 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q20 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       let q148 := RankCircuits.Cash.Proof.node q131 q31
                                       have q149 := @RankCircuits.Cash.Proof.right1 ℝ _ q131 q40 q114 q31 q148 q147 (@RankCircuits.Cash.Proof.aj ℝ q6 q131 q31)
                                       let q150 := RankCircuits.Cash.Proof.node q95 q41
                                       have q151 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q95 q41) (@RankCircuits.Cash.Proof.aj ℝ q6 q127 q150)
                                       let q152 := RankCircuits.Cash.Proof.node q127 q150
                                       have q153 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q149 q151 (@RankCircuits.Cash.Proof.aj ℝ q6 q148 q152)
                                       let q154 := RankCircuits.Cash.Proof.node q148 q152
                                       have q155 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q144 q69) q154
                                       have q156 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q146 q153 q155
                                       have q158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q20) rfl
                                       have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q15) rfl
                                       have q160 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q65
                                       have q161 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q69 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q65 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q65) q135 q159 q160
                                       have q162 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q65) q40
                                       have q163 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q161 q158 q162
                                       have q164 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q75 q91) q163
                                       have q166 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) (@RankCircuits.Cash.Proof.normNeg ℝ _ q3 _ q140 (@RankCircuits.Cash.Proof.normAdd ℝ _ a _ q47 _ _
                                         (@RankCircuits.Cash.Proof.normAtom ℝ q6 a) (@RankCircuits.Cash.Proof.normOne ℝ q6) (@RankCircuits.Cash.Proof.ajs ℝ _ q47 _)) (@RankCircuits.Cash.Proof.both ℝ _ _ q47 _ q137 _ _ _ q23 q85 q25))
                                         (@RankCircuits.Cash.Proof.azl ℝ q6 q140)
                                       have q168 := fun (q165 : q3 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q166 q165
                                       have q170 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ a _ q47 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 a) (@RankCircuits.Cash.Proof.normOne ℝ q6)
                                         (@RankCircuits.Cash.Proof.ajs ℝ _ q47 _)) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q7) q128
                                       have q171 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q126 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       let q172 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q126
                                       have q173 := @RankCircuits.Cash.Proof.both ℝ _ q127 q41 q172 q32 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q171 q30 q25
                                       have q174 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) (RankCircuits.Cash.Proof.normNeg _ _ _ q170 q173) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q176 := fun (q169 : q3 * q7 = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q174 q169
                                       have q177 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q6 q3)
                                       have q178 := Or.imp q168 q176 (And.right (And.right (And.right q177)))
                                       have q181 := fun (q179 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q140) => RankCircuits.Cash.Proof.hfalse (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ q140 _ _ q179 q83
                                         (@RankCircuits.Cash.Proof.both ℝ _ _ q137 _ q47 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q46 _ _ (@Eq.refl Bool true)) q25))
                                       have q182 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q12) q79 (@RankCircuits.Cash.Proof.azr ℝ q6 q95)
                                       have q183 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q182 (And.left q56)
                                       have q185 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q25
                                       have q186 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q14) q185 (@RankCircuits.Cash.Proof.azr ℝ q6 q65)
                                       have q188 := fun (q184 : 0 < q14) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q186 q184
                                       have q191 := fun (q189 : q13 ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q59 q189
                                       have q194 := fun (q192 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q77) => RankCircuits.Cash.Proof.hfalse (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ q77 _ _ q192 q89
                                         (@RankCircuits.Cash.Proof.both ℝ _ _ q48 _ q95 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q43 _ _ (@Eq.refl Bool true)) q25))
                                       have q195 := Or.resolve_right (Or.imp q188 q191 (And.left (And.right q74))) q194
                                       have q196 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q183 q195 q17
                                       have q197 := RankCircuits.Cash.Proof.preL q14 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q46)
                                       have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q12 _ _ _ 1 q197) (@Eq.refl Bool true)
                                       have q199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 rfl
                                       let q200 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q130
                                       let q201 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q107
                                       have q202 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q198 q199 (@RankCircuits.Cash.Proof.ajs ℝ q6 q200 q201)
                                       have q203 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q196 q88 q202
                                       have q204 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (Or.resolve_left q178 q181) q203 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q201 q200 _ _ _
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ q201) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q200) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q205 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q206 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q201 (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q201 q205 (@RankCircuits.Cash.Proof.azl ℝ q6 q201)
                                       have q207 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q65 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                         ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q201) q201 (RankCircuits.Cash.Proof.node q201 q65) q206 (@RankCircuits.Cash.Proof.aj ℝ q6 q201 q65)
                                       let q208 := RankCircuits.Cash.Proof.node q200 q40
                                       let q209 := RankCircuits.Cash.Proof.node q172 q32
                                       have q210 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q40 q200) (@RankCircuits.Cash.Proof.aj ℝ q6 q208 q209)
                                       have q211 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q201 q65) (RankCircuits.Cash.Proof.node q208 q209)
                                       have q212 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q207 q210 q211
                                       have q213 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q164 q204 q212
                                       have q214 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q107 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q215 := @RankCircuits.Cash.Proof.left0 ℝ _ q108 q137 q201 RankCircuits.Cash.Proof.z q137 q214 (@RankCircuits.Cash.Proof.azl ℝ q6 q137)
                                       have q216 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q217 := @RankCircuits.Cash.Proof.both ℝ _ q144 q69 q201 q65 q137 RankCircuits.Cash.Proof.z q137 q215 q216 (@RankCircuits.Cash.Proof.azr ℝ q6 q137)
                                       have q218 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q130 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q219 := @RankCircuits.Cash.Proof.both ℝ _ q131 q31 q200 q40 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q218 q24 q25
                                       have q220 := @RankCircuits.Cash.Proof.left1 ℝ _ q95 q41 q32 RankCircuits.Cash.Proof.z q95 q30 (@RankCircuits.Cash.Proof.azr ℝ q6 q95)
                                       have q221 := @RankCircuits.Cash.Proof.both ℝ _ q127 q150 q172 q32 RankCircuits.Cash.Proof.z q95 q95 q171 q220 (@RankCircuits.Cash.Proof.azl ℝ q6 q95)
                                       have q222 := @RankCircuits.Cash.Proof.both ℝ _ q148 q152 q208 q209 RankCircuits.Cash.Proof.z q95 q95 q219 q221 (@RankCircuits.Cash.Proof.azl ℝ q6 q95)
                                       have q223 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q144 q69) q154 (RankCircuits.Cash.Proof.node q201 q65) (RankCircuits.Cash.Proof.node q208 q209) q137 q95
                                         (RankCircuits.Cash.Proof.node q137 q95) q217 q222 (@RankCircuits.Cash.Proof.aj ℝ q6 q137 q95)
                                       have q225 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q226 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q85 q225 q25
                                       have q231 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q7) q185 (@RankCircuits.Cash.Proof.azr ℝ q6 q41)
                                       have q233 := fun (q230 : 0 < q7) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q231 q230
                                       have q236 := fun (q234 : q3 ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q166 q234
                                       have q239 := fun (q237 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q140) => RankCircuits.Cash.Proof.hfalse (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ q140 _ _ q237 q83
                                         (@RankCircuits.Cash.Proof.both ℝ _ _ q137 _ q47 _ _ _ q205 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q46 _ _ (@Eq.refl Bool true)) q25))
                                       have q240 := Or.resolve_right (Or.imp q233 q236 (And.left (And.right q177))) q239
                                       have q241 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q81 q240 q125
                                       have q242 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q241 q119 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q127 _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q114 q95 q127 _ _
                                         (@RankCircuits.Cash.Proof.aj ℝ _ q127 q95) (@RankCircuits.Cash.Proof.aj ℝ _ q114 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q243 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q12 _ _ _ 1 q197) rfl
                                       have q244 := @RankCircuits.Cash.Proof.hmul ℝ _ RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge q40 q47 q131 q196 q81 q243
                                       have q245 := @RankCircuits.Cash.Proof.right0 ℝ _ q40 q41 q131 q132 (RankCircuits.Cash.Proof.node q132 q41) (@RankCircuits.Cash.Proof.aj ℝ q6 q131 q40) (@RankCircuits.Cash.Proof.aj ℝ q6 q132 q41)
                                       have q246 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q132 q41)
                                       have q247 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q245 q246
                                       have q249 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q108 (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q108 q23 (@RankCircuits.Cash.Proof.azl ℝ q6 q108)
                                       have q250 := @RankCircuits.Cash.Proof.left0 ℝ _ q111 q69 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q108 (RankCircuits.Cash.Proof.node q108 q69) q249
                                         (@RankCircuits.Cash.Proof.aj ℝ q6 q108 q69)
                                       have q251 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q95 q41) (@RankCircuits.Cash.Proof.aj ℝ q6 q127 q150)
                                       have q252 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q149 q251 (@RankCircuits.Cash.Proof.aj ℝ q6 q148 q152)
                                       have q253 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q108 q69) q154
                                       have q254 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q250 q252 q253
                                       have q258 := fun (q39 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                         (RankCircuits.Cash.Proof.node q40 q41))) => have q143 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q83 q39 q142 :);
                                         have q157 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q119 q143 q156 :);
                                         have q224 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q157 q213 q223 :); have q228 := (fun
                                         (q57 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q47 q48)) =>
                                         have q227 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q57 q224 q226 :); (RankCircuits.Cash.Proof.hfalse q227 :) :); have q229 := (Or.resolve_left (Or.imp q51 q55
                                         (And.right q56)) q228 :); have q248 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q244 q39 q247 :);
                                         have q255 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q242 q248 q254 :);
                                         have q256 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q255 q213 (@RankCircuits.Cash.Proof.both ℝ _ _ q154 _ _ _ q95 q95
                                         (@RankCircuits.Cash.Proof.both ℝ _ q108 q69 q201 q65 _ _ _ q214 q216 q25) q222 (@RankCircuits.Cash.Proof.azl ℝ q6 q95)) :);
                                         have q257 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q229 q256 q225 :); (RankCircuits.Cash.Proof.hfalse q257 :)
                                       have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q46) rfl
                                       have q261 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q197 rfl
                                       let q262 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q129
                                       have q263 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q260 q261 (@RankCircuits.Cash.Proof.aj ℝ q6 q47 q262)
                                       have q264 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q43) rfl
                                       have q265 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q93 rfl
                                       have q266 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q69 q48 q48 q40 (RankCircuits.Cash.Proof.node q40 q48) q264 q265
                                         (@RankCircuits.Cash.Proof.ajs ℝ q6 q48 q40)
                                       have q267 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q47 q262) (RankCircuits.Cash.Proof.node q40 q48)
                                       have q268 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q263 q266 q267
                                       have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q12 _ _ _ 1 q197) rfl
                                       have q270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q105 rfl
                                       have q271 := @RankCircuits.Cash.Proof.mulR ℝ _ q47 q48 q31 q200 q201 (RankCircuits.Cash.Proof.node q201 q200) q269 q270 (@RankCircuits.Cash.Proof.ajs ℝ q6 q200 q201)
                                       let q272 := RankCircuits.Cash.Proof.node q201 q47
                                       have q273 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q47 q201) (@RankCircuits.Cash.Proof.aj ℝ q6 q272 q262)
                                       have q274 := @RankCircuits.Cash.Proof.left0 ℝ _ q40 q48 q200 q208 (RankCircuits.Cash.Proof.node q208 q48) (@RankCircuits.Cash.Proof.ajs ℝ q6 q40 q200) (@RankCircuits.Cash.Proof.aj ℝ q6 q208 q48)
                                       have q275 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q272 q262) (RankCircuits.Cash.Proof.node q208 q48)
                                       have q276 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q273 q274 q275
                                       have q277 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q268 q271 q276
                                       have q278 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q75 q91) q277
                                       have q279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q107) (@Eq.refl Bool true)
                                       have q280 := @RankCircuits.Cash.Proof.mulL ℝ _ q201 q47 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q108 q137 q144 q279 q136 (@RankCircuits.Cash.Proof.aj ℝ q6 q108 q137)
                                       have q281 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q129) (@Eq.refl Bool true)
                                       let q282 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q129
                                       have q283 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q280 q281 (@RankCircuits.Cash.Proof.aj ℝ q6 q144 q282)
                                       have q284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q130) (@Eq.refl Bool true)
                                       have q285 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q20) rfl
                                       have q286 := @RankCircuits.Cash.Proof.mulL ℝ _ q200 q40 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q131 q31 q148 q284 q285 (@RankCircuits.Cash.Proof.aj ℝ q6 q131 q31)
                                       have q287 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q43) rfl
                                       have q288 := @RankCircuits.Cash.Proof.mulL ℝ _ q208 q48 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q148 q95 (RankCircuits.Cash.Proof.node q148 q95) q286 q287
                                         (@RankCircuits.Cash.Proof.aj ℝ q6 q148 q95)
                                       have q289 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q283 q288 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q290 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q107) rfl
                                       have q291 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q201
                                       let q292 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q201
                                       have q293 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q108 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q201 q292 q135 q290 q291
                                       have q294 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q293 q159 (@RankCircuits.Cash.Proof.aj ℝ q6 q292 q65)
                                       have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q20) rfl
                                       have q296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q43) rfl
                                       have q297 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q295 q296 (@RankCircuits.Cash.Proof.aj ℝ _ _ q48)
                                       have q298 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q292 q65) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q20) q48)
                                       have q299 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q294 q297 q298
                                       have q300 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q215 q138
                                       let q301 := RankCircuits.Cash.Proof.node q282 q65
                                       have q302 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q300 (@RankCircuits.Cash.Proof.aj ℝ q6 q282 q65) (@RankCircuits.Cash.Proof.aj ℝ q6 q140 q301)
                                       have q303 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q20 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q304 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q303 (@RankCircuits.Cash.Proof.aj ℝ q6 q131 q40)
                                       have q305 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q304 q44 (@RankCircuits.Cash.Proof.azr ℝ q6 q132)
                                       have q306 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q140 q301) q132
                                       have q307 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q302 q305 q306
                                       have q308 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q278 q289) (RankCircuits.Cash.Proof.heqMul _ _ _ q119 q299) q307
                                       have q309 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q46) rfl
                                       have q310 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q98 q309 q82
                                       have q311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q8) rfl
                                       have q312 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q124 rfl
                                       have q313 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q47 q32 q32 q172 q209 q311 q312 (@RankCircuits.Cash.Proof.ajs ℝ q6 q32 q172)
                                       have q314 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q20) rfl
                                       have q315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q12 _ _ _ 1 q121) rfl
                                       let q316 := RankCircuits.Cash.Proof.node q200 q31
                                       have q317 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q47 q31 q31 q200 q316 q314 q315 (@RankCircuits.Cash.Proof.ajs ℝ q6 q31 q200)
                                       have q318 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q317 q313 (@RankCircuits.Cash.Proof.aj ℝ q6 q316 q209)
                                       have q319 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q47) (RankCircuits.Cash.Proof.node q316 q209)
                                       have q320 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q310 q318 q319
                                       have q322 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q218 q21 q25
                                       have q323 := @RankCircuits.Cash.Proof.right0 ℝ _ q316 q209 q132 RankCircuits.Cash.Proof.z q209 q322 (@RankCircuits.Cash.Proof.azl ℝ q6 q209)
                                       have q324 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q325 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q205 q324 q25
                                       have q326 := @RankCircuits.Cash.Proof.left0 ℝ _ q140 q301 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q47) RankCircuits.Cash.Proof.z q301 q325
                                         (@RankCircuits.Cash.Proof.azl ℝ q6 q301)
                                       have q327 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q326 q323 (@RankCircuits.Cash.Proof.aj ℝ q6 q301 q209)
                                       have q329 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q126) (@Eq.refl Bool true)
                                       have q330 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q8) rfl
                                       have q331 := @RankCircuits.Cash.Proof.mulL ℝ _ q172 q32 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q127 q41 q133 q329 q330 (@RankCircuits.Cash.Proof.aj ℝ q6 q127 q41)
                                       have q332 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q133
                                       have q333 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q209 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q133 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q133) q135 q331 q332
                                       have q334 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q178 q181) q333
                                       have q335 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (Or.resolve_left q75 q91) q334 (@RankCircuits.Cash.Proof.both ℝ _ _ q31 _ q133 q69 _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ q69 _ _ q69 q23
                                         (@RankCircuits.Cash.Proof.azl ℝ _ q69)) (@RankCircuits.Cash.Proof.aj ℝ _ q31 q133) (@RankCircuits.Cash.Proof.aj ℝ _ q69 _))
                                       have q336 := @RankCircuits.Cash.Proof.left1 ℝ _ q282 q65 q69 RankCircuits.Cash.Proof.z q282 q68 (@RankCircuits.Cash.Proof.azr ℝ q6 q282)
                                       have q337 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q126 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q338 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q339 := @RankCircuits.Cash.Proof.both ℝ _ q172 q32 q127 q41 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q337 q338 q25
                                       have q340 := @RankCircuits.Cash.Proof.right1 ℝ _ q31 q133 q209 RankCircuits.Cash.Proof.z q31 q339 (@RankCircuits.Cash.Proof.azr ℝ q6 q31)
                                       have q341 := @RankCircuits.Cash.Proof.both ℝ _ q301 q209 q69 (RankCircuits.Cash.Proof.node q31 q133) q282 q31 (RankCircuits.Cash.Proof.node q282 q31) q336 q340
                                         (@RankCircuits.Cash.Proof.aj ℝ q6 q282 q31)
                                       have q343 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q129 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q344 := @RankCircuits.Cash.Proof.both ℝ _ q262 q40 q282 q31 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q343 q21 q25
                                       have q345 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q121 rfl
                                       have q346 := @RankCircuits.Cash.Proof.mulL ℝ _ q137 q95 q65 q262 q40 (RankCircuits.Cash.Proof.node q262 q40) q345 q17 (@RankCircuits.Cash.Proof.aj ℝ q6 q262 q40)
                                       have q347 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q88 q195 q346
                                       have q349 := fun (q259 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q33)) =>
                                         have q321 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q83 q259 q320 :);
                                         have q328 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q308 q321 q327 :);
                                         have q342 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q328 q335 q341 :);
                                         have q348 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q347 q342 q344 :); (RankCircuits.Cash.Proof.hfalse q348 :)
                                       have q350 := fun (q1 : ¬q2 = q4) => have q38 := (Or.imp q28 q37 (RankCircuits.Cash.Proof.neCases _ _ _ q1) :); (Or.elim q38 q258 q349 :)
                                       exact Classical.byContradiction q350)]
      norm_num
      field_simp
  convert! (k.sub ((geom_first ha).scale (3+2*a))).add (mean_const _ (a^2-2)) using 1
  · ext; ring
  · ring

variable {I J : Type} [Fintype I] [Fintype J] {A : I → ℝ}

/-- Independent geometrics (not necessarily identically distributed!). -/
def iid (A : I → ℝ) := Die.pi (geom ∘ A)

theorem iid_first (h : ∀ i, 0 ≤ A i) (s : J → I) :
    (iid A).Mean (fun z => ∑ j, (z (s j):ℝ)) (∑ j, A (s j)) :=
  Mean.sum fun _ => at_mean (p := geom ∘ A) _ (geom_first (h _))

/-- Variance of sum on distinct coordinates. -/
theorem iid_second (h : ∀ i, 0 ≤ A i) {s : J → I} (inj : Function.Injective s) :
    (iid A).Mean (fun z => ((∑ j, (z (s j):ℝ)) - ∑ j, A (s j))^2)
      (∑ j, A (s j) * (A (s j)+1)) := by
  have zero (i : I) : (geom (A i)).Mean (fun n => (n:ℝ) - A i) 0 := by
    simpa using (geom_first (h i)).sub (mean_const _ (A i))
  have step (j k : J) : (iid A).Mean
      (fun z => ((z (s j):ℝ)-A (s j))*((z (s k):ℝ)-A (s k)))
      (if j=k then A (s j)*(A (s j)+1) else 0) := by
    split
    · subst k
      simpa only [pow_two,iid] using at_mean (p := geom ∘ A) _ (geom_second (h (s j)))
    · simpa [iid] using at2_mean (p := geom ∘ A) (inj.ne ‹_›) (zero (s j)) (zero (s k))
  simp only [←Finset.sum_sub_distrib, pow_two, Finset.sum_mul_sum]
  simpa using Mean.sum fun j => Mean.sum (step j)

/-- Total geometric tail. -/
theorem geom_tail (a : ℝ) (k : ℕ) :
    (geom a).Mean (fun n => if k ≤ n then 1 else 0) (ratio a ^ k) := by
  unfold Mean
  rw [←hasSum_nat_add_iff' k]
  have e : ∑ n ∈ Finset.range k,
      (geom a).w n * (if k ≤ n then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun n hn => by simp [(Finset.mem_range.mp hn).not_ge]
  rw [e]
  simpa [geom, pow_add, ←mul_assoc] using (geom a).total.mul_right (ratio a ^ k)

end Burke
end OAI.NumberTheory.EllipticRank.Apex
