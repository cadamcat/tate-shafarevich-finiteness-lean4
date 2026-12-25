-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Trace
public import OAI.NumberTheory.RankCircuits.Analytic.DES.Master

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Zeta Tally

private lemma log_error {a b : ℝ} (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) :
    log a - log b ≤ 2 * |a-b| := by
  rw [← log_div (by (set_option backward.isDefEq.respectTransparency false in
                     let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                     let q3 := Cash.Proof.pre a 1 Cash.Proof.eps
                     have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q4
                     have q6 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                     have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q5 q6
                     have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                     have q10 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) q9
                     have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     have q12 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                     have q13 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q2 2) q12
                     have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q13 q9
                     have q15 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                     have q16 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 1 2) q14) q15
                     have q17 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps)
                     have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q16 q17
                     have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 ha
                     have q20 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                     have q21 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q10 q19 (Cash.Proof.right0 _ _ _ _ _ q15 q20)
                     have q22 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q24 := fun (q1 : ¬a ≠ 0) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q7 (Classical.byContradiction q1) :); have q23 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q21 q22 :);
                       (Cash.Proof.hfalse q23 :)
                     exact Classical.byContradiction q24)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                let q3 := Cash.Proof.pre b 1 Cash.Proof.eps
                                                                have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q4
                                                                have q6 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                                                have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q5 q6
                                                                have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                have q10 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) q9
                                                                have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                have q12 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                have q13 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q2 2) q12
                                                                have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q13 q9
                                                                have q15 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                have q16 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 1 2) q14) q15
                                                                have q17 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps)
                                                                have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q16 q17
                                                                have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 hb
                                                                have q20 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                                                have q21 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q10 q19 (Cash.Proof.right0 _ _ _ _ _ q15 q20)
                                                                have q22 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                have q24 := fun (q1 : ¬b ≠ 0) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q7 (Classical.byContradiction q1) :);
                                                                  have q23 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q21 q22 :); (Cash.Proof.hfalse q23 :)
                                                                exact Classical.byContradiction q24))]
  apply (log_le_sub_one_of_pos (by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                    let q3 := Cash.Proof.pre b⁻¹ 1 Cash.Proof.eps
                                    have q4 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q3)
                                    have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4 rfl
                                    have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) (@Cash.Proof.normAtom ℝ q2 (b⁻¹)) q5
                                    have q7 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 q3) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q8 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 a b) q6) q7
                                    have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q8 (@Cash.Proof.azl ℝ _ _)
                                    have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                    have q12 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) q11
                                    have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    have q14 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                    have q15 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q2 2) q14
                                    have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q15 q11
                                    have q17 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                    have q18 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 1 2) q16) q17
                                    have q19 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps)
                                    have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q18 q19
                                    have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 ha
                                    have q22 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                    have q23 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q12 q21 (Cash.Proof.right0 _ _ _ _ _ q17 q22)
                                    have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                    have q26 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                    have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (b⁻¹)) q25 q26
                                    have q29 := fun (q24 : 0 < b⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 q24
                                    let q31 := Cash.Proof.pre b 1 Cash.Proof.eps
                                    have q32 := @Cash.Proof.cLeaf ℝ q2 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q32
                                    have q34 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q31)
                                    have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q33 q34
                                    have q37 := fun (q30 : b ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q35 q30
                                    have q38 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 b))
                                    have q40 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31)
                                    have q41 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ b _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q18 (@Cash.Proof.ajs ℝ _ _ _)) hb
                                    have q42 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q12 q41 (Cash.Proof.right0 _ _ _ _ _ q17 q40)
                                    have q43 := @Cash.Proof.cLeaf ℝ q2 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q45 := fun (q39 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q31)) => have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q39 q42 q43 :); (Cash.Proof.hfalse q44 :)
                                    have q46 := Or.resolve_right (Or.imp q29 q37 (And.left q38)) q45
                                    have q47 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q23 q46 q5
                                    have q48 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 q3) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q50 := fun (q1 : ¬0 < a / b) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 (Cash.Proof.negLT _ _ _ q1) :); have q49 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q10 q47 q48 :);
                                      (Cash.Proof.hfalse q49 :)
                                    exact Classical.byContradiction q50))).trans
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := |a - b|
   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q5 := Cash.Proof.pre b 1 Cash.Proof.eps
   have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q7 := Cash.Proof.pre a 1 Cash.Proof.eps
   have q8 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.both _ _ _ _ _ _ _ q6 q8 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ a b _ _ _ (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.normNeg ℝ _ b _ _ (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q9
   have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q10 (@Cash.Proof.ajs ℝ _ _ _)
   have q12 := And.left (And.right (@Cash.Rules.abs_rule ℝ q4 (a - b)))
   have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 q12
   have q15 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 b) q15
   let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
   have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q16 (@Cash.Proof.azl ℝ q4 q17)
   have q20 := fun (q14 : b = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q18 q14
   have q22 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre b⁻¹ 1 Cash.Proof.eps)
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL b _ _ _ 1 q22) rfl
   have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b) (@Cash.Proof.normAtom ℝ q4 (b⁻¹)) q23
   let q25 := Cash.Proof.pre b 1 (Cash.Proof.pre b⁻¹ 1 Cash.Proof.eps)
   have q26 := @Cash.Proof.cLeaf ℝ q4 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (Cash.Proof.normNeg _ _ _ q24 q26) (@Cash.Proof.aj ℝ _ _ _)
   have q29 := fun (q21 : b * b⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q27 q21
   have q30 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 b))
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q33 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q32
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q35 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q34
   have q36 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q35 q32
   have q37 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q38 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 1 2) q36) q37
   have q39 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps)
   have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b) q38 q39
   have q41 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q40 hb
   have q42 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
   have q43 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q33 q41 (Cash.Proof.right0 _ _ _ _ _ q37 q42)
   have q45 := fun (q31 : Cash.Proof.Holds Cash.Proof.Kind.eq q17) => have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q31 q43 q6 :); (Cash.Proof.hfalse q44 :)
   have q46 := Or.resolve_left (Or.imp q20 q29 (And.right (And.right q30))) q45
   have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q25) rfl
   have q48 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q25)
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) q48 rfl
   let q50 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
   let q51 := Cash.Proof.pre a 1 q25
   let q52 := Cash.Proof.leaf ⟨2, 0, 0⟩ q51
   have q53 := Cash.Proof.mulR _ _ _ _ _ _ q47 q49 (@Cash.Proof.ajs ℝ q4 q50 q52)
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q4 q7) rfl
   have q56 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q7)
   have q57 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q7)) (Cash.Proof.node q52 q50)
   have q58 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q54 q55 q56) q53 q57
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q60 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
   let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
   have q62 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q61
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q51) (@Eq.refl Bool true)
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q25) rfl
   let q65 := Cash.Proof.leaf ⟨0, 1, 0⟩ q51
   let q66 := Cash.Proof.leaf ⟨1, 0, 1⟩ q25
   have q67 := Cash.Proof.mulL _ _ _ _ _ _ q63 q64 (@Cash.Proof.aj ℝ q4 q65 q66)
   have q68 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q61) (Cash.Proof.node q65 q66)
   have q69 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q59 q60 q62) q67 q68
   have q70 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q46 q58) q69
   have q71 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (And.left (@Cash.Rules.abs_rule ℝ q4 (a - b)))
   have q72 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
   have q74 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q5)
   have q75 := Cash.Proof.hmul _ _ _ _ _ q41 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q72 q73 q74)
   let q76 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q76) rfl
   have q78 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q5)
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q78 rfl
   have q80 := Cash.Proof.mulR _ _ _ _ _ _ q77 q79 (@Cash.Proof.ajs ℝ _ _ _)
   have q81 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ q71 q75 q80
   have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q22) rfl
   have q83 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 a) (@Cash.Proof.normAtom ℝ q4 (b⁻¹)) q82
   have q84 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q85 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q4) q84
   have q86 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 a b) q83) q85 (@Cash.Proof.ajs ℝ _ _ _)
   have q87 := @Cash.Proof.cLeaf ℝ q4 q76 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q88 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q76) rfl
   have q89 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 q3) q88
   have q90 := Cash.Proof.normSub _ _ _ _ _ q86 (Cash.Proof.normNeg _ _ _ q89 q87) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
   have q93 := Cash.Proof.preR a _ _ _ 1 (Cash.Proof.preL b _ _ _ 1 q22)
   have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q93 rfl
   have q95 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q5)
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q95 rfl
   let q97 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
   let q98 := Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre q3 1 q5)
   have q99 := Cash.Proof.mulR _ _ _ _ _ _ q94 q96 (@Cash.Proof.aj ℝ q4 q97 q98)
   have q100 := @Cash.Proof.aj ℝ q4 q17 (Cash.Proof.node q97 q98)
   have q102 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q25) rfl
   have q103 := Cash.Proof.mulL _ _ _ _ _ _ q32 q102 (@Cash.Proof.aj ℝ _ _ _)
   have q104 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q17
   let q105 := Cash.Proof.leaf ⟨0, 1, 1⟩ q25
   let q106 := Cash.Proof.node q105 q98
   have q107 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q105 q98) (@Cash.Proof.aj ℝ q4 q97 q106)
   let q108 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q17
   have q109 := @Cash.Proof.aj ℝ q4 q108 (Cash.Proof.node q97 q106)
   have q111 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q3 1 q5) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q112 := @Cash.Proof.right1 ℝ _ q105 q98 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre q3 1 q5)) Cash.Proof.z q105 q111 (@Cash.Proof.azr ℝ q4 q105)
   let q113 := Cash.Proof.leaf ⟨0, 1, 0⟩ q76
   have q114 := Cash.Proof.left0 _ _ _ _ _ q112 (@Cash.Proof.aj ℝ q4 q105 q113)
   let q115 := Cash.Proof.node q105 q113
   have q116 := Cash.Proof.right1 _ _ _ _ _ q114 (@Cash.Proof.aj ℝ q4 q97 q115)
   have q117 := @Cash.Proof.aj ℝ q4 q108 (Cash.Proof.node q97 q115)
   have q119 := @Cash.Proof.cLeaf ℝ q4 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q120 := @Cash.Proof.cLeaf ℝ q4 q25 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q121 := @Cash.Proof.right0 ℝ _ q105 q113 q66 Cash.Proof.z q113 q120 (@Cash.Proof.azl ℝ q4 q113)
   have q122 := @Cash.Proof.both ℝ _ q65 q66 q97 q115 Cash.Proof.z q113 q113 q119 q121 (@Cash.Proof.azl ℝ q4 q113)
   have q123 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q124 := Cash.Proof.right0 _ _ _ _ _ q123 (@Cash.Proof.azl ℝ q4 q17)
   have q125 := Cash.Proof.left0 _ _ _ _ _ q124 (@Cash.Proof.aj ℝ q4 q17 q61)
   have q126 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q17 q61) q113
   have q129 := fun (q1 : ¬a / b - 1 ≤ 2 * q3) => have q91 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q90 (Cash.Proof.negLE _ _ _ q1) :); have q101 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q43 q91
     (Cash.Proof.mulR _ _ _ _ _ _ q92 q99 q100) :); have q110 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q46 q103) q101 (Cash.Proof.both _ _ _ _ _ _ _ q104 q107 q109) :);
     have q118 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q81 q110 (Cash.Proof.right1 _ _ _ _ _ q116 q117) :); have q127 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q70 q118
     (Cash.Proof.both _ _ _ _ _ _ _ q125 q122 q126) :); have q128 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q127 (@Cash.Proof.both ℝ _ _ _ _ q113 _ _ _ (@Cash.Proof.both ℝ _ _ _ q17 q61 _ _ _ q15 (@Cash.Proof.cLeaf ℝ _ q7 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q76 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q128 :)
   exact Classical.byContradiction q129)

set_option maxHeartbeats 4000000 in
lemma ph_error {a b j : ℝ} {z : ℂ} (hp : 0 < z.re) (hq : z.re < 1)
    (hb : 1 ≤ b) (hj : 2 ≤ j) (h : |a-b| ≤ exp (-3*j)) :
    ‖ph a⁻¹ z - ph b⁻¹ z‖ ≤ 8 * exp (-3*j/2) * √‖z‖ := by
  have sm := short_exp hj
  have ha : 1/2 ≤ a := by (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                           have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 5)
                           have q5 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 6⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q6 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 7) q5
                           have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 6⟩) (⟨1, 0, 6⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q6 q7
                           have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                           let q10 := Cash.Proof.pre (rexp (-3 * j)) 1 Cash.Proof.eps
                           have q11 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp (-3 * j))) q11
                           have q13 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 6⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
                           have q14 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 7) q8) q12 q13
                           have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 sm
                           let q16 := Cash.Proof.pre z.re 1 Cash.Proof.eps
                           have q17 := @Cash.Proof.cLeaf ℝ q3 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 z.re) q17
                           have q19 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
                           have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q18 q19
                           have q21 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20 hq
                           have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 13⟩) (⟨5, 0, 13⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 13⟩) (⟨0, 5, 13⟩) (@Cash.Proof.epsR ℝ q3 q16) rfl
                           have q24 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨5, 0, 13⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 5, 13⟩ q16)
                           have q25 := Cash.Proof.hmul _ _ _ _ _ q21 (@Cash.Proof.hpos ℝ q3 (⟨5, 0, 13⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q22 q23 q24)
                           let q26 := Cash.Proof.pre a 1 Cash.Proof.eps
                           have q27 := @Cash.Proof.cLeaf ℝ q3 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           let q28 := Cash.Proof.pre b 1 Cash.Proof.eps
                           have q29 := @Cash.Proof.cLeaf ℝ q3 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q30 := Cash.Proof.both _ _ _ _ _ _ _ q27 q29 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                           have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ a b _ _ _ (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.normNeg ℝ _ b _ _ (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                             (@Cash.Proof.aj ℝ _ _ _)) q30
                           have q32 := @Cash.Proof.cLeaf ℝ q3 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q33 := @Cash.Proof.cLeaf ℝ q3 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q34 := Cash.Proof.both _ _ _ _ _ _ _ q32 q33 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                           have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (|a - b|)) (Cash.Proof.normNeg _ _ _ q31 q34) (@Cash.Proof.aj ℝ _ _ _)
                           have q36 := And.right (And.right (@Cash.Rules.abs_rule ℝ q3 (a - b)))
                           have q37 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q35 (And.left q36)
                           have q38 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q25 q37 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                           have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                           have q40 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16)
                           have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 z.re) q39 q40
                           have q42 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q41 hp
                           have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 13⟩) (⟨5, 0, 13⟩) (@Cash.Proof.epsR ℝ q3 q16) rfl
                           have q44 := Cash.Proof.hmul _ _ _ _ _ q42 (@Cash.Proof.hpos ℝ q3 (⟨5, 0, 13⟩) rfl) q43
                           have q45 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre |a - b| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q46 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (|a - b|)) q45
                           let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                           have q48 := @Cash.Proof.ajs ℝ q3 q47 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |a - b| 1 Cash.Proof.eps))
                           have q49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp (-3 * j))) q46 q48
                           have q50 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q49 h
                           have q51 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q44 q50 (@Cash.Proof.right1 ℝ _ _ q47 _ _ _ (@Cash.Proof.aj ℝ _ _ q47) (@Cash.Proof.aj ℝ _ _ _))
                           have q52 := @Cash.Proof.cLeaf ℝ q3 q16 (⟨0, 5, 13⟩) (⟨5, 0, 13⟩) rfl
                           have q53 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨5, 0, 13⟩ q16) q47 (Cash.Proof.leaf ⟨0, 5, 13⟩ q16) Cash.Proof.z q47 q52 (@Cash.Proof.azl ℝ q3 q47)
                           have q54 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨5, 0, 13⟩ Cash.Proof.eps) q47
                           have q55 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨5, 0, 13⟩ Cash.Proof.eps)
                           have q56 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q45 q55) q53 q54
                           have q57 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨5, 0, 13⟩ Cash.Proof.eps) q47) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (Cash.Proof.leaf ⟨0, 1, 0⟩ q28))
                           have q58 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q38 q51 (Cash.Proof.left0 _ _ _ _ _ q56 q57)
                           have q59 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q60 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q59
                           have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q62 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q60 q61
                           have q63 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q27
                           have q64 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q26)
                           have q65 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 2) q62) q63 q64
                           have q67 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q68 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q67
                           have q69 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                           have q70 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 b) q68 q69
                           have q71 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q70 hb
                           have q72 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                           have q73 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q26) (Cash.Proof.leaf ⟨1, 0, 0⟩ q28)
                           have q74 := Cash.Proof.both _ _ _ _ _ _ _ q72 q73 (@Cash.Proof.aj ℝ _ _ _)
                           have q75 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨5, 0, 13⟩) (⟨0, 1, 1⟩) (⟨0, 1, 6⟩) rfl
                           have q76 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 6⟩ Cash.Proof.eps) q47
                           have q77 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨5, 0, 13⟩ Cash.Proof.eps) q47 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 6⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
                             ⟨0, 1, 6⟩ Cash.Proof.eps) q47) q75 q76
                           have q78 := @Cash.Proof.azr ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 6⟩ Cash.Proof.eps) q47)
                           have q81 := fun (q1 : ¬1 / 2 ≤ a) => have q66 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q65 (Cash.Proof.negLE _ _ _ q1) :); have q79 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q58
                             (Cash.Proof.hadd _ _ _ _ _ q66 q71 q74) (Cash.Proof.both _ _ _ _ _ _ _ q77 q30 q78) :); have q80 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15 q79 (@Cash.Proof.both ℝ _ _ _ _ q47 _ _ _
                             (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q10 _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q80 :)
                           exact Classical.byContradiction q81)
  let t := log b⁻¹
  let u := log b - log a
  have ht : t ≤ 0 := log_nonpos (by (set_option backward.isDefEq.respectTransparency false in
                                     let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                     have q4 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q3 b) (@Cash.Proof.normAtom ℝ q3 b) (@Cash.Proof.normAtom ℝ q3 (b⁻¹))
                                     have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                     let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b⁻¹ 1 Cash.Proof.eps)
                                     have q7 := Cash.Proof.normSub _ _ _ _ _ q4 q5 (@Cash.Proof.azr ℝ q3 q6)
                                     have q9 := fun (q2 : 0 ≤ b⁻¹) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 q2
                                     have q11 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 b) q11
                                     have q13 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                                     have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q12 q13
                                     have q16 := fun (q10 : b < 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 q10
                                     have q17 := Or.imp q9 q16 (And.left (@Cash.Rules.inv_rule ℝ q3 b))
                                     have q19 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre b⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (b⁻¹)) q19
                                     have q21 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b⁻¹ 1 Cash.Proof.eps))
                                     have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q20 q21
                                     have q26 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre z.re 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 z.re) q26
                                     have q28 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre z.re 1 Cash.Proof.eps))
                                     have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q27 q28
                                     have q30 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q29 hq
                                     have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                     have q32 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre z.re 1 Cash.Proof.eps))
                                     have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 z.re) q31 q32
                                     have q34 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q33 hp
                                     have q35 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q35
                                     have q37 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                     have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 b) q36 q37
                                     have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q38 hb
                                     have q40 := Cash.Proof.hadd _ _ _ _ _ q34 q39 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                     have q41 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q30 q40 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q35 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                                       (@Cash.Proof.azl ℝ _ _))
                                     have q42 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q44 := fun (q1 : ¬0 ≤ b⁻¹) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q22 (Cash.Proof.negLE _ _ _ q1) :); have q25 := (fun (q18 : Cash.Proof.Holds Cash.Proof.Kind.ge q6) =>
                                       Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q18 q23 q19) :); have q43 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_left q17 q25) q41 q42 :); (Cash.Proof.hfalse q43 :)
                                     exact Classical.byContradiction q44)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre z.re 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 z.re) q3
                                                                                have q5 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre z.re 1 Cash.Proof.eps))
                                                                                have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q4 q5
                                                                                have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q6 hq
                                                                                have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                have q9 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre z.re 1 Cash.Proof.eps))
                                                                                have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 z.re) q8 q9
                                                                                have q11 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q10 hp
                                                                                have q12 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q12
                                                                                let q14 := Cash.Proof.pre b 1 Cash.Proof.eps
                                                                                have q15 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q14) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                                have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q13 q15
                                                                                have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 hb
                                                                                have q18 := Cash.Proof.hadd _ _ _ _ _ q11 q17 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                                have q19 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q18 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q12 (@Cash.Proof.right0 ℝ _ _ _ _ _ _
                                                                                  (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _))
                                                                                have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q14) rfl
                                                                                have q21 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre b⁻¹ 1 Cash.Proof.eps)
                                                                                have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL b _ _ _ 1 q21) rfl
                                                                                have q23 := Cash.Proof.mulR _ _ _ _ _ _ q20 q22 (@Cash.Proof.ajs ℝ _ _ _)
                                                                                have q27 := @Cash.Proof.cLeaf ℝ q2 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q27
                                                                                have q29 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
                                                                                have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q28 q29
                                                                                have q32 := fun (q26 : b = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q30 q26
                                                                                have q34 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 (Cash.Proof.pre b⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q35 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ b _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) (@Cash.Proof.invOther ℝ _ b b _ _
                                                                                  (@Cash.Proof.normAtom ℝ q2 b) (@Cash.Proof.normAtom ℝ q2 b) (@Cash.Proof.normAtom ℝ _ _)) q22) q34
                                                                                have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q35 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have q38 := fun (q33 : b * b⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q36 q33
                                                                                have q39 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 b))
                                                                                have q41 := @Cash.Proof.cLeaf ℝ q2 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have q43 := fun (q40 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)) =>
                                                                                  have q42 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q40 q19 q41 :); (Cash.Proof.hfalse q42 :)
                                                                                have q44 := Or.resolve_left (Or.imp q32 q38 (And.right (And.right q39))) q43
                                                                                have q45 := Cash.Proof.hadd _ _ _ _ _ q44 q17 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q12 (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _))
                                                                                have q47 := fun (q1 : ¬b⁻¹ ≤ 1) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q13
                                                                                  (@Cash.Proof.ajs ℝ _ _ _)) (Cash.Proof.negLE _ _ _ q1) :); have q25 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q19 q24 q23 :);
                                                                                  have q46 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q25 q45 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q34 q41
                                                                                  (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q46 :)
                                                                                exact Classical.byContradiction q47))
  (suffices q0 : |u| ≤ 2 * rexp (-3 * j) → ‖ph a⁻¹ z - ph b⁻¹ z‖ ≤ 8 * rexp (-3 * j / 2) * √‖z‖ from (by
      set_option backward.isDefEq.respectTransparency false in
      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
      let q4 := rexp (-3 * j)
      let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
      let q7 := log b - log a
      let q8 := Cash.Proof.pre (log a) 1 Cash.Proof.eps
      have q9 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log a)) q9
      let q11 := Cash.Proof.pre (log b) 1 Cash.Proof.eps
      let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
      let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
      have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (log b)) q10 (@Cash.Proof.ajs ℝ q6 q12 q13)
      let q15 := Cash.Proof.pre |q7| 1 Cash.Proof.eps
      have q16 := @Cash.Proof.cLeaf ℝ q6 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (|q7|)) q16
      let q18 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
      let q19 := Cash.Proof.node q13 q18
      have q20 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q13 q18) (@Cash.Proof.aj ℝ q6 q19 q12)
      have q22 := fun (q5 : |q7| = q7) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q14 q17 q20) q5
      have q24 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      have q25 := @Cash.Proof.cLeaf ℝ q6 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q26 := Cash.Proof.both _ _ _ _ _ _ _ q24 q25 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
      let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
      let q28 := Cash.Proof.node q27 q18
      let q29 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
      have q30 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q27 q18) (@Cash.Proof.aj ℝ q6 q28 q29)
      have q31 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q14 q26) q17 q30
      have q33 := fun (q23 : |q7| = -q7) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q31 q23
      have q34 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q7))
      have q36 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      have q37 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q38 := Cash.Proof.both _ _ _ _ _ _ _ q36 q37 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
      have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ a b _ _ _ (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.normNeg ℝ _ b _ _ (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q38
      have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (|a - b|)) q39 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
      have q41 := And.left (And.right (@Cash.Rules.abs_rule ℝ q6 (a - b)))
      have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q40 q41
      have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q11) rfl
      have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q8) rfl
      have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q15) (@Eq.refl Bool true)
      let q46 := Cash.Proof.leaf ⟨0, 1, 1⟩ q15
      have q47 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 1⟩ q8) q46
      have q48 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q8) q46) (Cash.Proof.leaf ⟨1, 0, 1⟩ q11)
      have q49 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q44 q45 q47) q43 q48
      let q50 := b - a
      let q51 := Cash.Proof.pre |q50| 1 Cash.Proof.eps
      have q52 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q51) rfl
      have q53 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.normAtom ℝ q6 (|q50|)) q52
      have q54 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ q51) q27
      have q55 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q27 (Cash.Proof.leaf ⟨2, 0, 0⟩ q51)) q29
      have q56 := Cash.Proof.normSub _ _ _ _ _ q53 (Cash.Proof.normNeg _ _ _ q14 q26) (Cash.Proof.right0 _ _ _ _ _ q54 q55)
      have q58 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q59 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q6) q58
      let q60 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
      have q61 := @Cash.Proof.ajs ℝ q6 q60 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
      have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 b) q59 q61
      have q63 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q62 hb
      have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
      have q65 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q64
      have q66 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
      have q67 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 2) q66
      have q68 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) q67 q64
      have q69 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q70 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 b) q69
      let q71 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
      have q72 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q71
      have q73 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 1 2) q68) q70 q72
      have q75 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
      have q76 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q71
      have q78 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      have q79 := Cash.Proof.both _ _ _ _ _ _ _ q78 q69 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
      have q81 := fun (q57 : ¬1 / 2 ≤ b) => have q74 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q73 (Cash.Proof.negLE _ _ _ q57) :); have q77 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q65 q74
        (Cash.Proof.right0 _ _ _ _ _ q75 q76) :); have q80 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q63 q77 q79 :); (Cash.Proof.hfalse q80 :)
      have q82 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q56 (log_error (Classical.byContradiction q81) ha)
      have q83 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q11) rfl
      have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q8) rfl
      have q85 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q51) rfl
      have q86 := Cash.Proof.mulL _ _ _ _ _ _ q84 q85 (@Cash.Proof.aj ℝ _ _ _)
      let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
      have q88 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q8) q87) (Cash.Proof.leaf ⟨0, 1, 1⟩ q11)
      have q89 := Cash.Proof.hmul _ _ _ _ _ q82 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q86 q83 q88)
      let q90 := Cash.Proof.pre q4 1 Cash.Proof.eps
      have q91 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q90) (@Eq.refl Bool true)
      have q92 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.normAtom ℝ q6 q4) q91
      have q93 := @Cash.Proof.cLeaf ℝ q6 q90 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
      have q94 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (|q7|)) (Cash.Proof.normNeg _ _ _ q92 q93) (@Cash.Proof.aj ℝ _ _ _)
      have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q15) rfl
      have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q90) (@Eq.refl Bool true)
      let q98 := Cash.Proof.leaf ⟨0, 1, 0⟩ q90
      have q99 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 1⟩ q15) q98
      have q102 := @Cash.Proof.cLeaf ℝ q6 q11 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
      have q103 := @Cash.Proof.right1 ℝ _ q98 (Cash.Proof.leaf ⟨0, 1, 1⟩ q11) (Cash.Proof.leaf ⟨1, 0, 1⟩ q11) Cash.Proof.z q98 q102 (@Cash.Proof.azr ℝ q6 q98)
      have q104 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
      have q105 := @Cash.Proof.cLeaf ℝ q6 q15 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
      have q106 := @Cash.Proof.right1 ℝ _ q87 (Cash.Proof.leaf ⟨1, 0, 1⟩ q15) q46 Cash.Proof.z q87 q105 (@Cash.Proof.azr ℝ q6 q87)
      have q107 := Cash.Proof.both _ _ _ _ _ _ _ q104 q106 (@Cash.Proof.azl ℝ q6 q87)
      have q108 := Cash.Proof.both _ _ _ _ _ _ _ q107 q103 (@Cash.Proof.aj ℝ q6 q87 q98)
      let q110 := Cash.Proof.pre |a - b| 1 Cash.Proof.eps
      have q111 := @Cash.Proof.cLeaf ℝ q6 q110 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q112 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (|a - b|)) q111
      let q113 := Cash.Proof.leaf ⟨1, 0, 0⟩ q90
      let q114 := Cash.Proof.leaf ⟨0, 1, 0⟩ q110
      have q115 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q112 (@Cash.Proof.aj ℝ q6 q113 q114)
      have q116 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q115 h
      have q118 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 a) q37
      let q119 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
      have q120 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 b) q118 (@Cash.Proof.aj ℝ q6 q60 q119)
      have q121 := @Cash.Proof.cLeaf ℝ q6 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q122 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (|q50|)) q121
      let q123 := Cash.Proof.leaf ⟨0, 1, 0⟩ q51
      let q124 := Cash.Proof.node q60 q123
      have q125 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q60 q123) (@Cash.Proof.aj ℝ q6 q124 q119)
      have q127 := fun (q117 : |q50| = q50) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q120 q122 q125) q117
      have q129 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      have q130 := Cash.Proof.both _ _ _ _ _ _ _ q69 q129 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
      let q131 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
      have q132 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q71 q123) q131
      have q133 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q71 q123) q132
      have q134 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q120 q130) q122 q133
      have q136 := fun (q128 : |q50| = -q50) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q134 q128
      have q137 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q50))
      have q139 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 (a - b)))
      have q140 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (|a - b|)) (@Cash.Proof.normNeg ℝ _ _ _ _ q39 q130) (@Cash.Proof.right1 ℝ _ q71 q131 _ _ _
        (@Cash.Proof.ajs ℝ _ _ q131) (@Cash.Proof.aj ℝ _ q71 _))) (And.left q139)
      have q141 := @Cash.Proof.cLeaf ℝ q6 q110 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      have q142 := @Cash.Proof.left1 ℝ _ q113 q114 (Cash.Proof.leaf ⟨1, 0, 0⟩ q110) Cash.Proof.z q113 q141 (@Cash.Proof.azr ℝ q6 q113)
      have q143 := Cash.Proof.right1 _ _ _ _ _ q142 (@Cash.Proof.aj ℝ q6 q131 q113)
      have q144 := @Cash.Proof.aj ℝ q6 q71 (Cash.Proof.node q131 q113)
      have q145 := Cash.Proof.hadd _ _ _ _ _ q116 q140 (Cash.Proof.right1 _ _ _ _ _ q143 q144)
      have q151 := Cash.Proof.right1 _ _ _ _ _ q121 (@Cash.Proof.azr ℝ q6 q71)
      have q152 := @Cash.Proof.cLeaf ℝ q6 q90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      have q153 := @Cash.Proof.right0 ℝ _ q113 q114 q98 Cash.Proof.z q114 q152 (@Cash.Proof.azl ℝ q6 q114)
      have q154 := @Cash.Proof.right1 ℝ _ q131 (Cash.Proof.node q113 q114) q98 q114 (Cash.Proof.node q131 q114) q153 (@Cash.Proof.aj ℝ q6 q131 q114)
      have q155 := @Cash.Proof.aj ℝ q6 q71 (Cash.Proof.node q131 q114)
      have q160 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q110) rfl
      have q161 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.normAtom ℝ q6 (|a - b|)) q160
      have q162 := @Cash.Proof.cLeaf ℝ q6 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      have q163 := Cash.Proof.both _ _ _ _ _ _ _ q9 q162 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
      have q164 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q27 q29 _ (@Cash.Proof.normAtom ℝ q6 (log a)) (@Cash.Proof.normNeg ℝ _ _ q12 q29 (@Cash.Proof.normAtom ℝ q6 (log b)) q25) (@Cash.Proof.aj ℝ _ q27 q29)) q163
      have q165 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ q110) q12
      have q166 := @Cash.Proof.aj ℝ q6 q13 (Cash.Proof.node q12 (Cash.Proof.leaf ⟨2, 0, 0⟩ q110))
      have q167 := Cash.Proof.normSub _ _ _ _ _ q161 q164 (Cash.Proof.right1 _ _ _ _ _ q165 q166)
      have q168 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q167 (log_error ha (Classical.byContradiction q81))
      have q170 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q90) rfl
      have q171 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q110) rfl
      have q172 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ q90) (Cash.Proof.leaf ⟨0, 2, 0⟩ q110)
      have q173 := Cash.Proof.hmul _ _ _ _ _ q116 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q170 q171 q172)
      have q178 := fun (q1 : ¬|u| ≤ 2 * q4) => have q95 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q94 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q100 := (Cash.Proof.hmul _ _ _ _ _ q95 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl)
        (Cash.Proof.mulL _ _ _ _ _ _ q96 q97 q99) :); have q101 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q89 q100 (@Cash.Proof.both ℝ _ _ _ _ q98 _ _ _ (@Cash.Proof.left1 ℝ _ _ q87 _ _ _ (@Cash.Proof.aj ℝ _ q87 _)
        (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.ajs ℝ _ _ q98) (@Cash.Proof.aj ℝ _ _ _)) :); have q158 := (fun (q35 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q19 q12)) => have q109 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
        (Cash.Proof.heqMul _ _ _ q35 q49) q101 q108 :); have q146 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q109 q145 (@Cash.Proof.both ℝ _ q87 q98 q71 _ _ q131 _ (@Cash.Proof.ajs ℝ _ q87 q71)
        (@Cash.Proof.right1 ℝ _ q131 q113 q98 _ q131 (@Cash.Proof.cLeaf ℝ _ q90 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q131)) (@Cash.Proof.aj ℝ _ _ q131)) :); have q148 := (fun (q138 : Cash.Proof.Holds Cash.Proof.Kind.eq
        (Cash.Proof.node q124 q119)) => have q147 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q138 q146 (@Cash.Proof.both ℝ _ q124 q119 _ q131 _ _ _ (@Cash.Proof.both ℝ _ q60 q123 q71 q87 _ _ _ q69 (@Cash.Proof.cLeaf ℝ _ q51 _ _
        (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q129 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q147 :) :); have q149 := (Or.resolve_left (Or.imp q127 q136 (And.right q137)) q148 :);
        have q150 := (Cash.Proof.hadd _ _ _ _ _ q116 q149 (@Cash.Proof.right1 ℝ _ _ q131 _ _ _ (@Cash.Proof.ajs ℝ _ _ q131) (@Cash.Proof.aj ℝ _ _ _)) :); have q156 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q109 q150
        (Cash.Proof.both _ _ _ _ _ _ _ q151 q154 q155) :); have q157 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q42 q156 (@Cash.Proof.both ℝ _ q60 _ q71 _ _ _ _ q69 (@Cash.Proof.both ℝ _ q119 _ q131 q114 _ _ _ q129 q111
        (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q157 :) :); have q176 := (fun (q159 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q28 q29)) =>
        have q169 := (Cash.Proof.hadd _ _ _ _ _ q159 q95 (@Cash.Proof.both ℝ _ q28 q29 _ _ q27 _ _ (@Cash.Proof.left1 ℝ _ q27 q18 _ _ q27 (@Cash.Proof.cLeaf ℝ _ q15 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q27))
        (@Cash.Proof.ajs ℝ _ q29 _) (@Cash.Proof.aj ℝ _ q27 _)) :); have q174 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q169 q173 (@Cash.Proof.left1 ℝ _ q27 _ _ _ _ (@Cash.Proof.both ℝ _ _ q29 _ _ _ _ _
        (@Cash.Proof.cLeaf ℝ _ q90 _ _ (@Eq.refl Bool true)) (@Cash.Proof.aj ℝ _ q29 _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ q27 _)) :); have q175 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q168 q174
        (@Cash.Proof.both ℝ _ q13 _ q27 _ _ _ _ q24 (@Cash.Proof.both ℝ _ q12 _ q29 _ _ _ _ q25 (@Cash.Proof.cLeaf ℝ _ q110 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :);
        (Cash.Proof.hfalse q175 :) :); (Or.elim (Or.imp q22 q33 (And.right q34)) q158 q176 :)
      exact q0 (Classical.byContradiction q178)); intro hu)
  have cl : min 1 (|u| * ‖z‖) ≤ 2 * exp (-3*j/2) * √‖z‖ := by
    have e : exp (-3*j) = exp (-3*j/2) ^ 2 := by rw [sq,← exp_add,add_halves]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := min 1 (|u| * ‖z‖)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
     let q5 := rexp (-3 * j / 2)
     let q6 := √‖z‖
     let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q8 := @Cash.Proof.certify _ q7 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
       (exp_pos (-3 * j / 2))
     have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
       (And.left (Cash.Rules.realSqrt ‖z‖))
     have q10 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre q6 1 Cash.Proof.eps)
     have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q5 _ _ _ 1 q10) (@Eq.refl Bool true)
     let q12 := Cash.Proof.pre q5 1 Cash.Proof.eps
     have q13 := @Cash.Proof.normPowOne ℝ _ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (@Cash.Proof.normAtom ℝ q7 q5)
     have q14 := Cash.Proof.preB q5 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
     have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 (@Eq.refl Bool true)
     let q16 := rexp (-3 * j)
     let q17 := Cash.Proof.pre q16 1 Cash.Proof.eps
     have q18 := @Cash.Proof.cLeaf ℝ q7 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q16) q18
     have q20 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
     have q21 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q13 q15) q19 q20
     have q22 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q21 e
     let q23 := Cash.Proof.pre ‖z‖ 1 Cash.Proof.eps
     have q24 := Cash.Proof.preL q5 _ _ _ 2 (@Cash.Proof.epsL ℝ q7 q23)
     have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 (@Eq.refl Bool true)
     have q26 := Cash.Proof.preL q16 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q23)
     have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q26 rfl
     let q28 := Cash.Proof.pre q5 2 q23
     let q29 := Cash.Proof.pre q16 1 q23
     have q30 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (Cash.Proof.leaf ⟨0, 1, 0⟩ q29)
     have q31 := Cash.Proof.heqMul _ _ _ q22 (Cash.Proof.mulL _ _ _ _ _ _ q25 q27 q30)
     have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q28) (@Eq.refl Bool true)
     have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q29) (@Eq.refl Bool true)
     let q34 := Cash.Proof.leaf ⟨2, 0, 0⟩ q28
     let q35 := Cash.Proof.leaf ⟨0, 2, 0⟩ q29
     have q36 := Cash.Proof.mulL _ _ _ _ _ _ q32 q33 (@Cash.Proof.aj ℝ q7 q34 q35)
     have q37 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q12) (@Eq.refl Bool true)
     have q38 := @Cash.Proof.normMul ℝ _ 2 q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.leaf ⟨2, 0, 0⟩ q12) (@Cash.Proof.normNat ℝ q7 2) (@Cash.Proof.normAtom ℝ q7 q5) q37
     have q39 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL q5 _ _ _ 1 q10) rfl
     have q40 := Cash.Proof.normMul _ _ _ _ _ q38 (@Cash.Proof.normAtom ℝ q7 q6) q39
     let q41 := Cash.Proof.pre q5 1 (Cash.Proof.pre q6 1 Cash.Proof.eps)
     have q42 := @Cash.Proof.cLeaf ℝ q7 q41 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) (Cash.Proof.normNeg _ _ _ q40 q42) (@Cash.Proof.aj ℝ _ _ _)
     let q45 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q46 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q45)
     have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q5 _ _ _ 1 q46) (@Eq.refl Bool true)
     have q48 := Cash.Proof.preB q6 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
     have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (Cash.Proof.preB q5 _ _ _ 1 1 q48) (@Eq.refl Bool true)
     let q50 := Cash.Proof.pre q5 1 (Cash.Proof.pre q6 1 q45)
     let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ q50
     let q52 := Cash.Proof.pre q6 2 Cash.Proof.eps
     let q53 := Cash.Proof.pre q5 2 q52
     let q54 := Cash.Proof.leaf ⟨0, 2, 0⟩ q53
     have q55 := Cash.Proof.mulR _ _ _ _ _ _ q47 q49 (@Cash.Proof.ajs ℝ q7 q51 q54)
     have q58 := And.left (@Cash.Rules.min_rule ℝ q7 1 (|u| * ‖z‖))
     have q59 := @Cash.Proof.cLeaf ℝ q7 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q60 := Cash.Proof.leaf ⟨0, 1, 0⟩ q45
     have q61 := @Cash.Proof.normNeg ℝ _ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q45) q60 (@Cash.Proof.normAtom ℝ q7 q2) q59
     have q62 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q60
     have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) q61 q62
     have q64 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q63 q58
     have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q41) (@Eq.refl Bool true)
     have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q5 _ _ _ 1 q46) rfl
     let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
     let q68 := Cash.Proof.leaf ⟨0, 1, 0⟩ q50
     have q69 := Cash.Proof.mulR _ _ _ _ _ _ q65 q66 (@Cash.Proof.ajs ℝ q7 q67 q68)
     have q70 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q8 q9 q11) q64 q69
     have q71 := @Cash.Proof.cLeaf ℝ q7 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q72 := @Cash.Proof.left0 ℝ _ q51 q35 q68 Cash.Proof.z q35 q71 (@Cash.Proof.azl ℝ q7 q35)
     let q73 := Cash.Proof.node q35 q67
     have q74 := @Cash.Proof.right0 ℝ _ q68 q67 (Cash.Proof.node q51 q35) q35 q73 q72 (@Cash.Proof.aj ℝ q7 q35 q67)
     have q75 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q34 q54) q73
     have q78 := @Cash.Proof.cLeaf ℝ q7 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q79 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 ‖z‖) q78
     let q80 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
     have q81 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q79 (@Cash.Proof.azl ℝ q7 q80)
     have q83 := fun (q77 : ‖z‖ < 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q81 q77
     have q85 := @Cash.Proof.cLeaf ℝ q7 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
     have q87 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ q6 _ (@Cash.Proof.normAtom ℝ q7 q6)) q86
     have q88 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q23) (Cash.Proof.leaf ⟨0, 1, 0⟩ q52)
     have q89 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 ‖z‖) (Cash.Proof.normNeg _ _ _ q87 q85) q88
     have q91 := fun (q84 : q6 ^ 2 = ‖z‖) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q89 q84
     have q92 := And.left (And.right (And.right (Cash.Rules.realSqrt ‖z‖)))
     have q94 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q95 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q23)
     have q96 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 ‖z‖) q94 q95
     have q97 := @norm_nonneg ℂ SeminormedAddCommGroup.toSeminormedAddGroup z
     have q98 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q96 q97
     have q99 := @Cash.Proof.cLeaf ℝ q7 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q101 := fun (q93 : Cash.Proof.Holds Cash.Proof.Kind.gt q80) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q93 q98 q99)
     have q102 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q52) rfl
     have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q23) rfl
     have q104 := Cash.Proof.mulL _ _ _ _ _ _ q102 q103 (@Cash.Proof.aj ℝ _ _ q80)
     have q105 := Cash.Proof.heqMul _ _ _ (Or.resolve_left (Or.imp q83 q91 q92) q101) q104
     have q106 := Cash.Proof.preR q16 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q23)
     have q107 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q106 rfl
     have q108 := @Cash.Proof.preL ℝ _ q6 Cash.Proof.eps q17 q17 2 (@Cash.Proof.epsL ℝ q7 q17)
     have q109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q108 (@Eq.refl Bool true)
     let q110 := Cash.Proof.pre q6 2 q17
     let q111 := Cash.Proof.leaf ⟨0, 1, 0⟩ q110
     let q112 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
     have q113 := Cash.Proof.mulL _ _ _ _ _ _ q109 q107 (@Cash.Proof.ajs ℝ q7 q111 q112)
     have q114 := Cash.Proof.preR q5 _ _ _ 2 (@Cash.Proof.epsR ℝ q7 q52)
     have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q114 (@Eq.refl Bool true)
     have q116 := Cash.Proof.preR q5 _ _ _ 2 (@Cash.Proof.epsR ℝ q7 q23)
     have q117 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q116 (@Eq.refl Bool true)
     let q118 := Cash.Proof.leaf ⟨1, 0, 0⟩ q53
     let q119 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
     have q120 := Cash.Proof.mulL _ _ _ _ _ _ q115 q117 (@Cash.Proof.ajs ℝ q7 q118 q119)
     have q121 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q119 q118) (Cash.Proof.node q112 q111)
     have q122 := Cash.Proof.heqMul _ _ _ q105 (Cash.Proof.mulR _ _ _ _ _ _ q120 q113 q121)
     have q123 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q28) rfl
     have q124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q53) (@Eq.refl Bool true)
     let q125 := Cash.Proof.leaf ⟨0, 2, 0⟩ q28
     let q126 := Cash.Proof.leaf ⟨2, 0, 0⟩ q53
     have q127 := Cash.Proof.mulL _ _ _ _ _ _ q123 q124 (@Cash.Proof.aj ℝ q7 q125 q126)
     have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q29) rfl
     have q129 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q110) (@Eq.refl Bool true)
     let q130 := Cash.Proof.leaf ⟨2, 0, 0⟩ q29
     let q131 := Cash.Proof.leaf ⟨0, 2, 0⟩ q110
     have q132 := Cash.Proof.mulL _ _ _ _ _ _ q128 q129 (@Cash.Proof.aj ℝ q7 q130 q131)
     have q133 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q125 q126) (Cash.Proof.node q130 q131)
     have q134 := Cash.Proof.heqMul _ _ _ q122 (Cash.Proof.mulL _ _ _ _ _ _ q127 q132 q133)
     have q135 := @Cash.Proof.cLeaf ℝ q7 q28 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q136 := @Cash.Proof.cLeaf ℝ q7 q53 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q137 := @Cash.Proof.both ℝ _ q34 q54 q125 q126 Cash.Proof.z Cash.Proof.z Cash.Proof.z q135 q136 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q138 := @Cash.Proof.cLeaf ℝ q7 q29 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q139 := @Cash.Proof.left0 ℝ _ q35 q67 q130 Cash.Proof.z q67 q138 (@Cash.Proof.azl ℝ q7 q67)
     let q140 := Cash.Proof.node q67 q131
     have q141 := @Cash.Proof.right0 ℝ _ q130 q131 q73 q67 q140 q139 (@Cash.Proof.aj ℝ q7 q67 q131)
     have q142 := Cash.Proof.both _ _ _ _ _ _ _ q137 q141 (@Cash.Proof.azl ℝ q7 q140)
     let q144 := |log b - log a|
     have q145 := Cash.Proof.preL q144 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q23)
     have q146 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q145 rfl
     have q147 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q144) (@Cash.Proof.normAtom ℝ q7 ‖z‖) q146
     let q148 := Cash.Proof.pre q144 1 q23
     let q149 := Cash.Proof.leaf ⟨1, 0, 0⟩ q148
     have q150 := Cash.Proof.normSub _ _ _ _ _ q147 q61 (@Cash.Proof.ajs ℝ q7 q149 q60)
     have q151 := And.right (@Cash.Rules.min_rule ℝ q7 1 (|u| * ‖z‖))
     have q152 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q150 (And.left q151)
     have q153 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q17) rfl
     let q154 := Cash.Proof.leaf ⟨2, 0, 0⟩ q17
     have q155 := @Cash.Proof.normMul ℝ _ 2 q16 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) q154 (@Cash.Proof.normNat ℝ q7 2) (@Cash.Proof.normAtom ℝ q7 q16) q153
     let q156 := Cash.Proof.pre q144 1 Cash.Proof.eps
     have q157 := @Cash.Proof.cLeaf ℝ q7 q156 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q158 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q144) q157
     let q159 := Cash.Proof.leaf ⟨0, 1, 0⟩ q156
     have q160 := Cash.Proof.normSub _ _ _ _ _ q155 q158 (@Cash.Proof.ajs ℝ q7 q154 q159)
     have q161 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q160 hu
     have q162 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q145 rfl
     have q163 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q26 rfl
     let q164 := Cash.Proof.leaf ⟨0, 1, 0⟩ q148
     have q165 := Cash.Proof.mulL _ _ _ _ _ _ q162 q163 (@Cash.Proof.aj ℝ q7 q164 q130)
     have q166 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q152 (Cash.Proof.hmul _ _ _ _ _ q161 q98 q165) (@Cash.Proof.left1 ℝ _ q60 q149 _ q130 _ (@Cash.Proof.right0 ℝ _ q164 q130 q149 _ q130 (@Cash.Proof.cLeaf ℝ _ q148 _ _
       (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q130)) (@Cash.Proof.aj ℝ _ q60 q130))
     have q168 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q108 rfl
     have q169 := @Cash.Proof.preL ℝ _ q6 Cash.Proof.eps q156 q156 2 (@Cash.Proof.epsL ℝ q7 q156)
     have q170 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q169 (@Eq.refl Bool true)
     let q171 := Cash.Proof.pre q6 2 q156
     let q172 := Cash.Proof.leaf ⟨1, 0, 0⟩ q171
     have q173 := Cash.Proof.mulR _ _ _ _ _ _ q170 q168 (@Cash.Proof.ajs ℝ q7 q172 q131)
     have q174 := Cash.Proof.preR q144 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q23)
     have q175 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q174 rfl
     have q176 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) q106 rfl
     let q177 := Cash.Proof.node q164 q130
     have q178 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q156) (Cash.Proof.leaf ⟨0, 2, 0⟩ q17) q80 q164 q130 q177 q175 q176 (@Cash.Proof.aj ℝ q7 q164 q130)
     have q179 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.node q131 q172) q177
     have q180 := Cash.Proof.heqMul _ _ _ q105 (Cash.Proof.mulL _ _ _ _ _ _ q173 q178 q179)
     have q181 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q148) (@Eq.refl Bool true)
     have q182 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q29) rfl
     let q183 := Cash.Proof.node q149 q35
     have q184 := @Cash.Proof.mulL ℝ _ q164 q130 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q149 q35 q183 q181 q182 (@Cash.Proof.aj ℝ q7 q149 q35)
     have q185 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q110) rfl
     have q186 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q171) (@Eq.refl Bool true)
     let q187 := Cash.Proof.leaf ⟨2, 0, 0⟩ q110
     let q188 := Cash.Proof.leaf ⟨0, 1, 0⟩ q171
     have q189 := Cash.Proof.mulL _ _ _ _ _ _ q185 q186 (@Cash.Proof.aj ℝ q7 q187 q188)
     have q190 := @Cash.Proof.aj ℝ q7 q183 (Cash.Proof.node q187 q188)
     have q191 := Cash.Proof.heqMul _ _ _ q180 (Cash.Proof.mulL _ _ _ _ _ _ q184 q189 q190)
     let q192 := Cash.Proof.pre (log b) 1 Cash.Proof.eps
     have q193 := Cash.Proof.preL q6 _ _ _ 2 (@Cash.Proof.epsL ℝ q7 q192)
     have q194 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q193 rfl
     let q195 := Cash.Proof.pre q6 2 q192
     let q196 := Cash.Proof.leaf ⟨0, 1, 0⟩ q195
     have q197 := Cash.Proof.mulR _ _ _ _ _ _ q194 q170 (@Cash.Proof.ajs ℝ q7 q196 q172)
     have q198 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (log a) 1 Cash.Proof.eps)
     have q199 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q6 _ _ _ 2 q198) rfl
     let q200 := Cash.Proof.pre q6 2 (Cash.Proof.pre (log a) 1 Cash.Proof.eps)
     let q201 := Cash.Proof.leaf ⟨1, 0, 0⟩ q200
     have q202 := @Cash.Proof.aj ℝ q7 q201 (Cash.Proof.node q172 q196)
     have q203 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL ‖z‖ _ _ _ 1 q198) rfl
     have q204 := Cash.Proof.preL ‖z‖ _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q192)
     have q205 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q204 rfl
     have q206 := Cash.Proof.mulR _ _ _ _ _ _ q205 q175 (@Cash.Proof.ajs ℝ _ _ q164)
     let q207 := Cash.Proof.pre ‖z‖ 1 (Cash.Proof.pre (log a) 1 Cash.Proof.eps)
     let q208 := Cash.Proof.leaf ⟨0, 1, 0⟩ q207
     let q209 := Cash.Proof.pre ‖z‖ 1 q192
     let q210 := Cash.Proof.leaf ⟨1, 0, 0⟩ q209
     have q211 := @Cash.Proof.ajs ℝ q7 q208 (Cash.Proof.node q164 q210)
     have q212 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q199 q197 q202) (Cash.Proof.mulR _ _ _ _ _ _ q203 q206 q211) (@Cash.Proof.both ℝ _ q201 _ _ q208 _ _ _ (@Cash.Proof.right0 ℝ _ q164 q210 q201 _ _
       (@Cash.Proof.aj ℝ _ q201 q164) (@Cash.Proof.aj ℝ _ _ q210)) (@Cash.Proof.left1 ℝ _ q172 q196 q208 _ _ (@Cash.Proof.ajs ℝ _ q196 q208) (@Cash.Proof.aj ℝ _ q172 _)) (@Cash.Proof.aj ℝ _ _ _))
     have q213 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q209) rfl
     have q214 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q200) (@Eq.refl Bool true)
     have q215 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q148) rfl
     let q216 := Cash.Proof.leaf ⟨1, 0, 1⟩ q200
     let q217 := Cash.Proof.leaf ⟨0, 1, 1⟩ q148
     have q218 := Cash.Proof.mulL _ _ _ _ _ _ q214 q215 (@Cash.Proof.aj ℝ q7 q216 q217)
     let q219 := Cash.Proof.leaf ⟨1, 0, 1⟩ q209
     have q220 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q216 q217) q219
     have q221 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q171) rfl
     have q222 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q207) rfl
     have q223 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q195) (@Eq.refl Bool true)
     let q224 := Cash.Proof.leaf ⟨0, 1, 1⟩ q207
     let q225 := Cash.Proof.leaf ⟨0, 1, 1⟩ q195
     have q226 := Cash.Proof.mulL _ _ _ _ _ _ q222 q223 (@Cash.Proof.aj ℝ q7 q224 q225)
     let q227 := Cash.Proof.leaf ⟨1, 0, 1⟩ q171
     let q228 := Cash.Proof.node q224 q225
     have q229 := Cash.Proof.mulL _ _ _ _ _ _ q221 q226 (@Cash.Proof.aj ℝ q7 q227 q228)
     have q230 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q218 q213 q220) q229 (@Cash.Proof.aj ℝ _ _ _)
     have q231 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q105 q212) q230
     have q232 := @Cash.Proof.aLeaf ℝ q7 q148 (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     let q233 := Cash.Proof.leaf ⟨1, 0, 1⟩ q148
     have q234 := Cash.Proof.left0 _ _ _ _ _ q232 (@Cash.Proof.aj ℝ q7 q233 q35)
     let q235 := Cash.Proof.node q233 q35
     have q236 := Cash.Proof.right1 _ _ _ _ _ q234 (@Cash.Proof.aj ℝ q7 q216 q235)
     let q237 := Cash.Proof.node q216 q235
     have q238 := Cash.Proof.right0 _ _ _ _ _ q236 (@Cash.Proof.aj ℝ q7 q237 q219)
     have q239 := @Cash.Proof.aLeaf ℝ q7 q171 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     let q240 := Cash.Proof.leaf ⟨0, 1, 1⟩ q171
     have q241 := Cash.Proof.left1 _ _ _ _ _ q239 (@Cash.Proof.aj ℝ q7 q187 q240)
     let q242 := Cash.Proof.node q187 q240
     have q243 := Cash.Proof.right0 _ _ _ _ _ q241 (@Cash.Proof.aj ℝ q7 q242 q228)
     let q244 := Cash.Proof.node q237 q219
     let q245 := Cash.Proof.node q242 q228
     have q246 := Cash.Proof.both _ _ _ _ _ _ _ q238 q243 (@Cash.Proof.aj ℝ q7 q244 q245)
     have q247 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q169 rfl
     let q248 := Cash.Proof.node q188 q196
     have q249 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q192) q159 (Cash.Proof.leaf ⟨1, 0, 0⟩ q52) q196 q188 q248 q194 q247 (@Cash.Proof.ajs ℝ q7 q196 q188)
     have q250 := Cash.Proof.mulR _ _ _ _ _ _ q199 q249 (@Cash.Proof.aj ℝ q7 q201 q248)
     have q251 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q174 rfl
     let q252 := Cash.Proof.node q149 q210
     have q253 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q192) q159 q80 q210 q149 q252 q205 q251 (@Cash.Proof.ajs ℝ q7 q210 q149)
     have q254 := Cash.Proof.mulR _ _ _ _ _ _ q203 q253 (@Cash.Proof.ajs ℝ q7 q208 q252)
     let q255 := Cash.Proof.node q201 q149
     have q256 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q201 q149) (@Cash.Proof.aj ℝ q7 q255 q210)
     let q257 := Cash.Proof.node q208 q196
     have q258 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q196 q208) (@Cash.Proof.aj ℝ q7 q188 q257)
     have q259 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q255 q210) (Cash.Proof.node q188 q257)
     have q260 := Cash.Proof.mulL _ _ _ _ _ _ q250 q254 (Cash.Proof.both _ _ _ _ _ _ _ q256 q258 q259)
     have q261 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q209) rfl
     have q262 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q200) rfl
     have q263 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q148) rfl
     let q264 := Cash.Proof.leaf ⟨0, 1, 1⟩ q200
     have q265 := Cash.Proof.mulL _ _ _ _ _ _ q262 q263 (@Cash.Proof.aj ℝ q7 q264 q217)
     let q266 := Cash.Proof.node q264 q217
     let q267 := Cash.Proof.leaf ⟨0, 1, 1⟩ q209
     have q268 := Cash.Proof.mulL _ _ _ _ _ _ q265 q261 (@Cash.Proof.aj ℝ q7 q266 q267)
     have q269 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q171) rfl
     have q270 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q207) rfl
     have q271 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q195) rfl
     let q272 := Cash.Proof.leaf ⟨1, 0, 1⟩ q207
     let q273 := Cash.Proof.leaf ⟨1, 0, 1⟩ q195
     have q274 := Cash.Proof.mulL _ _ _ _ _ _ q270 q271 (@Cash.Proof.aj ℝ q7 q272 q273)
     let q275 := Cash.Proof.node q272 q273
     have q276 := Cash.Proof.mulL _ _ _ _ _ _ q269 q274 (@Cash.Proof.aj ℝ q7 q227 q275)
     let q277 := Cash.Proof.node q266 q267
     let q278 := Cash.Proof.node q227 q275
     have q279 := Cash.Proof.mulL _ _ _ _ _ _ q268 q276 (@Cash.Proof.aj ℝ q7 q277 q278)
     have q280 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q105 q260) q279
     have q281 := @Cash.Proof.cLeaf ℝ q7 q200 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q282 := @Cash.Proof.cLeaf ℝ q7 q148 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q283 := @Cash.Proof.left0 ℝ _ q233 q35 q217 Cash.Proof.z q35 q282 (@Cash.Proof.azl ℝ q7 q35)
     have q284 := @Cash.Proof.both ℝ _ q216 q235 q264 q217 Cash.Proof.z q35 q35 q281 q283 (@Cash.Proof.azl ℝ q7 q35)
     have q285 := @Cash.Proof.cLeaf ℝ q7 q209 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q286 := @Cash.Proof.both ℝ _ q237 q219 q266 q267 q35 Cash.Proof.z q35 q284 q285 (@Cash.Proof.azr ℝ q7 q35)
     have q287 := @Cash.Proof.cLeaf ℝ q7 q171 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q288 := @Cash.Proof.left1 ℝ _ q187 q240 q227 Cash.Proof.z q187 q287 (@Cash.Proof.azr ℝ q7 q187)
     have q289 := @Cash.Proof.cLeaf ℝ q7 q207 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q290 := @Cash.Proof.cLeaf ℝ q7 q195 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q291 := @Cash.Proof.both ℝ _ q224 q225 q272 q273 Cash.Proof.z Cash.Proof.z Cash.Proof.z q289 q290 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q292 := @Cash.Proof.both ℝ _ q242 q228 q227 q275 q187 Cash.Proof.z q187 q288 q291 (@Cash.Proof.azr ℝ q7 q187)
     have q293 := @Cash.Proof.both ℝ _ q244 q245 q277 q278 q35 q187 (Cash.Proof.node q35 q187) q286 q292 (@Cash.Proof.aj ℝ q7 q35 q187)
     have q294 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ (Cash.Proof.hadd _ _ _ _ _ q191 q231 q246) q280 q293
     have q296 := @Cash.Proof.aLeaf ℝ q7 q41 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
     have q297 := @Cash.Proof.cLeaf ℝ q7 q110 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q298 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q41)
     have q300 := @Cash.Proof.cLeaf ℝ q7 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q302 := fun (q1 : ¬q2 ≤ 2 * q5 * q6) => have q44 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q43 (@Cash.Proof.negLE ℝ _ q2 _ q1) :); have q56 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _
       (Cash.Proof.hmul _ _ _ _ _ q8 q9 q11) q44 q55 :); have q57 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q31 q36) q56 (@Cash.Proof.both ℝ _ q34 q35 q54 q51 _ _ _ (@Cash.Proof.aj ℝ _ q34 q54)
       (@Cash.Proof.ajs ℝ _ q35 q51) (@Cash.Proof.aj ℝ _ _ _)) :); have q76 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q57 q70 (Cash.Proof.left1 _ _ _ _ _ q74 q75) :);
       have q143 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q76 q134 q142 :); have q167 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q166 q44 (@Cash.Proof.both ℝ _ q60 q130 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q45 _ _
       (@Eq.refl Bool true)) (@Cash.Proof.aj ℝ _ q130 _) (@Cash.Proof.azl ℝ _ _)) :); have q295 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q167 q294 (@Cash.Proof.right0 ℝ _ q35 q187 _ _ _
       (@Cash.Proof.left0 ℝ _ q130 _ q35 _ _ (@Cash.Proof.cLeaf ℝ _ q29 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ q187)) :); have q299 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q143 q295
       (Cash.Proof.both _ _ _ _ _ _ _ q296 q297 q298) :); have q301 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q8 q9 q11) q299 q300 :); (Cash.Proof.hfalse q301 :)
     exact Classical.byContradiction q302)

  rw [ph, ph, show log a⁻¹ = t+u by dsimp [t,u]; rw [log_inv,log_inv]; (set_option backward.isDefEq.respectTransparency false in
                                                                        let q2 := -log b + (log b - log a)
                                                                        let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                        have q5 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log b) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                        have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log b)) q5
                                                                        have q7 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log b) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                        have q8 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log a) 1 Cash.Proof.eps))
                                                                        have q9 := Cash.Proof.normAdd _ _ _ _ _ q6 (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (log b)) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                          (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.aj ℝ _ _ _)) (Cash.Proof.right0 _ _ _ _ _ q7 q8)
                                                                        have q10 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log a) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                        have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log a)) q10
                                                                        have q12 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log a) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                        have q13 := Cash.Proof.normSub _ _ _ _ _ q9 (Cash.Proof.normNeg _ _ _ q11 q12) q12
                                                                        have q14 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt (-log a) q2) => Cash.Proof.certify _ _ _ _ q13 q3
                                                                        have q16 := Cash.Proof.normSub _ _ _ _ _ q11 (Cash.Proof.normNeg _ _ _ q9 q12) q12
                                                                        have q17 := fun (q15 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 (-log a)) => Cash.Proof.certify _ _ _ _ q16 q15
                                                                        have q19 := @Cash.Proof.mzl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                        have q20 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q4) q19
                                                                        have q22 := fun (q18 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q21 := (Cash.Proof.hadd _ _ _ _ _ q18 q20
                                                                          (@Cash.Proof.azl ℝ q4 Cash.Proof.z) :); (Cash.Proof.hfalse q21 :)
                                                                        have q25 := fun (q1 : ¬-log a = q2) => have q23 := (Or.resolve_left (Or.imp q14 q17 (Cash.Proof.neCases _ _ _ q1)) q22 :); have q24 := (Cash.Proof.hadd _ _ _ _ _ q23
                                                                          (@Cash.Proof.hz ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z) :); (Cash.Proof.hfalse q24 :)
                                                                        exact Classical.byContradiction q25),
    ← phase_eq,← phase_eq]
  apply (phase_sub z hp.le hq.le t u (by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                          have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 5)
                                          have q4 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 6⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                          have q5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q2 7) q4
                                          have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 6⟩) (⟨1, 0, 6⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                          have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q5 q6
                                          have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                          let q9 := rexp (-3 * j)
                                          let q10 := Cash.Proof.pre q9 1 Cash.Proof.eps
                                          have q11 := @Cash.Proof.cLeaf ℝ q2 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 q9) q11
                                          have q13 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 6⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
                                          have q14 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 1 7) q7) q12 q13
                                          have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 sm
                                          have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 13⟩) (⟨5, 0, 13⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                          have q17 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨5, 0, 13⟩) rfl) q16
                                          let q18 := |log b - log a|
                                          have q19 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q19
                                          have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q18) q20 (@Cash.Proof.ajs ℝ _ _ _)
                                          have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                          let q24 := Cash.Proof.pre q18 1 Cash.Proof.eps
                                          have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q2 q24) (@Eq.refl Bool true)
                                          have q26 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q24)
                                          have q28 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q10) (@Eq.refl Bool true)
                                          have q29 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                          let q31 := Cash.Proof.leaf ⟨2, 0, 0⟩ q10
                                          have q32 := @Cash.Proof.normMul ℝ _ 2 q9 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q30 q31 (@Cash.Proof.normNat ℝ q2 2) (@Cash.Proof.normAtom ℝ q2 q9) q28
                                          have q33 := @Cash.Proof.cLeaf ℝ q2 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          let q34 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
                                          have q35 := @Cash.Proof.normNeg ℝ _ q18 (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) q34 (@Cash.Proof.normAtom ℝ q2 q18) q33
                                          have q36 := Cash.Proof.normSub _ _ _ _ _ q32 q35 (@Cash.Proof.ajs ℝ q2 q31 q34)
                                          have q37 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q36 hu
                                          have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q2 q24) rfl
                                          have q39 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q10) (@Eq.refl Bool true)
                                          have q40 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 1⟩ q24) q30
                                          have q41 := Cash.Proof.hmul _ _ _ _ _ q37 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q38 q39 q40)
                                          have q43 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨5, 0, 13⟩) (⟨0, 1, 1⟩) (⟨0, 1, 6⟩) rfl
                                          have q44 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 6⟩ Cash.Proof.eps) q30
                                          have q45 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q30 (Cash.Proof.leaf ⟨5, 0, 13⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 6⟩ Cash.Proof.eps) (Cash.Proof.node
                                            (Cash.Proof.leaf ⟨0, 1, 6⟩ Cash.Proof.eps) q30) q43 q44
                                          have q48 := fun (q1 : ¬|u| ≤ 1) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q21 (Cash.Proof.negLE _ _ _ q1) :); have q27 := (Cash.Proof.hmul _ _ _ _ _ q22 (@Cash.Proof.hpos ℝ q2
                                            (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q23 q25 q26) :); have q42 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q27 q41 (@Cash.Proof.left1 ℝ _ _ _ _ q30 _
                                            (@Cash.Proof.right0 ℝ _ _ q30 _ _ q30 (@Cash.Proof.cLeaf ℝ _ q24 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q30)) (@Cash.Proof.aj ℝ _ _ q30)) :);
                                            have q46 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q17 q42 q45 :); have q47 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15 q46 (@Cash.Proof.both ℝ _ _ _ _ q30 _ _ _
                                            (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q10 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q47 :)
                                          exact Classical.byContradiction q48))).trans
  have := exp_le_one_iff.mpr (show t*z.re ≤ 0 by (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                  have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (log b⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (log b⁻¹)) q3
                                                  have q5 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log b⁻¹) 1 Cash.Proof.eps))
                                                  have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q4 q5
                                                  have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 ht
                                                  have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                  have q9 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre z.re 1 Cash.Proof.eps))
                                                  have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 z.re) q8 q9
                                                  have q11 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q10 hp
                                                  have q12 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre z.re 1 Cash.Proof.eps)
                                                  have q13 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (log b⁻¹) _ _ _ 1 q12) rfl
                                                  have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (log b⁻¹) _ _ _ 1 q12) rfl
                                                  have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (log b⁻¹)) (@Cash.Proof.normAtom ℝ q2 z.re) q14
                                                  have q16 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log b⁻¹) 1 (Cash.Proof.pre z.re 1 Cash.Proof.eps)))
                                                  have q19 := fun (q1 : ¬t * z.re ≤ 0) => have q17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q15 q8 q16) (Cash.Proof.negLE _ _ _ q1) :);
                                                    have q18 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q7 q11 q13) q17 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) :); (Cash.Proof.hfalse q18 :)
                                                  exact Classical.byContradiction q19))
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := rexp (t * z.re)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q4 := |u| * ‖z‖
   let q5 := min 1 q4
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
   have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q9 := rexp (-3 * j / 2)
   let q10 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q11 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q12 := @Cash.Proof.cLeaf ℝ q10 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 q2) q12
   have q14 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
   have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q10) q13 q14
   have q16 := @Cash.Proof.certify _ q10 Cash.Proof.Kind.ge _ _ _ q15 this
   have q17 := And.left (@Cash.Rules.abs_rule ℝ q10 (log b - log a))
   have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q17
   have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q10) (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q20 := @Cash.Proof.azr ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ‖z‖ 1 Cash.Proof.eps))
   have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 ‖z‖) q19 q20
   have q22 := @norm_nonneg ℂ SeminormedAddCommGroup.toSeminormedAddGroup z
   have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 q22
   have q24 := @Cash.Proof.epsR ℝ q10 (Cash.Proof.pre |log b - log a| 1 Cash.Proof.eps)
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR ‖z‖ _ _ _ 1 q24) (@Eq.refl Bool true)
   let q27 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q28 := @Cash.Proof.cLeaf ℝ q10 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 q5) q28
   let q30 := Cash.Proof.leaf ⟨0, 1, 0⟩ q27
   have q31 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q30
   have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q10) q29 q31
   have q34 := fun (q26 : min 1 q4 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q32 q26
   have q37 := fun (q35 : min 1 q4 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ q4 q5 _ q30 _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q10 ‖z‖) q25) q29
     (@Cash.Proof.aj ℝ _ _ q30)) q35
   have q38 := And.right (And.right (@Cash.Rules.min_rule ℝ q10 1 q4))
   have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q27) (@Eq.refl Bool true)
   let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
   have q43 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q42
   have q45 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 (And.left (@Cash.Rules.min_rule ℝ q10 1 q4))
   have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q11) rfl
   have q47 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q27 q27 1 (@Cash.Proof.epsL ℝ q10 q27)
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q47 (@Eq.refl Bool true)
   let q49 := Cash.Proof.pre q2 1 q27
   let q50 := Cash.Proof.leaf ⟨0, 1, 0⟩ q49
   have q51 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) q50
   have q52 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q2) q19 (@Cash.Proof.azr ℝ _ _)) (exp_pos (t * z.re))
   have q53 := Cash.Proof.hmul _ _ _ _ _ q52 q45 (Cash.Proof.mulR _ _ _ _ _ _ q46 q48 q51)
   have q54 := @Cash.Proof.epsL ℝ q10 (Cash.Proof.pre q9 1 Cash.Proof.eps)
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) q54 (@Eq.refl Bool true)
   have q56 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q10 8) (@Cash.Proof.normAtom ℝ q10 q9) q55
   have q57 := @Cash.Proof.epsL ℝ q10 (Cash.Proof.pre (√‖z‖) 1 Cash.Proof.eps)
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (Cash.Proof.preL q9 _ _ _ 1 q57) (@Eq.refl Bool true)
   have q59 := Cash.Proof.normMul _ _ _ _ _ q56 (@Cash.Proof.normAtom ℝ q10 √‖z‖) q58
   let q60 := Cash.Proof.pre q9 1 (Cash.Proof.pre (√‖z‖) 1 Cash.Proof.eps)
   have q61 := @Cash.Proof.cLeaf ℝ q10 q60 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q47 rfl
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 q27) rfl
   have q64 := @Cash.Proof.normMul ℝ _ 4 q5 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q42 (Cash.Proof.leaf ⟨4, 0, 0⟩ q27) (@Cash.Proof.normNat ℝ q10 4) (@Cash.Proof.normAtom ℝ q10 q5) q63
   have q65 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q2) q64 q62
   have q66 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨4, 0, 0⟩ q49) (Cash.Proof.leaf ⟨0, 8, 0⟩ q60)
   have q67 := Cash.Proof.normSub _ _ _ _ _ q65 (Cash.Proof.normNeg _ _ _ q59 q61) q66
   have q69 := Cash.Proof.mLeaf _ _ _ (⟨0, 8, 0⟩) (⟨1, 0, 3⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q10 q60) (@Eq.refl Bool true)
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q49) (@Eq.refl Bool true)
   have q71 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 2, 0⟩ q60) (Cash.Proof.leaf ⟨1, 0, 0⟩ q49)
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q54 rfl
   have q74 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q10 2) (@Cash.Proof.normAtom ℝ q10 q9) q73
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL q9 _ _ _ 1 q57) rfl
   have q76 := Cash.Proof.normMul _ _ _ _ _ q74 (@Cash.Proof.normAtom ℝ q10 √‖z‖) q75
   have q77 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨2, 0, 0⟩ q60) q30
   have q78 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q76 q29 q77) cl
   have q82 := @Cash.Proof.cLeaf ℝ q10 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q83 := Cash.Proof.both _ _ _ _ _ _ _ q82 q28 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   let q86 := Cash.Proof.pre ‖z‖ 1 (Cash.Proof.pre |log b - log a| 1 Cash.Proof.eps)
   have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q10 q86) (@Eq.refl Bool true)
   have q88 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q86) q42
   have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 q27) rfl
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q47 rfl
   have q93 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11) q42 q42 q50 (Cash.Proof.node q50 q42) q91 q92 (@Cash.Proof.ajs ℝ q10 q42 q50)
   have q96 := fun (q1 : ¬q2 * (4 * q5) ≤ 8 * q9 * √‖z‖) => have q68 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q67 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q72 := (Cash.Proof.hmul _ _ _ _ _ q68 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 3⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q69 q70 q71) :); have q79 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q72 q78 (@Cash.Proof.both ℝ _ _ _ _ q30 _ _ _ (@Cash.Proof.cLeaf ℝ _ q60 _ _ (@Eq.refl Bool true)) (@Cash.Proof.aj ℝ _ _ q30)
     (@Cash.Proof.azl ℝ _ _)) :); have q80 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q16 q79 (@Cash.Proof.aj ℝ _ _ _) :); have q81 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q53 q80
     (@Cash.Proof.both ℝ _ _ q50 _ _ _ q30 _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q12 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.right0 ℝ _ _ q30 q50 _ q30 (@Cash.Proof.cLeaf ℝ _ q49 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q30)) q31) :);
     have q85 := (fun (q39 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q30)) => have q44 := (Cash.Proof.heqMul _ _ _ q39 (Cash.Proof.mulL _ _ _ _ _ _ q40 q41 q43) :);
     have q84 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q44 q81 q83 :); (Cash.Proof.hfalse q84 :) :); have q89 := (Cash.Proof.heqMul _ _ _ (Or.resolve_left (Or.imp q34 q37 q38) q85) (Cash.Proof.mulL _ _ _ _ _ _ q87 q41 q88) :);
     have q90 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q18 q23 q25) q89 (@Cash.Proof.right0 ℝ _ _ q42 _ _ q42 (@Cash.Proof.cLeaf ℝ _ q86 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q42)) :);
     have q94 := (Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ q16 q90 q93 :); have q95 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q94 (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q78 q72 (@Cash.Proof.both ℝ _ _ q30 _ _ _ _ _
     (@Cash.Proof.cLeaf ℝ _ q60 _ _ (@Eq.refl Bool true)) (@Cash.Proof.ajs ℝ _ q30 _) (@Cash.Proof.azl ℝ _ _))) (@Cash.Proof.both ℝ _ q50 q42 _ q30 _ _ _ (@Cash.Proof.cLeaf ℝ _ q49 _ _ (@Eq.refl Bool true)) q28
     (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) :); (Cash.Proof.hfalse q95 :)
   exact Classical.byContradiction q96)

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {D i j : ℝ} {A B : Band}

lemma flash_error (hj : 2 ≤ j) (h : Close B j) (w : Spectrum K) :
    ‖flash B (1-w.z) - flash refBand (1-w.z)‖ ≤ 16 * exp (-3*j/2) * √w.h := by
  have hh : ‖1-w.z‖ ≤ w.h := (norm_sub_le ..).trans (by rw [norm_one]; exact le_rfl)
  have hs := (reflect K w).strip
  rw [reflect_z] at hs
  rw [flash,flash, sub_sub_sub_comm]
  apply (norm_sub_le ..).trans
  apply (add_le_add (ph_error hs.1 hs.2 le_rfl hj h.1)
    (ph_error hs.1 hs.2 (by (set_option backward.isDefEq.respectTransparency false in
                             let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                             have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                             have q4 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q2 10)
                             have q5 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                             have q6 := Cash.Proof.mLeaf _ _ _ (⟨15, 0, 0⟩) (⟨1, 0, 9⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                             have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 15) (Cash.Proof.invConst _ _ _ q4 q5) q6
                             have q8 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (Nat.cast 15) (10 ^ 1)) q7
                             have q9 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
                             have q10 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q2 15 1) q8) q9
                             have q11 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 3, 1⟩) (⟨0, 1, 1⟩) rfl
                             have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q10 q11
                             have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                             have q15 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) q14
                             have q16 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                             have q18 := fun (q1 : @Not (@LE.le ℝ _ 1 (OfScientific.ofScientific 15 true 1))) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :);
                               have q17 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q15 q16 :); (Cash.Proof.hfalse q17 :)
                             exact Classical.byContradiction q18)) hj h.2)).trans
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 := -3 * j / 2
   let q6 := rexp q5
   let q7 := √‖1 - Spectrum.z w‖
   let q8 := 8 * q6 * q7
   have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
   let q10 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q11 := @Cash.Proof.certify _ q10 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (exp_pos q5)
   let q12 := Cash.Proof.pre q7 1 Cash.Proof.eps
   have q13 := @Cash.Proof.cLeaf ℝ q10 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 q7) q13
   let q15 := Cash.Proof.pre (√(Spectrum.h w)) 1 Cash.Proof.eps
   have q16 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
   have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 (√(Spectrum.h w))) q14 q16
   have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 (sqrt_le_sqrt hh)
   have q19 := @Cash.Proof.preL ℝ _ q6 Cash.Proof.eps q12 q12 1 (@Cash.Proof.epsL ℝ q10 q12)
   have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q19 (@Eq.refl Bool true)
   have q21 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q15)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 (@Eq.refl Bool true)
   let q23 := Cash.Proof.pre q6 1 q12
   let q24 := Cash.Proof.pre q6 1 q15
   have q25 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q23) (Cash.Proof.leaf ⟨1, 0, 0⟩ q24)
   have q26 := Cash.Proof.hmul _ _ _ _ _ q11 q18 (Cash.Proof.mulR _ _ _ _ _ _ q20 q22 q25)
   have q27 := @Cash.Proof.epsL ℝ q10 (Cash.Proof.pre q6 1 Cash.Proof.eps)
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) q27 (@Eq.refl Bool true)
   have q29 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q10 8) (@Cash.Proof.normAtom ℝ q10 q6) q28
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) q19 rfl
   have q31 := Cash.Proof.normMul _ _ _ _ _ q29 (@Cash.Proof.normAtom ℝ q10 q7) q30
   have q32 := @Cash.Proof.aLeaf ℝ q10 q23 (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨16, 0, 0⟩) rfl
   have q33 := @Cash.Proof.normAdd ℝ _ q8 q8 (Cash.Proof.leaf ⟨8, 0, 0⟩ q23) (Cash.Proof.leaf ⟨8, 0, 0⟩ q23) (Cash.Proof.leaf ⟨16, 0, 0⟩ q23) q31 q31 q32
   have q34 := @Cash.Proof.cLeaf ℝ q10 q24 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) q27 rfl
   have q36 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q10 16) (@Cash.Proof.normAtom ℝ q10 q6) q35
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) q21 rfl
   have q38 := Cash.Proof.normMul _ _ _ _ _ q36 (@Cash.Proof.normAtom ℝ q10 (√(Spectrum.h w))) q37
   have q39 := Cash.Proof.normSub _ _ _ _ _ q33 (Cash.Proof.normNeg _ _ _ q38 q34) (@Cash.Proof.ajs ℝ _ _ _)
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 16, 0⟩) (⟨1, 0, 15⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q10 q24) (@Eq.refl Bool true)
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 15⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q23) (@Eq.refl Bool true)
   have q43 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q24) (Cash.Proof.leaf ⟨1, 0, 0⟩ q23)
   have q46 := fun (q1 : ¬q8 + q8 ≤ 16 * q6 * √(Spectrum.h w)) => have q40 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q39 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q44 := (Cash.Proof.hmul _ _ _ _ _ q40 (@Cash.Proof.hpos ℝ q10
     (⟨1, 0, 15⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q41 q42 q43) :); have q45 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q26 q44 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q24 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.cLeaf ℝ _ q23 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q45 :)
   exact Classical.byContradiction q46)

lemma toll_error (s : Shelf D A) (hi : 0 ≤ i) (hj : 2 ≤ j) (hr : i ≤ j ∨ RH K)
    (h : Close B j) (w : Spectrum K) :
    ‖toll A B w.z * carrier w.z (j-i) - toll A refBand w.z * carrier w.z (j-i)‖ ≤
      (w.mass * √w.h) * (32 * D * exp (-j)) := by
  rw [← sub_mul,toll,toll,← mul_sub,norm_mul,norm_mul,norm_mul,norm_coin,norm_carrier]
  have car : (j-i)*(w.z.re-1/2) ≤ j/2 := by
    rcases hr with r|r
    · (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 qi3
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
       have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
       let q5 := Cash.Proof.pre i 1 Cash.Proof.eps
       let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
       have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 i) q4 (@Cash.Proof.azr ℝ q3 q6)
       have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 hi
       have q9 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
       have q10 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q9
       have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
       have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q10 q11
       have q13 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
       have q14 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 2) q12) q13
       have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ((Spectrum.z w).re)) q14 (@Cash.Proof.ajs ℝ _ _ _)
       have q16 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
       let q17 := Cash.Proof.pre (Spectrum.z w).re 1 Cash.Proof.eps
       have q18 := Cash.Proof.preL i _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q17)
       have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q18 rfl
       let q20 := Cash.Proof.pre i 1 q17
       let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
       have q22 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 1⟩ q5) q21
       let q23 := Cash.Proof.pre j 1 Cash.Proof.eps
       have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q23) rfl
       have q25 := Cash.Proof.preL j _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q17)
       have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
       let q27 := Cash.Proof.leaf ⟨0, 1, 1⟩ q23
       let q28 := Cash.Proof.pre j 1 q17
       let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
       have q30 := Cash.Proof.mulR _ _ _ _ _ _ q24 q26 (@Cash.Proof.ajs ℝ q3 q27 q29)
       let q31 := Cash.Proof.node q21 (Cash.Proof.leaf ⟨1, 0, 1⟩ q5)
       have q32 := @Cash.Proof.aj ℝ q3 q31 (Cash.Proof.node q29 q27)
       have q33 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q16 q19 q22) q30 q32
       have q34 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ j i _ _ _ (@Cash.Proof.normAtom ℝ _ j) (@Cash.Proof.normNeg ℝ _ i q6 _ (@Cash.Proof.normAtom ℝ q3 i) (@Cash.Proof.cLeaf ℝ _ q5 _ _ rfl))
         (@Cash.Proof.ajs ℝ _ _ _)) q15 q33
       have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q23) rfl
       have q36 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 j) q10 q35
       have q37 := @Cash.Proof.cLeaf ℝ q3 q23 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
       have q38 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 j 2) q36) q37
       have q39 := @Cash.Proof.aLeaf ℝ q3 q23 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
       let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
       let q41 := Cash.Proof.node q29 q40
       have q42 := @Cash.Proof.left1 ℝ _ q29 q27 q27 q40 q41 q39 (@Cash.Proof.aj ℝ q3 q29 q40)
       have q43 := Cash.Proof.left1 _ _ _ _ _ q42 (@Cash.Proof.aj ℝ q3 q31 q41)
       have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q3 q20) (@Eq.refl Bool true)
       have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
       let q47 := Cash.Proof.leaf ⟨0, 2, 0⟩ q20
       have q48 := Cash.Proof.mulL _ _ _ _ _ _ q45 q46 (@Cash.Proof.aj ℝ q3 q47 q6)
       have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q28) (@Eq.refl Bool true)
       have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q3 q23) rfl
       let q51 := Cash.Proof.leaf ⟨2, 0, 0⟩ q28
       let q52 := Cash.Proof.leaf ⟨0, 2, 0⟩ q23
       have q53 := Cash.Proof.mulL _ _ _ _ _ _ q49 q50 (@Cash.Proof.aj ℝ q3 q51 q52)
       let q54 := Cash.Proof.node q47 q6
       let q55 := Cash.Proof.node q51 q52
       have q56 := Cash.Proof.mulL _ _ _ _ _ _ q48 q53 (@Cash.Proof.aj ℝ q3 q54 q55)
       have q58 := @Cash.Proof.cLeaf ℝ q3 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q59 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 ((Spectrum.z w).re)) q58
       have q60 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
       have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q59 q60
       have q62 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q61 (And.right (@Zeta.Spectrum.strip _ _ qi2 qi3 w))
       have q63 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q64 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 i) q63
       let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
       let q66 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
       have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 j) q64 (@Cash.Proof.ajs ℝ q3 q65 q66)
       have q68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q67 r
       have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 q5) rfl
       have q70 := Cash.Proof.preR i _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q17)
       have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q70 rfl
       let q72 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
       have q73 := Cash.Proof.mulL _ _ _ _ _ _ q69 q71 (@Cash.Proof.ajs ℝ q3 q66 q72)
       have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q23) rfl
       have q75 := Cash.Proof.preR j _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q17)
       have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q75 rfl
       let q77 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
       have q78 := Cash.Proof.mulL _ _ _ _ _ _ q74 q76 (@Cash.Proof.ajs ℝ q3 q65 q77)
       have q79 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q72 q66) (Cash.Proof.node q77 q65)
       have q80 := Cash.Proof.hmul _ _ _ _ _ q62 q68 (Cash.Proof.mulR _ _ _ _ _ _ q73 q78 q79)
       have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q20) rfl
       have q82 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
       let q83 := Cash.Proof.leaf ⟨2, 0, 0⟩ q20
       let q84 := Cash.Proof.leaf ⟨0, 2, 0⟩ q5
       have q85 := Cash.Proof.mulL _ _ _ _ _ _ q81 q82 (@Cash.Proof.aj ℝ q3 q83 q84)
       have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q3 q28) rfl
       have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q23) rfl
       let q88 := Cash.Proof.leaf ⟨0, 2, 0⟩ q28
       let q89 := Cash.Proof.leaf ⟨2, 0, 0⟩ q23
       have q90 := Cash.Proof.mulL _ _ _ _ _ _ q86 q87 (@Cash.Proof.aj ℝ q3 q88 q89)
       let q91 := Cash.Proof.node q83 q84
       let q92 := Cash.Proof.node q88 q89
       have q93 := Cash.Proof.mulL _ _ _ _ _ _ q85 q90 (@Cash.Proof.aj ℝ q3 q91 q92)
       have q94 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q80 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q93
       have q95 := @Cash.Proof.cLeaf ℝ q3 q20 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q96 := @Cash.Proof.aLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
       have q97 := @Cash.Proof.both ℝ _ q47 q6 q83 q84 Cash.Proof.z q66 q66 q95 q96 (@Cash.Proof.azl ℝ q3 q66)
       have q98 := @Cash.Proof.cLeaf ℝ q3 q28 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q99 := @Cash.Proof.cLeaf ℝ q3 q23 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q100 := @Cash.Proof.both ℝ _ q51 q52 q88 q89 Cash.Proof.z Cash.Proof.z Cash.Proof.z q98 q99 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
       have q101 := @Cash.Proof.both ℝ _ q54 q55 q91 q92 q66 Cash.Proof.z q66 q97 q100 (@Cash.Proof.azr ℝ q3 q66)
       have q104 := fun (q1 : ¬(j - i) * ((Spectrum.z w).re - 1 / 2) ≤ j / 2) => have q44 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q34 q38 q43) (@Cash.Proof.negLE ℝ _ _ _ q1) :);
         have q57 := (Cash.Proof.hmul _ _ _ _ _ q44 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q56 :); have q102 := (@Cash.Proof.hadd ℝ _ Cash.Proof.Kind.gt Cash.Proof.Kind.ge (Cash.Proof.node q54 q55)
         (Cash.Proof.node q91 q92) q66 q57 q94 q101 :); have q103 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q102 q63 :); (Cash.Proof.hfalse q103 :)
       exact Classical.byContradiction q104)
    · rw [r w]; (set_option backward.isDefEq.respectTransparency false in
                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                 let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                 have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                 have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q4
                 let q6 := Cash.Proof.pre j 1 Cash.Proof.eps
                 have q7 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                 have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 j) q5 q7
                 have q9 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q8 hj
                 have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                 have q11 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q10
                 have q12 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                 have q13 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q12
                 have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                 have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q13 q14
                 have q16 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q12
                 have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q16 q14
                 have q18 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                 have q19 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 2) q17) q18
                 have q20 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 2) q15) q19 q18
                 have q21 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre i 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 i) q21
                 have q23 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps))
                 have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 j) q22 q23
                 have q25 := @Cash.Proof.mzr ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q6))
                 have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                 have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 j) q16 q26
                 have q28 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                 have q29 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 j 2) q27) q28
                 have q30 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 1⟩ q6)
                 have q31 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q24 q20 q25) q29 q30
                 have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                 have q35 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                 have q37 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                 have q38 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q39 := Cash.Proof.both _ _ _ _ _ _ _ q37 q38 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                 have q41 := fun (q1 : ¬(j - i) * (1 / 2 - 1 / 2) ≤ j / 2) => have q32 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q31 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q34 := (Cash.Proof.hmul _ _ _ _ _ q32 (@Cash.Proof.hpos ℝ q3
                   (⟨2, 0, 0⟩) rfl) q33 :); have q36 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q11 q34 q35 :); have q40 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q36 q39 :); (Cash.Proof.hfalse q40 :)
                 exact Classical.byContradiction q41)
  rw [show -j = -3*j/2+j/2 by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                               have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               let q4 := -3 * j / 2 + j / 2
                               let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                               have q7 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                               have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 3) q7
                               let q9 := Cash.Proof.pre j 1 Cash.Proof.eps
                               have q10 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsL ℝ q6 q9) rfl
                               have q11 := Cash.Proof.normMul _ _ _ _ _ q8 (@Cash.Proof.normAtom ℝ q6 j) q10
                               have q12 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                               have q13 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 2) q12
                               have q14 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨1, 0, 1⟩) (⟨0, 3, 1⟩) (@Cash.Proof.epsR ℝ q6 q9) rfl
                               have q15 := Eq.trans (@Cash.Rules.div_rule ℝ q6 (-3 * j) 2) (Cash.Proof.normMul _ _ _ _ _ q11 q13 q14)
                               have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q9) rfl
                               have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 j) q13 q16
                               have q18 := @Cash.Proof.aLeaf ℝ q6 q9 (⟨0, 3, 1⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) rfl
                               have q19 := Cash.Proof.normAdd _ _ _ _ _ q15 (Eq.trans (@Cash.Rules.div_rule ℝ q6 j 2) q17) q18
                               have q20 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 j) q20
                               have q22 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q23 := Cash.Proof.normSub _ _ _ _ _ q19 (Cash.Proof.normNeg _ _ _ q21 q22) q22
                               have q24 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt (-j) q4) => Cash.Proof.certify _ _ _ _ q23 q5
                               have q26 := Cash.Proof.normSub _ _ _ _ _ q21 (Cash.Proof.normNeg _ _ _ q19 q22) q22
                               have q27 := fun (q25 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 (-j)) => Cash.Proof.certify _ _ _ _ q26 q25
                               have q29 := @Cash.Proof.mzl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                               have q30 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q6) q29
                               have q32 := fun (q28 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q31 := (Cash.Proof.hadd _ _ _ _ _ q28 q30 (@Cash.Proof.azl ℝ q6 Cash.Proof.z) :); (Cash.Proof.hfalse q31 :)
                               have q35 := fun (q1 : ¬-j = q4) => have q33 := (Or.resolve_left (Or.imp q24 q27 (Cash.Proof.neCases _ _ _ q1)) q32 :); have q34 := (Cash.Proof.hadd _ _ _ _ _ q33 (@Cash.Proof.hz ℝ q6)
                                 (@Cash.Proof.azl ℝ q6 Cash.Proof.z) :); (Cash.Proof.hfalse q34 :)
                               exact Classical.byContradiction q35),exp_add]
  have := w.mass_pos
  have hD : 0 < D := by (set_option backward.isDefEq.respectTransparency false in
                         let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                         have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre D 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q3
                         have q5 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps))
                         have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q4 q5
                         have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                         have q9 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨10, 0, 0⟩) rfl) q8
                         have q10 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                         have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 10) q10
                         have q12 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                         have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q11 q12
                         have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (Shelf.large s)
                         have q15 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps))
                         have q16 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q9 q14 (Cash.Proof.right0 _ _ _ _ _ q10 q15)
                         have q17 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre D 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q19 := fun (q1 : ¬0 < D) => have q7 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (Cash.Proof.negLT _ _ _ q1) :); have q18 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q16 q17 :);
                           (Cash.Proof.hfalse q18 :)
                         exact Classical.byContradiction q19)
  calc
    _ ≤ w.mass * (2*D) * (16 * exp (-3*j/2) * √w.h) * exp (j/2) := by
      gcongr
      · exact s.norm_flash w.strip.1 w.strip.2
      · exact flash_error K hj h w
    _ = _ := by (set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1 qi2 _
                 let q2 := Spectrum.mass w
                 have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                 have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
                 have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                 let q6 := rexp (-3 * j / 2)
                 let q7 := √(Spectrum.h w)
                 let q8 := rexp (j / 2)
                 let q9 := q2 * (2 * D) * (16 * q6 * q7) * q8
                 have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                 let q11 := q2 * q7 * (32 * D * (q6 * q8))
                 let q13 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                 have q14 := @Cash.Proof.epsL ℝ q13 (Cash.Proof.pre q7 1 Cash.Proof.eps)
                 have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q14) rfl
                 have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q13 q2) (@Cash.Proof.normAtom ℝ q13 q7) q15
                 have q17 := @Cash.Proof.epsL ℝ q13 (Cash.Proof.pre D 1 Cash.Proof.eps)
                 have q18 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) q17 rfl
                 have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q13 32) (@Cash.Proof.normAtom ℝ q13 D) q18
                 let q20 := Cash.Proof.pre q8 1 Cash.Proof.eps
                 have q21 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q13 q20)
                 have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 (@Eq.refl Bool true)
                 have q23 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q13 q6) (@Cash.Proof.normAtom ℝ q13 q8) q22
                 have q24 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q13 (Cash.Proof.pre q6 1 q20))
                 have q25 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) q24 (@Eq.refl Bool true)
                 have q26 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q13 q20)
                 have q27 := Cash.Proof.preR D _ _ _ 1 (Cash.Proof.preR q6 _ _ _ 1 q26)
                 have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q27) rfl
                 have q29 := Cash.Proof.normMul _ _ _ _ _ q16 (Cash.Proof.normMul _ _ _ _ _ q19 q23 q25) q28
                 have q30 := @Cash.Proof.epsL ℝ q13 (Cash.Proof.pre q6 1 Cash.Proof.eps)
                 have q31 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) q30 (@Eq.refl Bool true)
                 have q32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q13 16) (@Cash.Proof.normAtom ℝ q13 q6) q31
                 have q33 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (Cash.Proof.preL q6 _ _ _ 1 q14) (@Eq.refl Bool true)
                 have q34 := Cash.Proof.normMul _ _ _ _ _ q32 (@Cash.Proof.normAtom ℝ q13 q7) q33
                 have q35 := @Cash.Proof.epsL ℝ q13 (Cash.Proof.pre q6 1 (Cash.Proof.pre q7 1 Cash.Proof.eps))
                 have q36 := Cash.Proof.preL q2 _ _ _ 1 (Cash.Proof.preL D _ _ _ 1 q35)
                 have q37 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨16, 0, 0⟩) (⟨32, 0, 0⟩) q36 (@Eq.refl Bool true)
                 have q38 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q17 rfl
                 have q39 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q13 2) (@Cash.Proof.normAtom ℝ q13 D) q38
                 have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q17) rfl
                 have q41 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q13 q2) q39 q40
                 have q42 := Cash.Proof.preL D _ _ _ 1 (Cash.Proof.preL q6 _ _ _ 1 q26)
                 have q43 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q42) (@Eq.refl Bool true)
                 have q44 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q41 q34 q37) (@Cash.Proof.normAtom ℝ q13 q8) q43
                 have q45 := @Cash.Proof.cLeaf ℝ q13 (Cash.Proof.pre q2 1 (Cash.Proof.pre D 1 (Cash.Proof.pre q6 1 (Cash.Proof.pre q7 1 q20)))) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                 have q46 := Cash.Proof.normSub _ _ _ _ _ q29 (Cash.Proof.normNeg _ _ _ q44 q45) q45
                 have q47 := fun (q12 : Cash.Proof.cmp Cash.Proof.Kind.gt q9 q11) => Cash.Proof.certify _ _ _ _ q46 q12
                 have q50 := fun (q48 : Cash.Proof.cmp Cash.Proof.Kind.gt q11 q9) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q9 q11 _ _ _ q44 (@Cash.Proof.normNeg ℝ _ q11 _ _ q29 q45) q45) q48
                 have q52 := @Cash.Proof.mzl ℝ q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                 have q53 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q13) q52
                 have q55 := fun (q51 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q54 := (Cash.Proof.hadd _ _ _ _ _ q51 q53 (@Cash.Proof.azl ℝ q13 Cash.Proof.z) :); (Cash.Proof.hfalse q54 :)
                 have q58 := fun (q1 : ¬q9 = q11) => have q56 := (Or.resolve_left (Or.imp q47 q50 (Cash.Proof.neCases _ _ _ q1)) q55 :); have q57 := (Cash.Proof.hadd _ _ _ _ _ q56 (@Cash.Proof.hz ℝ q13)
                   (@Cash.Proof.azl ℝ q13 Cash.Proof.z) :); (Cash.Proof.hfalse q57 :)
                 exact Classical.byContradiction q58)

lemma kernel_small (D ε : ℝ) (he : 0 < ε) :
    ∃ R : ℝ, ∀ {A B : Band} {i j : ℝ}, Shelf D A → 0 ≤ i → R ≤ j →
      (i ≤ j ∨ RH K) → Close B j →
      |kernel K A B i j - kernel K A refBand i j| ≤ ε := by
  let c := ∑' w : Spectrum K, w.mass * √w.h
  have t := (tendsto_exp_neg_atTop_nhds_zero.const_mul (32*D)).const_mul c
  rw [mul_zero,mul_zero] at t
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and (t.eventually (ge_mem_nhds he)))
  refine ⟨R, ?_⟩
  intro A B i j s hi hj r h
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub]
  refine le_trans ?_ (hR _ hj).2
  exact ((kernel_sum K A B i j).sub (kernel_sum K A refBand i j)).norm_le_of_bounded
    ((summable_sqrt K).hasSum.mul_right _) (toll_error K s hi (hR _ hj).1 r h)

def exactBand (A : Band) (i : ℝ) := if i = 0 then A else refBand

lemma Shelf.exactBand (s : Shelf D A) (i : ℝ) : Shelf D (exactBand A i) := by
  unfold DES.exactBand
  split
  · exact s
  · exact shelf_ref s.large

def ping (A : Band) (i j : ℝ) :=
  kernel K (exactBand A i) (exactBand A j) i j

lemma swap_to_ping (L : Type) [Field L] [NumberField L] (D ε : ℝ)
    (hd : 10 ≤ D) (he : 0 < ε) :
    ∃ R : ℝ, ∀ {t b}, Gaps R t → (t.card ≤ 1 ∨ RH K) → Shapes D t b →
      ∀ {i j}, (i,j) ∈ pairs (insert 0 t) →
      |traceDue K L (b i) (b j) i j - ping K (b 0) i j| ≤ ε := by
  obtain ⟨R,hR⟩ := trace_small K L D (ε/3) hd (by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                   have q4 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                   have q5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 3) q4
                                                   let q6 := Cash.Proof.pre ε 1 Cash.Proof.eps
                                                   have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                                   have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q5 q7
                                                   have q9 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) rfl
                                                   have q10 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 ε 3) q8) q9
                                                   have q11 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 2⟩ q6)
                                                   have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q10 q11
                                                   have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                   have q15 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                                                   have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q14 q15
                                                   have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 he
                                                   have q18 := Cash.Proof.hmul _ _ _ _ _ q17 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 2⟩) rfl) q7
                                                   have q19 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
                                                   have q21 := fun (q1 : ¬0 < ε / 3) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (Cash.Proof.negLT _ _ _ q1) :);
                                                     have q20 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q18 q19 :); (Cash.Proof.hfalse q20 :)
                                                   exact Classical.byContradiction q21))
  obtain ⟨S,hS⟩ := kernel_small K D (ε/3) (by (set_option backward.isDefEq.respectTransparency false in
                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                               let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                               have q4 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                               have q5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 3) q4
                                               let q6 := Cash.Proof.pre ε 1 Cash.Proof.eps
                                               have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                               have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q5 q7
                                               have q9 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) rfl
                                               have q10 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 ε 3) q8) q9
                                               have q11 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 2⟩ q6)
                                               have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q10 q11
                                               have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                               have q15 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                                               have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q14 q15
                                               have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 he
                                               have q18 := Cash.Proof.hmul _ _ _ _ _ q17 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 2⟩) rfl) q7
                                               have q19 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
                                               have q21 := fun (q1 : ¬0 < ε / 3) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (Cash.Proof.negLT _ _ _ q1) :);
                                                 have q20 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q18 q19 :); (Cash.Proof.hfalse q20 :)
                                               exact Classical.byContradiction q21))
  refine ⟨max R S,?_⟩
  intro t b g r s i j pair
  obtain ⟨hi,hj,lt⟩ := mem_pairs.mp pair
  simp only at hi hj lt
  have jh := g.next hi hj lt
  have h1 := hR (s.shelf i hi) (s.shelf j hj) (g.nn hi)
    ((le_max_left ..).trans (g.gap _ hi _ jh lt))
  have h2 := hS (s.shelf i hi) (g.nn hi) ((le_max_right ..).trans (g.le jh))
    (.inl lt.le) (s.close _ jh)

  unfold ping exactBand
  rw [if_neg (g.pos _ jh).ne']
  split
  · subst i; (set_option backward.isDefEq.respectTransparency false in
              rename_i qi1 qi2 _ qi3 qi4
              let q2 := traceDue K L (b 0) (b j) 0 j
              let q3 := kernel K (b 0) refBand 0 j
              let q4 := q2 - q3
              let q5 := |q4|
              let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
              let q8 := |q4|
              let q9 := Cash.Proof.pre q3 1 Cash.Proof.eps
              have q10 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
              have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) q10
              let q12 := Cash.Proof.pre q2 1 Cash.Proof.eps
              let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
              let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
              have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q11 (@Cash.Proof.ajs ℝ q7 q13 q14)
              let q16 := Cash.Proof.pre q5 1 Cash.Proof.eps
              have q17 := @Cash.Proof.cLeaf ℝ q7 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
              have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q17
              let q19 := Cash.Proof.node q14 q13
              let q20 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
              have q21 := Cash.Proof.normSub _ _ _ _ _ q15 q18 (@Cash.Proof.ajs ℝ q7 q19 q20)
              have q23 := fun (q6 : q8 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q21 q6
              have q25 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
              have q26 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
              have q27 := Cash.Proof.both _ _ _ _ _ _ _ q25 q26 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
              let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
              let q29 := Cash.Proof.node q28 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
              have q30 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q15 q27) q18 (@Cash.Proof.ajs ℝ q7 q29 q20)
              have q32 := fun (q24 : q8 = -q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q30 q24
              have q33 := And.right (And.right (@Cash.Rules.abs_rule ℝ q7 q4))
              have q35 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
              have q36 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
              have q37 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q7 3) q36
              let q38 := Cash.Proof.pre ε 1 Cash.Proof.eps
              have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ q7 q38) rfl
              have q40 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 ε) q37 q39
              let q41 := kernel K (b 0) (b j) 0 j
              let q42 := q41 - q2
              let q43 := |q42|
              let q44 := Cash.Proof.pre q43 1 Cash.Proof.eps
              have q45 := @Cash.Proof.cLeaf ℝ q7 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
              have q46 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q43) q45
              have q47 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 2⟩ q38) (Cash.Proof.leaf ⟨0, 1, 0⟩ q44)
              have q48 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 ε 3) q40) q46 q47
              have q49 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q48 h1
              let q50 := q41 - q3
              let q51 := |q50|
              have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q41) q11 (@Cash.Proof.ajs ℝ _ _ q14)
              let q53 := Cash.Proof.pre q41 1 Cash.Proof.eps
              have q54 := @Cash.Proof.cLeaf ℝ q7 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
              have q55 := Cash.Proof.both _ _ _ _ _ _ _ q25 q54 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
              let q56 := Cash.Proof.pre q51 1 Cash.Proof.eps
              have q57 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q56) (Cash.Proof.node q28 (Cash.Proof.leaf ⟨0, 1, 0⟩ q53))
              have q58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q51) (Cash.Proof.normNeg _ _ _ q52 q55) q57
              have q59 := @And.right (0 ≤ |q50|) (q50 ≤ |q50| ∧ -q50 ≤ |q50| ∧ (|q50| = q50 ∨ |q50| = -q50)) (@Cash.Rules.abs_rule ℝ q7 q50)
              have q60 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q58 (And.left q59)
              have q61 := @Cash.Proof.cLeaf ℝ q7 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
              have q62 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 ε) q61
              have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q62 (@Cash.Proof.aj ℝ _ _ _)
              have q66 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q41) (@Cash.Proof.normNeg ℝ _ q2 q13 _ (@Cash.Proof.normAtom ℝ q7 q2) q26) (@Cash.Proof.aj ℝ _ _ _)
              have q67 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
              have q68 := Cash.Proof.both _ _ _ _ _ _ _ q54 q67 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
              have q69 := @Cash.Proof.cLeaf ℝ q7 q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
              let q70 := Cash.Proof.leaf ⟨1, 0, 0⟩ q53
              have q71 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q53) q13 q70 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) Cash.Proof.z Cash.Proof.z Cash.Proof.z q69 q26 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
              have q72 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q66 q68) q71
              have q73 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q43) q72 (@Cash.Proof.right1 ℝ _ q70 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ q70 _))
              have q74 := @And.right (0 ≤ |q42|) (q42 ≤ |q42| ∧ -q42 ≤ |q42| ∧ (|q42| = q42 ∨ |q42| = -q42)) (@Cash.Rules.abs_rule ℝ q7 q42)
              have q75 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q73 (And.left (And.right q74))
              have q76 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
              have q77 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q38)
              have q78 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 ε) q76 q77
              have q79 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q78 he
              have q80 := Cash.Proof.hmul _ _ _ _ _ q79 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 2⟩) rfl) q39
              have q81 := @Cash.Proof.cLeaf ℝ q7 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
              let q82 := Cash.Proof.leaf ⟨0, 1, 0⟩ q56
              have q83 := @Cash.Proof.normNeg ℝ _ q51 (Cash.Proof.leaf ⟨1, 0, 0⟩ q56) q82 (@Cash.Proof.normAtom ℝ q7 q51) q81
              have q84 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 2⟩ q38) q82
              have q85 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 ε 3) q40) q83 q84
              have q86 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q85 h2
              have q87 := @Cash.Proof.aLeaf ℝ q7 q38 (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (⟨2, 0, 2⟩) rfl
              let q88 := Cash.Proof.leaf ⟨2, 0, 2⟩ q38
              have q89 := @Cash.Proof.right1 ℝ _ q82 (Cash.Proof.leaf ⟨1, 0, 2⟩ q38) (Cash.Proof.leaf ⟨1, 0, 2⟩ q38) q88 (Cash.Proof.node q82 q88) q87 (@Cash.Proof.aj ℝ q7 q82 q88)
              have q90 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q80 q86 q89
              let q92 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
              let q93 := Cash.Proof.node q88 q92
              have q94 := Cash.Proof.both _ _ _ _ _ _ _ q67 (@Cash.Proof.ajs ℝ q7 q92 q88) (@Cash.Proof.azl ℝ q7 q93)
              let q95 := Cash.Proof.node q14 q70
              have q96 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q70 q14) q94 (@Cash.Proof.aj ℝ q7 q95 q93)
              have q97 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q82 q20) (Cash.Proof.node q95 q93)
              have q99 := Cash.Proof.both _ _ _ _ _ _ _ q81 q17 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
              have q100 := Cash.Proof.both _ _ _ _ _ _ _ q10 q69 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
              have q101 := @Cash.Proof.aLeaf ℝ q7 q38 (⟨0, 1, 0⟩) (⟨2, 0, 2⟩) (⟨0, 1, 2⟩) rfl
              have q102 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 2⟩ q38) q92
              have q103 := @Cash.Proof.right0 ℝ _ q88 q92 (Cash.Proof.leaf ⟨0, 1, 0⟩ q38) (Cash.Proof.leaf ⟨0, 1, 2⟩ q38) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 2⟩ q38) q92) q101 q102
              have q104 := @Cash.Proof.azl ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 2⟩ q38) q92)
              have q105 := Cash.Proof.both _ _ _ _ _ _ _ q99 (Cash.Proof.both _ _ _ _ _ _ _ q100 q103 q104) q104
              have q110 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q51 _ _ q95 _ (@Cash.Proof.normAtom ℝ q7 q51) (@Cash.Proof.normNeg ℝ _ _ _ q95 (Cash.Proof.normNeg _ _ _ q52 q55) q100)
                (@Cash.Proof.aj ℝ _ _ q95)) (And.left (And.right q59))
              have q112 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q43 q42 q92 _ _ (@Cash.Proof.normAtom ℝ q7 q43) (Cash.Proof.normNeg _ _ _ q66 q68) (@Cash.Proof.right1 ℝ _ _ q13 q92 _ _
                (@Cash.Proof.ajs ℝ _ q92 q13) (@Cash.Proof.aj ℝ _ _ _))) (And.left q74)
              have q119 := fun (q1 : ¬q5 ≤ ε) => have q64 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q63 (Cash.Proof.negLE _ _ _ q1) :); have q65 := (Cash.Proof.hadd _ _ _ _ _ q60 q64 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have q108 := (fun (q34 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q20 q19)) =>
                have q91 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q34 q90 (@Cash.Proof.both ℝ _ q20 q19 q82 q88 _ _ _ (@Cash.Proof.ajs ℝ _ q20 q82) (@Cash.Proof.left1 ℝ _ q14 q13 q88 _ _ (@Cash.Proof.aj ℝ _ q13 q88)
                (@Cash.Proof.aj ℝ _ q14 _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q98 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q75 q91 (Cash.Proof.right1 _ _ _ _ _ q96 q97) :);
                have q106 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q65 q98 q105 :); have q107 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q49 q106 (@Cash.Proof.both ℝ _ _ _ _ q92 _ _ _
                (@Cash.Proof.cLeaf ℝ _ q38 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q44 _ _ rfl) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q107 :) :); have q111 := (Cash.Proof.hadd _ _ _ _ _ q110 q64
                (@Cash.Proof.both ℝ _ _ q95 _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ q95 _) (@Cash.Proof.aj ℝ _ _ _)) :); have q117 := (fun (q109 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q20 q29)) =>
                have q113 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q109 q90 (@Cash.Proof.both ℝ _ q20 q29 q82 q88 _ _ _ (@Cash.Proof.ajs ℝ _ q20 q82) (@Cash.Proof.left1 ℝ _ q28 _ q88 _ _ (@Cash.Proof.aj ℝ _ _ q88)
                (@Cash.Proof.aj ℝ _ q28 _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q114 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q112 q113 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ q28 _ _ q93 _
                (@Cash.Proof.ajs ℝ _ _ q28) (@Cash.Proof.both ℝ _ q13 q92 _ q88 _ q93 q93 q26 (@Cash.Proof.ajs ℝ q7 q92 q88) (@Cash.Proof.azl ℝ q7 q93)) (@Cash.Proof.aj ℝ _ _ q93)) (@Cash.Proof.aj ℝ _ _ _)) :);
                have q115 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q111 q114 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q99 (@Cash.Proof.both ℝ _ q95 _ _ q93 _ _ _ q55 q103 q104) q104) :);
                have q116 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q49 q115 (@Cash.Proof.both ℝ _ _ _ _ q92 _ _ _ (@Cash.Proof.cLeaf ℝ _ q38 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q44 _ _ rfl) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :);
                (Cash.Proof.hfalse q116 :) :); (Or.elim (Or.imp q23 q32 (And.right q33)) q108 q117 :)
              exact Classical.byContradiction q119)
  rename_i ne
  have ih := (Finset.mem_insert.mp hi).resolve_left ne
  have rh := r.resolve_left fun c => lt.ne (Finset.card_le_one.mp c i ih j jh)
  have h3 := hS (shelf_ref hd) (g.nn hj) ((le_max_right ..).trans (g.le ih))
    (.inr rh) (s.close _ ih)
  rw [kernel_symm K _ (b i),kernel_symm K refBand refBand] at h3
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _ qi3 qi4
   let q2 := traceDue K L (b i) (b j) i j
   let q3 := kernel K refBand refBand i j
   let q4 := q2 - q3
   let q5 := |q4|
   let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q8 := |q4|
   let q9 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q10 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) q10
   let q12 := Cash.Proof.pre q2 1 Cash.Proof.eps
   let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
   have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q11 (@Cash.Proof.ajs ℝ q7 q13 q14)
   let q16 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q17 := @Cash.Proof.cLeaf ℝ q7 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q17
   let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
   let q20 := Cash.Proof.node q14 q19
   have q21 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q14 q19) (@Cash.Proof.aj ℝ q7 q20 q13)
   have q23 := fun (q6 : q8 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q15 q18 q21) q6
   have q25 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q26 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q27 := Cash.Proof.both _ _ _ _ _ _ _ q25 q26 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
   let q29 := Cash.Proof.node q28 q19
   let q30 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
   have q31 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q28 q19) (@Cash.Proof.aj ℝ q7 q29 q30)
   have q32 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q15 q27) q18 q31
   have q34 := fun (q24 : q8 = -q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q32 q24
   have q35 := And.right (And.right (@Cash.Rules.abs_rule ℝ q7 q4))
   have q37 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q39 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q7 3) q38
   let q40 := Cash.Proof.pre ε 1 Cash.Proof.eps
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ q7 q40) rfl
   have q42 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 ε) q39 q41
   let q43 := kernel K (b i) refBand i j
   let q44 := q43 - q3
   let q45 := |q44|
   let q46 := Cash.Proof.pre q45 1 Cash.Proof.eps
   have q47 := @Cash.Proof.cLeaf ℝ q7 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q45) q47
   let q49 := Cash.Proof.leaf ⟨1, 0, 2⟩ q40
   have q50 := @Cash.Proof.ajs ℝ q7 q49 (Cash.Proof.leaf ⟨0, 1, 0⟩ q46)
   have q51 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 ε 3) q42) q48 q50
   have q52 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q51 h3
   let q53 := kernel K (b i) (b j) i j
   let q54 := q53 - q2
   let q55 := |q54|
   let q56 := Cash.Proof.pre q55 1 Cash.Proof.eps
   have q57 := @Cash.Proof.cLeaf ℝ q7 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q58 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q55) q57
   have q59 := @Cash.Proof.ajs ℝ q7 q49 (Cash.Proof.leaf ⟨0, 1, 0⟩ q56)
   have q60 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 ε 3) q42) q58 q59
   have q61 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q60 h1
   let q62 := q53 - q43
   let q63 := |q62|
   let q64 := Cash.Proof.pre q63 1 Cash.Proof.eps
   have q65 := @Cash.Proof.cLeaf ℝ q7 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q66 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q63) q65
   let q67 := Cash.Proof.leaf ⟨0, 1, 0⟩ q64
   have q68 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 ε 3) q42) q66 (@Cash.Proof.aj ℝ q7 q49 q67)
   have q69 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q68 h2
   have q71 := @Cash.Proof.cLeaf ℝ q7 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q72 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 ε) q71
   have q73 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q72 (@Cash.Proof.aj ℝ _ _ _)
   have q75 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q26
   have q76 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q53) q75 (@Cash.Proof.aj ℝ _ _ q30)
   let q77 := Cash.Proof.pre q53 1 Cash.Proof.eps
   have q78 := @Cash.Proof.cLeaf ℝ q7 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q79 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q80 := Cash.Proof.both _ _ _ _ _ _ _ q78 q79 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q81 := @Cash.Proof.cLeaf ℝ q7 q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q82 := Cash.Proof.both _ _ _ _ _ _ _ q81 q26 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q83 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q76 q80) q82
   have q84 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q55) q83 (@Cash.Proof.right0 ℝ _ _ q30 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q30))
   have q85 := @And.right (0 ≤ |q54|) (q54 ≤ |q54| ∧ -q54 ≤ |q54| ∧ (|q54| = q54 ∨ |q54| = -q54)) (@Cash.Rules.abs_rule ℝ q7 q54)
   have q86 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q84 (And.left (And.right q85))
   let q88 := Cash.Proof.leaf ⟨1, 0, 0⟩ q56
   have q89 := @Cash.Proof.cLeaf ℝ q7 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q90 := Cash.Proof.leaf ⟨1, 0, 0⟩ q77
   have q91 := Cash.Proof.right0 _ _ _ _ _ q89 (@Cash.Proof.azl ℝ q7 q90)
   let q92 := Cash.Proof.node q14 q88
   have q93 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q14 q88) q91 (@Cash.Proof.aj ℝ q7 q92 q90)
   have q94 := @Cash.Proof.aLeaf ℝ q7 q40 (⟨1, 0, 2⟩) (⟨0, 1, 0⟩) (⟨0, 2, 2⟩) rfl
   have q95 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 2, 2⟩ q40) q67
   let q96 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 2⟩ q40) q67
   have q97 := @Cash.Proof.left0 ℝ _ q49 q67 (Cash.Proof.leaf ⟨0, 1, 0⟩ q40) (Cash.Proof.leaf ⟨0, 2, 2⟩ q40) q96 q94 q95
   have q98 := Cash.Proof.both _ _ _ _ _ _ _ q26 q97 (@Cash.Proof.azl ℝ q7 q96)
   have q99 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q92 q90) q96
   have q101 := @Cash.Proof.cLeaf ℝ q7 q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q102 := @Cash.Proof.right1 ℝ _ q14 q88 (Cash.Proof.leaf ⟨0, 1, 0⟩ q56) Cash.Proof.z q14 q101 (@Cash.Proof.azr ℝ q7 q14)
   have q103 := Cash.Proof.right0 _ _ _ _ _ q102 (@Cash.Proof.aj ℝ q7 q14 q90)
   have q104 := @Cash.Proof.aLeaf ℝ q7 q40 (⟨1, 0, 2⟩) (⟨0, 2, 2⟩) (⟨0, 1, 2⟩) rfl
   have q105 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 2⟩ q40) q67
   let q106 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 2⟩ q40) q67
   have q107 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 2⟩ q40) q67 q49 (Cash.Proof.leaf ⟨0, 1, 2⟩ q40) q106 q104 q105
   have q108 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q14 q90) q106
   have q110 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q43) q11 (@Cash.Proof.ajs ℝ _ _ q14)
   let q111 := Cash.Proof.pre q43 1 Cash.Proof.eps
   have q112 := @Cash.Proof.cLeaf ℝ q7 q111 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q113 := Cash.Proof.both _ _ _ _ _ _ _ q25 q112 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   let q114 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
   have q115 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q114 q28) (Cash.Proof.leaf ⟨0, 1, 0⟩ q111)
   have q116 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q114 q28) q115
   have q117 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q45) (Cash.Proof.normNeg _ _ _ q110 q113) q116
   have q118 := @And.right (0 ≤ |q44|) (q44 ≤ |q44| ∧ -q44 ≤ |q44| ∧ (|q44| = q44 ∨ |q44| = -q44)) (@Cash.Rules.abs_rule ℝ q7 q44)
   have q119 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q117 (And.left q118)
   have q120 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q53) (@Cash.Proof.normNeg ℝ _ q43 _ _ (@Cash.Proof.normAtom ℝ q7 q43) q112) (@Cash.Proof.aj ℝ _ q90 _)
   have q121 := @Cash.Proof.cLeaf ℝ q7 q111 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q122 := Cash.Proof.leaf ⟨0, 1, 0⟩ q77
   let q123 := Cash.Proof.leaf ⟨1, 0, 0⟩ q111
   have q124 := @Cash.Proof.both ℝ _ q90 (Cash.Proof.leaf ⟨0, 1, 0⟩ q111) q122 q123 Cash.Proof.z Cash.Proof.z Cash.Proof.z q78 q121 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   let q125 := Cash.Proof.leaf ⟨1, 0, 0⟩ q64
   have q126 := @Cash.Proof.aj ℝ q7 q122 (Cash.Proof.node q123 q125)
   have q127 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q125 q123) q126
   have q128 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q63) (Cash.Proof.normNeg _ _ _ q120 q124) q127
   have q129 := @And.right (0 ≤ |q62|) (q62 ≤ |q62| ∧ -q62 ≤ |q62| ∧ (|q62| = q62 ∨ |q62| = -q62)) (@Cash.Rules.abs_rule ℝ q7 q62)
   have q130 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q128 (And.left q129)
   have q131 := Cash.Proof.hadd _ _ _ _ _ q119 q130 (@Cash.Proof.both ℝ _ _ _ q122 _ _ q125 _ (@Cash.Proof.left1 ℝ _ q114 q28 q122 _ _ (@Cash.Proof.aj ℝ _ q28 q122) (@Cash.Proof.aj ℝ _ q114 _))
     (@Cash.Proof.right0 ℝ _ q123 q125 _ _ q125 q121 (@Cash.Proof.azl ℝ _ q125)) (@Cash.Proof.aj ℝ _ _ q125))
   have q136 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q55 q54 q88 _ _ (@Cash.Proof.normAtom ℝ q7 q55) (Cash.Proof.normNeg _ _ _ q76 q80) (@Cash.Proof.right0 ℝ _ q122 q13 q88 _ _ (@Cash.Proof.aj ℝ _ q88 q122)
     (@Cash.Proof.aj ℝ _ _ q13))) (And.left q85)
   have q138 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) q122 q19 Cash.Proof.z q122 q89 (@Cash.Proof.azl ℝ q7 q122)
   let q139 := Cash.Proof.node q28 q88
   have q140 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q28 q88) q138 (@Cash.Proof.aj ℝ q7 q139 q122)
   have q141 := Cash.Proof.both _ _ _ _ _ _ _ q79 q97 (@Cash.Proof.azl ℝ q7 q96)
   have q142 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q139 q122) q96
   have q144 := @Cash.Proof.right1 ℝ _ q28 q88 (Cash.Proof.leaf ⟨0, 1, 0⟩ q56) Cash.Proof.z q28 q101 (@Cash.Proof.azr ℝ q7 q28)
   have q145 := Cash.Proof.right0 _ _ _ _ _ q144 (@Cash.Proof.aj ℝ q7 q28 q122)
   have q146 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q28 q122) q106
   have q148 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q45 _ q114 _ _ (@Cash.Proof.normAtom ℝ q7 q45) (@Cash.Proof.normNeg ℝ _ _ _ _ (Cash.Proof.normNeg _ _ _ q110 q113)
     (@Cash.Proof.both ℝ _ q28 _ q14 q123 _ _ _ q10 q121 (@Cash.Proof.azl ℝ q7 Cash.Proof.z))) (@Cash.Proof.right0 ℝ _ q14 q123 q114 _ _ (@Cash.Proof.aj ℝ _ q114 q14) (@Cash.Proof.aj ℝ _ _ q123))) (And.left (And.right q118))
   have q149 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q63 _ q125 _ _ (@Cash.Proof.normAtom ℝ q7 q63) (@Cash.Proof.normNeg ℝ _ _ _ _ (Cash.Proof.normNeg _ _ _ q120 q124)
     (@Cash.Proof.both ℝ _ q122 q123 q90 _ _ _ _ q81 q112 (@Cash.Proof.azl ℝ q7 Cash.Proof.z))) (@Cash.Proof.right1 ℝ _ q90 _ q125 _ _ (@Cash.Proof.ajs ℝ _ q125 _) (@Cash.Proof.aj ℝ _ q90 _))) (And.left (And.right q129))
   have q150 := Cash.Proof.hadd _ _ _ _ _ q148 q149 (@Cash.Proof.both ℝ _ _ q123 q90 _ _ q125 _ (@Cash.Proof.left1 ℝ _ q114 q14 q90 _ _ (@Cash.Proof.aj ℝ q7 q14 q90) (@Cash.Proof.aj ℝ _ q114 _))
     (@Cash.Proof.right0 ℝ _ _ q125 q123 _ q125 q112 (@Cash.Proof.azl ℝ _ q125)) (@Cash.Proof.aj ℝ _ _ q125))
   have q155 := fun (q1 : ¬q5 ≤ ε) => have q74 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q73 (Cash.Proof.negLE _ _ _ q1) :); have q87 := (Cash.Proof.hadd _ _ _ _ _ q74 q86 (@Cash.Proof.both ℝ _ _ _ _ q30 _ _ _
     (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.ajs ℝ _ _ q30) (@Cash.Proof.aj ℝ _ _ _)) :); have q134 := (fun (q36 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q20 q13)) =>
     have q70 := (Cash.Proof.hadd _ _ _ _ _ q36 q69 (@Cash.Proof.left1 ℝ _ q20 q13 _ _ _ (@Cash.Proof.aj ℝ _ q13 _) (@Cash.Proof.aj ℝ _ q20 _)) :); have q100 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q70 q87
     (Cash.Proof.both _ _ _ _ _ _ _ q93 q98 q99) :); have q109 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q61 q100 (Cash.Proof.both _ _ _ _ _ _ _ q103 q107 q108) :);
     have q132 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q109 q131 (@Cash.Proof.both ℝ _ _ q106 _ q125 q114 _ _ (@Cash.Proof.right1 ℝ _ q114 _ _ _ q114 (@Cash.Proof.both ℝ _ q14 q90 q28 q122 _ _ _ q25 q78
     (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ q114)) (@Cash.Proof.left1 ℝ _ _ q67 q125 _ _ (@Cash.Proof.cLeaf ℝ _ q64 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ q114 _)) :);
     have q133 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q52 q132 (@Cash.Proof.both ℝ _ _ q49 q114 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q46 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q40 _ _ rfl) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q133 :) :); have q137 := (Cash.Proof.hadd _ _ _ _ _ q74 q136 (@Cash.Proof.both ℝ _ _ _ _ q13 _ _ _ (@Cash.Proof.right1 ℝ _ q88 q122 _ _ _ (@Cash.Proof.aj ℝ _ _ q122) (@Cash.Proof.aj ℝ _ q88 _))
     (@Cash.Proof.ajs ℝ _ _ q13) (@Cash.Proof.aj ℝ _ _ _)) :); have q153 := (fun (q135 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q29 q30)) => have q143 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
     (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q135 q69 (@Cash.Proof.left1 ℝ _ q29 q30 _ _ _ (@Cash.Proof.aj ℝ _ q30 _) (@Cash.Proof.aj ℝ _ q29 _))) q137 (Cash.Proof.both _ _ _ _ _ _ _ q140 q141 q142) :);
     have q147 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q61 q143 (Cash.Proof.both _ _ _ _ _ _ _ q145 q107 q146) :); have q151 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q147 q150
     (@Cash.Proof.both ℝ _ _ q106 _ q125 q114 _ _ (@Cash.Proof.right1 ℝ _ q114 _ _ _ q114 (@Cash.Proof.both ℝ _ q28 q122 q14 q90 _ _ _ q10 q81 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ q114))
     (@Cash.Proof.left1 ℝ _ _ q67 q125 _ _ (@Cash.Proof.cLeaf ℝ _ q64 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ q114 _)) :); have q152 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q52 q151
     (@Cash.Proof.both ℝ _ _ q49 q114 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q46 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q40 _ _ rfl) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q152 :) :);
     (Or.elim (Or.imp q23 q34 (And.right q35)) q134 q153 :)
   exact Classical.byContradiction q155)

attribute [local instance] ratGal

def ideal (A : Band) (a : ℝ → ℝ) (i j : ℝ) :=
  blend (a i * a j) (ping ℚ A i j) (ping K A i j)

omit [IsGalois ℚ K] in
lemma blend_trace (b : ℝ → Band) (a : ℝ → ℝ) (i j : ℝ) :
    preScaled K b a i j =
      blend (a i * a j)
        (traceDue ℚ K (b i) (b j) i j) (traceDue K K (b i) (b j) i j) := by
  unfold preScaled shifted pre blend traceDue
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := rexp (i / 2)
   let q3 := rexp (j / 2)
   let q4 := pole (shift (b i) i) (shift (b j) j)
   let q5 := a i * a j
   let q6 := stubs K (Cut.unram (cut j) K) (cut j).js (shift (b i) i) (shift (b j) j)
   let q7 := stubs ℚ (Cut.unram (cut j) K) (cut j).js (shift (b i) i) (shift (b j) j)
   let q8 := q2 * q3 * (q4 - (q5 * q6 + (1 - q5) * q7))
   let q9 := rexp (i / 2) * rexp (j / 2)
   let q10 := q5 * (q9 * (q4 - q6)) + (1 - q5) * (q9 * (q4 - q7))
   let q12 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q13 := Cash.Proof.pre (a j) 1 Cash.Proof.eps
   have q14 := Cash.Proof.preL (a i) _ _ _ 1 (@Cash.Proof.epsL ℝ q12 q13)
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
   have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q12 (a i)) (@Cash.Proof.normAtom ℝ q12 (a j)) q15
   let q17 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q18 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q12 q17)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
   have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q12 q2) (@Cash.Proof.normAtom ℝ q12 q3) q19
   let q21 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q22 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q12 q21)
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q22) (@Eq.refl Bool true)
   let q24 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q25 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q12 q24)
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q25) (@Eq.refl Bool true)
   have q27 := Cash.Proof.mulR _ _ _ _ _ _ q23 q26 (@Cash.Proof.aj ℝ _ _ _)
   have q28 := Cash.Proof.normMul _ _ _ _ _ q20 (@Cash.Proof.normSub ℝ _ q4 q6 _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ q6 _ _ (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
     (@Cash.Proof.aj ℝ _ _ _)) q27
   let q29 := Cash.Proof.pre (a i) 1 q13
   have q30 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q12 q29)
   have q31 := Cash.Proof.preR q2 _ _ _ 1 (Cash.Proof.preR q3 _ _ _ 1 q30)
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
   have q33 := Cash.Proof.preL (a j) _ _ _ 1 (@Cash.Proof.epsL ℝ q12 q24)
   let q34 := Cash.Proof.pre (a j) 1 q24
   have q35 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.preL ℝ _ (a i) q13 q24 q34 1 q33)
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q35) rfl
   have q37 := Cash.Proof.mulR _ _ _ _ _ _ q32 q36 (@Cash.Proof.ajs ℝ _ _ _)
   let q38 := Cash.Proof.pre q7 1 Cash.Proof.eps
   have q39 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q12 q38)
   have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q39) (@Eq.refl Bool true)
   have q41 := Cash.Proof.mulR _ _ _ _ _ _ q23 q40 (@Cash.Proof.ajs ℝ _ _ _)
   have q42 := @Cash.Proof.cLeaf ℝ q12 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
   let q44 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
   have q45 := @Cash.Proof.normNeg ℝ _ q7 q43 q44 (@Cash.Proof.normAtom ℝ q12 q7) q42
   have q46 := @Cash.Proof.aj ℝ q12 (Cash.Proof.leaf ⟨1, 0, 0⟩ q21) q44
   have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q12 q4) q45 q46
   have q48 := Cash.Proof.preL (a j) _ _ _ 1 (@Cash.Proof.epsL ℝ q12 q38)
   let q49 := Cash.Proof.pre (a j) 1 q38
   have q50 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.preL ℝ _ (a i) q13 q38 q49 1 q48)
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q50) rfl
   let q52 := Cash.Proof.pre q2 1 (Cash.Proof.pre q3 1 q38)
   have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q12 q52) (@Eq.refl Bool true)
   let q54 := Cash.Proof.leaf ⟨0, 1, 0⟩ q52
   let q55 := Cash.Proof.pre (a i) 1 q49
   let q56 := Cash.Proof.pre q3 1 q55
   let q57 := Cash.Proof.pre q2 1 q56
   let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
   have q59 := Cash.Proof.mulL _ _ _ _ _ _ q53 q51 (@Cash.Proof.aj ℝ q12 q54 q58)
   let q60 := Cash.Proof.pre q2 1 (Cash.Proof.pre q3 1 q21)
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q12 q60) (@Eq.refl Bool true)
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q31 rfl
   let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
   let q64 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q3 1 (Cash.Proof.pre q4 1 q29)))
   have q65 := Cash.Proof.mulL _ _ _ _ _ _ q61 q62 (@Cash.Proof.aj ℝ q12 q63 q64)
   have q66 := @Cash.Proof.aj ℝ q12 (Cash.Proof.node q54 q58) (Cash.Proof.node q63 q64)
   have q67 := @Cash.Proof.cLeaf ℝ q12 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q68 := @Cash.Proof.aj ℝ q12 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q29)
   have q69 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q12) (Cash.Proof.normNeg _ _ _ q16 q67) q68
   have q70 := Cash.Proof.normMul _ _ _ _ _ q69 (Cash.Proof.normMul _ _ _ _ _ q20 q47 q41) (Cash.Proof.mulR _ _ _ _ _ _ q59 q65 q66)
   have q71 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q16 q28 q37) q70 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ q63 q64 _ _ _ (@Cash.Proof.ajs ℝ _ _ q63) (@Cash.Proof.cLeaf ℝ _ _ _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ (a i) q13 q24 q34 1 q33) rfl
   have q73 := Cash.Proof.normMul _ _ _ _ _ q16 (@Cash.Proof.normAtom ℝ q12 q6) q72
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q12 q38) rfl
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ (a i) q13 q38 q49 1 q48) rfl
   let q76 := Cash.Proof.leaf ⟨0, 1, 0⟩ q55
   have q77 := Cash.Proof.mulL _ _ _ _ _ _ q74 q75 (@Cash.Proof.ajs ℝ q12 q43 q76)
   have q78 := Cash.Proof.normMul _ _ _ _ _ q69 (@Cash.Proof.normAtom ℝ q12 q7) q77
   let q79 := Cash.Proof.pre (a i) 1 q34
   have q80 := @Cash.Proof.aj ℝ q12 (Cash.Proof.leaf ⟨1, 0, 0⟩ q79) (Cash.Proof.node q76 q43)
   have q81 := @Cash.Proof.cLeaf ℝ q12 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q82 := @Cash.Proof.cLeaf ℝ q12 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q83 := @Cash.Proof.both ℝ _ q76 q43 (Cash.Proof.leaf ⟨1, 0, 0⟩ q55) q44 Cash.Proof.z Cash.Proof.z Cash.Proof.z q82 q42 (@Cash.Proof.azl ℝ q12 Cash.Proof.z)
   have q84 := Cash.Proof.both _ _ _ _ _ _ _ q81 q83 (@Cash.Proof.azl ℝ q12 Cash.Proof.z)
   have q85 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q73 q78 q80) q84
   have q86 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q12 q4) q85 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q87 := @Cash.Proof.preL ℝ _ q3 Cash.Proof.eps q79 q79 1 (@Cash.Proof.epsL ℝ q12 q79)
   let q88 := Cash.Proof.pre q3 1 q79
   have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q2 q17 q79 q88 1 q87) (@Eq.refl Bool true)
   have q90 := Cash.Proof.mulR _ _ _ _ _ _ q89 q23 (@Cash.Proof.ajs ℝ _ _ q63)
   have q91 := @Cash.Proof.preL ℝ _ q3 Cash.Proof.eps q55 q55 1 (@Cash.Proof.epsL ℝ q12 q55)
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q2 q17 q55 q56 1 q91) (@Eq.refl Bool true)
   have q93 := Cash.Proof.mulR _ _ _ _ _ _ q92 q40 (@Cash.Proof.ajs ℝ q12 q58 q54)
   have q94 := Cash.Proof.mulR _ _ _ _ _ _ q90 q93 (@Cash.Proof.ajs ℝ _ _ _)
   have q95 := @Cash.Proof.cLeaf ℝ q12 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q96 := @Cash.Proof.cLeaf ℝ q12 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q97 := @Cash.Proof.both ℝ _ q54 q58 (Cash.Proof.leaf ⟨1, 0, 0⟩ q52) (Cash.Proof.leaf ⟨0, 1, 0⟩ q57) Cash.Proof.z Cash.Proof.z Cash.Proof.z q95 q96 (@Cash.Proof.azl ℝ q12 Cash.Proof.z)
   have q98 := @Cash.Proof.cLeaf ℝ q12 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q99 := @Cash.Proof.cLeaf ℝ q12 (Cash.Proof.pre q2 1 q88) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q100 := Cash.Proof.both _ _ _ _ _ _ _ q98 q99 (@Cash.Proof.azl ℝ q12 Cash.Proof.z)
   have q101 := Cash.Proof.both _ _ _ _ _ _ _ q97 q100 (@Cash.Proof.azl ℝ q12 Cash.Proof.z)
   have q102 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q20 q86 q94) q101
   have q104 := fun (q11 : Cash.Proof.cmp Cash.Proof.Kind.gt q8 q10) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q71 q102 q101) q11
   have q107 := fun (q105 : Cash.Proof.cmp Cash.Proof.Kind.gt q10 q8) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q8 q10 _ _ _ (Cash.Proof.normMul _ _ _ _ _ q20 q86 q94) (@Cash.Proof.normNeg ℝ _ q10 _ _ q71 q101) q101) q105
   have q109 := @Cash.Proof.mzl ℝ q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q110 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q12) q109
   have q112 := fun (q108 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q111 := (Cash.Proof.hadd _ _ _ _ _ q108 q110 (@Cash.Proof.azl ℝ q12 Cash.Proof.z) :); (Cash.Proof.hfalse q111 :)
   have q115 := fun (q1 : ¬q8 = q10) => have q113 := (Or.resolve_left (Or.imp q104 q107 (Cash.Proof.neCases _ _ _ q1)) q112 :); have q114 := (Cash.Proof.hadd _ _ _ _ _ q113 (@Cash.Proof.hz ℝ q12) (@Cash.Proof.azl ℝ q12 Cash.Proof.z) :);
     (Cash.Proof.hfalse q114 :)
   exact Classical.byContradiction q115)

variable {K}
variable {t : Finset ℝ}

private lemma charge_eta {m : ℝ → ℕ} {M η : ℝ} (hm : Stock M t m) (he : 0 < η)
    {r s : ℝ → ℝ → ℝ}
    (h : ∀ {i j}, (i,j) ∈ pairs (insert 0 t) → r i j - s i j ≤ η / (1 + M^2)) :
    payPairs t (amp m) r ≤ payPairs t (amp m) s + η := by
  have pc := pairs_cost (insert 0 t) (amp m) (fun i _ => amp_nn m i)
  have hn := Finset.sum_nonneg (s := insert 0 t) (fun i _ => amp_nn m i)
  rw [← sub_le_iff_le_add']
  apply le_trans (b := (∑ p ∈ pairs (insert 0 t), amp m p.1 * amp m p.2) * (η / (1+M^2)))
  · unfold payPairs
    (suffices q0 : ∀ (i : ℝ × ℝ), (i ∈ pairs (insert 0 t)) → @LE.le ℝ instPreorder.toLE (@HSub.hSub ℝ ℝ ℝ (@instHSub ℝ instField.toDivisionRing.toAddGroupWithOne.toAddGroup.toSub) (amp m i.1 * amp m i.2 * r i.1 i.2)
       (amp m i.1 * amp m i.2 * s i.1 i.2)) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (amp m i.1 * amp m i.2) (η / (1 + M ^ 2))) from (by
        set_option backward.isDefEq.respectTransparency false in
        exact @Sums.along _ _ _ _ _ LE.le false (sumLe (pairs (insert 0 t))) _ _ _ _ (@Sums.sub ℝ _ _ _ _ _ _ _ _ (@Sums.self ℝ _ _ _ _ _ True.intro) (@Sums.self ℝ _ _ _ _ _ True.intro)) (@Sums.mul_right ℝ _ _ _ _ _ _ _
          (@Sums.self ℝ _ _ _ _ _ True.intro)) True.intro q0))
    rintro ⟨i,j⟩ hp
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (h hp) (mul_nonneg (amp_nn m i) (amp_nn m j))
  rw [← mul_div_assoc,div_le_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                       have q3 := Cash.Proof.preB M _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                                       have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q3 rfl
                                       have q5 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q2 M)
                                       have q6 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre M 2 Cash.Proof.eps))
                                       have q7 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.powDouble _ _ _ _ q5 q4) q6
                                       have q8 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre M 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q10 := Cash.Proof.both _ _ _ _ _ _ _ q8 q9 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                       have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q7 q10) (@Cash.Proof.azl ℝ _ _)
                                       have q13 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre M 2 Cash.Proof.eps))
                                       have q16 := fun (q1 : ¬0 < 1 + M ^ 2) => have q12 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 (Cash.Proof.negLT _ _ _ q1) :); have q14 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2
                                         (⟨1, 0, 0⟩) rfl) q12 (Cash.Proof.right0 _ _ _ _ _ q8 q13) :); have q15 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hsq _ _ q4) q14 q9 :); (Cash.Proof.hfalse q15 :)
                                       exact Classical.byContradiction q16))]
  rw [mul_comm η]
  apply mul_le_mul_of_nonneg_right (pc.trans _) he.le
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := ∑ i ∈ insert 0 t, amp m i
   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q4 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4 (@Eq.refl Bool true)
   let q6 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q7 := Cash.Proof.preR M _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q6)
   have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q7 (@Eq.refl Bool true)
   let q9 := Cash.Proof.pre q2 2 Cash.Proof.eps
   let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
   let q11 := Cash.Proof.pre M 1 q6
   let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   have q13 := @Cash.Proof.mulR _ q3 _ _ _ _ _ _ q5 q8 (@Cash.Proof.aj ℝ q3 q10 q12)
   have q14 := @Cash.Proof.preL ℝ _ M Cash.Proof.eps q6 q6 1 (@Cash.Proof.epsL ℝ q3 q6)
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q14 (@Eq.refl Bool true)
   have q16 := Cash.Proof.preB M _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q16 rfl
   let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre M 2 Cash.Proof.eps)
   let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
   have q20 := @Cash.Proof.mulR ℝ _ q19 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre M 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre M 1 Cash.Proof.eps)) q12 q18 (Cash.Proof.node q18 q12) q15 q17 (@Cash.Proof.ajs ℝ q3 q12 q18)
   have q21 := @Cash.Proof.aLeaf ℝ q3 q11 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q22 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q10 q18) (Cash.Proof.leaf ⟨0, 2, 0⟩ q11)
   have q23 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q10 q18) q21 q22
   have q24 := Cash.Proof.hsq _ _ (Cash.Proof.mulL _ _ _ _ _ _ q13 q20 q23)
   have q25 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q3 q2)
   have q26 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q3 M)
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
   have q28 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q18
   have q29 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.powDouble _ _ _ _ q26 q27) q28
   have q30 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q31 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre M 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q32 := Cash.Proof.both _ _ _ _ _ _ _ q30 q31 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q33 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q25 q5) (Cash.Proof.normNeg _ _ _ q29 q32) (@Cash.Proof.right0 ℝ _ _ _ q10 _ _ (@Cash.Proof.ajs ℝ _ q10 _) (@Cash.Proof.aj ℝ _ _ _))
   have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q36 (@Cash.Proof.azr ℝ q3 q19)
   have q38 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q37 hn
   have q39 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
   have q41 := @Cash.Proof.normNeg ℝ _ q2 q19 q40 (@Cash.Proof.normAtom ℝ q3 q2) q39
   have q42 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre M 1 Cash.Proof.eps)) q40
   have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 M) q41 q42
   have q44 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q43 (Stock.limit hm)
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q4 rfl
   have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
   let q47 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
   have q48 := @Cash.Proof.aj ℝ q3 q47 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
   have q49 := Cash.Proof.hmul _ _ _ _ _ q38 q44 (Cash.Proof.mulR _ _ _ _ _ _ q45 q46 q48)
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q3 q9) (@Eq.refl Bool true)
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q11) (@Eq.refl Bool true)
   let q52 := Cash.Proof.leaf ⟨0, 2, 0⟩ q9
   let q53 := Cash.Proof.leaf ⟨2, 0, 0⟩ q11
   have q54 := Cash.Proof.mulL _ _ _ _ _ _ q50 q51 (@Cash.Proof.aj ℝ q3 q52 q53)
   have q55 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q49 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q54
   have q56 := @Cash.Proof.aLeaf ℝ q3 q9 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   let q57 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre M 2 Cash.Proof.eps)
   let q58 := Cash.Proof.node q47 q57
   have q59 := @Cash.Proof.left0 ℝ _ q10 q57 q52 q47 q58 q56 (@Cash.Proof.aj ℝ q3 q47 q57)
   have q60 := Cash.Proof.right0 _ _ _ _ _ q59 (@Cash.Proof.aj ℝ q3 q58 q53)
   have q63 := fun (q1 : ¬q2 ^ 2 ≤ 1 + M ^ 2) => have q34 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q33 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q35 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q34
     (@Cash.Proof.right0 ℝ _ _ _ _ q10 _ (@Cash.Proof.right0 ℝ _ _ q10 _ _ q10 q30 (@Cash.Proof.azl ℝ _ q10)) (@Cash.Proof.aj ℝ _ q10 _)) :); have q61 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q35 q55 q60 :);
     have q62 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q61 (@Cash.Proof.both ℝ _ _ _ q58 q53 _ _ _ (@Cash.Proof.both ℝ _ q10 q18 q47 q57 _ _ _ (@Cash.Proof.cLeaf ℝ _ q9 _ _ (@Eq.refl Bool true)) q31
     (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q11 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q62 :)
   exact Classical.byContradiction q63)

def ReadyRH (K : Type) [Field K] [NumberField K] (t : Finset ℝ) :=
  t.card ≤ 1 ∨ (RH ℚ ∧ RH K)

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

def Tested (P : Setup F S) (ι : K →+* F) (D C η : ℝ) (t : Finset ℝ)
    (m : ℕ) (f : ℝ → ℝ) (w : ℝ) :=
  ∀ A, Shelf D A →
    ∀ z : Batch P K, z.Cube w → z.Tagged ι A m →
    ∀ a, (∀ i ∈ insert 0 t, Hue K (a i)) →
      0 ≤ d K * z.excess A m + C * dev w z * energyFee t f +
        payPairs t f (ideal K A a) + η

variable [Laws P] [Rebates P] [Harvest P] [Spectrum.WAPI]

set_option maxHeartbeats 4000000 in
theorem ideal_master {ι : K →+* F} (coarse : Coarse P ι)
    (D M η : ℝ) (hd : 10 ≤ D) (hm : 0 ≤ M) (he : 0 < η) :
    ∃ C L : ℝ, 0 ≤ C ∧ 1 ≤ L ∧
    ∀ {t m}, Gaps L t → ReadyRH K t → Stock M t m →
      ∀ᶠ w in atTop, Tested P ι D C η t (m 0) (amp m) w := by
  obtain ⟨C,L,hc,hl,H⟩ := master coarse D M hd hm
  let ε := η / (1+M^2) / 3
  have ep : 0 < ε := by (set_option backward.isDefEq.respectTransparency false in
                         let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                         let q3 := 1 + M ^ 2
                         have q4 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps)
                         have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL η _ _ _ 1 q4) (@Eq.refl Bool true)
                         have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 η) (@Cash.Proof.normAtom ℝ q2 (q3⁻¹)) q5
                         have q7 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                         have q8 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q2 3) q7
                         have q9 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre η 1 (Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps))
                         have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) q9 (@Eq.refl Bool true)
                         have q11 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 η q3) q6) q8 q10
                         have q12 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre η 1 (Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) rfl
                         have q13 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) q11) q12
                         have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q13 (@Cash.Proof.azl ℝ _ _)
                         have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q17 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre η 1 Cash.Proof.eps))
                         have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 η) q16 q17
                         have q19 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 he
                         have q22 := fun (q20 : 0 < q3⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (q3⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q2)
                           (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q20
                         have q24 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q2 M)
                         have q25 := Cash.Proof.preB M _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                         have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                         have q27 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre M 2 Cash.Proof.eps))
                         have q28 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.powDouble _ _ _ _ q24 q26) q27
                         have q29 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q30 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre M 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q31 := Cash.Proof.both _ _ _ _ _ _ _ q29 q30 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q28 q31) (@Cash.Proof.azl ℝ _ _)
                         have q34 := fun (q23 : q3 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 q23
                         have q35 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 q3))
                         have q37 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q38 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre M 2 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q39 := Cash.Proof.both _ _ _ _ _ _ _ q37 q38 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q40 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (Cash.Proof.hsq _ _ q26) q27
                         have q42 := fun (q36 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre M 2 Cash.Proof.eps)))) =>
                           have q41 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q36 q40 q39 :); (Cash.Proof.hfalse q41 :)
                         have q43 := Or.resolve_right (Or.imp q22 q34 (And.left q35)) q42
                         have q44 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q19 q43 q5) (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 2⟩) rfl) q10
                         have q46 := fun (q1 : ¬0 < ε) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 (Cash.Proof.negLT _ _ _ q1) :); have q45 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15 q44
                           (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) :); (Cash.Proof.hfalse q45 :)
                         exact Classical.byContradiction q46)
  obtain ⟨R,hR⟩ := swap_to_ping ℚ K D ε hd ep
  obtain ⟨T,hT⟩ := swap_to_ping K K D ε hd ep
  refine ⟨C,max L (max R T),hc,by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                   have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (max L (max R T)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (max L (max R T))) q3
                                   have q5 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max L (max R T)) 1 Cash.Proof.eps))
                                   have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q4 q5
                                   have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre L 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 L) q8
                                   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (max L (max R T))) q9 (@Cash.Proof.aj ℝ _ _ _)
                                   have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 (And.left (@Cash.Rules.max_rule ℝ q2 L (max R T)))
                                   have q12 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q12
                                   have q14 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre L 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                   have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 L) q13 q14
                                   have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 hl
                                   have q17 := Cash.Proof.hadd _ _ _ _ _ q11 q16 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                   have q19 := fun (q1 : ¬1 ≤ max L (max R T)) => have q7 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q6 (Cash.Proof.negLE _ _ _ q1) :);
                                     have q18 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q7 q17 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q12 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q18 :)
                                   exact Classical.byContradiction q19),?_⟩

  intro t m g r s
  filter_upwards [H (g.mono (le_max_left ..)) s] with w h A shelf z cube tag a hue
  obtain ⟨b,rfl,sh,k⟩ := h A shelf z cube tag
  rw [add_assoc]
  refine (k a hue).trans (add_le_add le_rfl (charge_eta s he ?_))
  intro i j hp
  have h1 := hR (g.mono (by (set_option backward.isDefEq.respectTransparency false in
                             let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                             have q3 := And.right (@Cash.Rules.max_rule ℝ q2 L (max R T))
                             have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (max R T) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (max R T)) q4
                             have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (max L (max R T))) q5 (@Cash.Proof.ajs ℝ _ _ _)
                             have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (And.left q3)
                             have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (max L (max R T)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (max L (max R T))) q8
                             have q10 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max L (max R T)) 1 Cash.Proof.eps))
                             have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 R) q9 q10
                             have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre R 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 R) q13
                             have q15 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (max R T) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps))
                             have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (max R T)) q14 q15
                             have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 (And.left (@Cash.Rules.max_rule ℝ q2 R T))
                             have q20 := fun (q1 : ¬R ≤ max L (max R T)) => have q12 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 (Cash.Proof.negLE _ _ _ q1) :); have q18 := (Cash.Proof.hadd _ _ _ _ _ q12 q17
                               (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q13 (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) :); have q19 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q18 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                               (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q8 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q19 :)
                             exact Classical.byContradiction q20))) (Or.imp_right And.left r) sh hp
  have h2 := hT (g.mono (by (set_option backward.isDefEq.respectTransparency false in
                             let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                             have q3 := And.right (@Cash.Rules.max_rule ℝ q2 L (max R T))
                             have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (max R T) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (max R T)) q4
                             have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (max L (max R T))) q5 (@Cash.Proof.ajs ℝ _ _ _)
                             have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (And.left q3)
                             have q8 := And.left (And.right (@Cash.Rules.max_rule ℝ q2 R T))
                             have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre T 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 T) q9
                             have q11 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (max R T) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre T 1 Cash.Proof.eps))
                             have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (max R T)) q10 q11
                             have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 q8
                             have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (max L (max R T)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (max L (max R T))) q14
                             have q16 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre T 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max L (max R T)) 1 Cash.Proof.eps))
                             have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 T) q15 q16
                             have q21 := fun (q1 : ¬T ≤ max L (max R T)) => have q18 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q17 (Cash.Proof.negLE _ _ _ q1) :); have q19 := (Cash.Proof.hadd _ _ _ _ _ q13 q18
                               (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                               have q20 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q19 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q14 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q20 :)
                             exact Classical.byContradiction q21))) (Or.imp_right And.right r) sh hp
  obtain ⟨hi,hj,_⟩ := mem_pairs.mp hp
  have ab : |a i * a j| ≤ 1 := by (set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1 qi2 _ _ _ _ _ _ _ _
                                   let q2 := a i * a j
                                   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                   let q4 := Cash.Proof.pre |a i| 1 Cash.Proof.eps
                                   have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (|a i|)) q5
                                   let q7 := Cash.Proof.leaf ⟨0, 1, 0⟩ q4
                                   have q8 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q7
                                   have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q6 q8
                                   have q10 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q9 (@Hue.abs _ _ qi2 _ (hue _ hi))
                                   have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                   let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                                   have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (|a i|)) q11 (@Cash.Proof.azr ℝ q3 q12)
                                   have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (And.left (@Cash.Rules.abs_rule ℝ q3 (a i)))
                                   let q15 := Cash.Proof.pre |a j| 1 Cash.Proof.eps
                                   have q16 := @Cash.Proof.cLeaf ℝ q3 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (|a j|)) q16
                                   have q18 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
                                   have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q17 q18
                                   have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 (@Hue.abs _ _ qi2 _ (hue _ hj))
                                   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
                                   have q22 := Cash.Proof.preL (|a i|) _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q15)
                                   have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q22 rfl
                                   have q24 := Cash.Proof.mulR _ _ _ _ _ _ q21 q23 (@Cash.Proof.ajs ℝ _ q12 _)
                                   let q26 := Cash.Proof.pre (a j) 1 Cash.Proof.eps
                                   have q27 := Cash.Proof.preL (a i) _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q26)
                                   have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
                                   have q29 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (a i)) (@Cash.Proof.normAtom ℝ q3 (a j)) q28
                                   let q30 := Cash.Proof.pre |q2| 1 Cash.Proof.eps
                                   have q31 := @Cash.Proof.cLeaf ℝ q3 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (|q2|)) q31
                                   let q33 := Cash.Proof.pre (a i) 1 q26
                                   let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
                                   let q35 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
                                   have q36 := Cash.Proof.normSub _ _ _ _ _ q29 q32 (@Cash.Proof.aj ℝ q3 q34 q35)
                                   have q38 := fun (q25 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q36 q25
                                   have q40 := @Cash.Proof.cLeaf ℝ q3 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   let q41 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
                                   have q42 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q29 q40) q32 (@Cash.Proof.aj ℝ q3 q41 q35)
                                   have q44 := fun (q39 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q42 q39
                                   have q45 := And.right (And.right (@Cash.Rules.abs_rule ℝ q3 q2))
                                   let q47 := Cash.Proof.pre (a i) 1 Cash.Proof.eps
                                   have q48 := @Cash.Proof.cLeaf ℝ q3 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (a i)) q48
                                   have q50 := @Cash.Proof.cLeaf ℝ q3 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q51 := @Cash.Proof.aj ℝ q3 q12 (Cash.Proof.leaf ⟨1, 0, 0⟩ q47)
                                   have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (|a i|)) (Cash.Proof.normNeg _ _ _ q49 q50) q51
                                   have q53 := And.right (And.right (@Cash.Rules.abs_rule ℝ q3 (a i)))
                                   have q54 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q52 (And.left q53)
                                   have q55 := And.left (And.right (@Cash.Rules.abs_rule ℝ q3 (a j)))
                                   have q56 := @Cash.Proof.cLeaf ℝ q3 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (a j)) q56
                                   have q58 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (Cash.Proof.leaf ⟨0, 1, 0⟩ q26)
                                   have q59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (|a j|)) q57 q58
                                   have q60 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q59 q55
                                   have q61 := Cash.Proof.preR (|a j|) _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q47)
                                   have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
                                   have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q27 rfl
                                   have q64 := Cash.Proof.mulR _ _ _ _ _ _ q62 q63 (@Cash.Proof.ajs ℝ _ _ q41)
                                   have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
                                   have q66 := Cash.Proof.preL (|a i|) _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q26)
                                   have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q66 rfl
                                   have q68 := Cash.Proof.mulR _ _ _ _ _ _ q65 q67 (@Cash.Proof.aj ℝ _ _ _)
                                   let q69 := Cash.Proof.pre |a i| 1 q15
                                   let q70 := Cash.Proof.leaf ⟨1, 0, 0⟩ q69
                                   let q71 := Cash.Proof.pre |a i| 1 q26
                                   let q72 := Cash.Proof.leaf ⟨0, 1, 0⟩ q71
                                   let q73 := Cash.Proof.pre |a j| 1 q47
                                   let q74 := Cash.Proof.leaf ⟨1, 0, 0⟩ q73
                                   let q75 := Cash.Proof.node q70 q41
                                   have q76 := @Cash.Proof.aj ℝ q3 q75 (Cash.Proof.node q72 q74)
                                   have q77 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q70 q41) (@Cash.Proof.aj ℝ q3 q72 q74) q76
                                   have q78 := Cash.Proof.hmul _ _ _ _ _ q54 q60 (Cash.Proof.mulL _ _ _ _ _ _ q68 q64 q77)
                                   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q69) rfl
                                   have q80 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q33) rfl
                                   have q81 := Cash.Proof.mulL _ _ _ _ _ _ q79 q80 (@Cash.Proof.aj ℝ _ _ _)
                                   have q82 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q71) rfl
                                   have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q73) rfl
                                   have q84 := Cash.Proof.mulL _ _ _ _ _ _ q82 q83 (@Cash.Proof.aj ℝ _ _ _)
                                   let q85 := Cash.Proof.leaf ⟨1, 0, 1⟩ q69
                                   let q86 := Cash.Proof.leaf ⟨0, 1, 1⟩ q33
                                   let q87 := Cash.Proof.node q85 q86
                                   let q88 := Cash.Proof.leaf ⟨0, 1, 1⟩ q71
                                   let q89 := Cash.Proof.node q88 (Cash.Proof.leaf ⟨1, 0, 1⟩ q73)
                                   have q90 := Cash.Proof.mulL _ _ _ _ _ _ q81 q84 (@Cash.Proof.aj ℝ q3 q87 q89)
                                   have q91 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q78 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q90
                                   let q92 := Cash.Proof.node q7 q86
                                   have q93 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q7 q86) (@Cash.Proof.aj ℝ q3 q85 q92)
                                   let q94 := Cash.Proof.node q85 q92
                                   have q95 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q94
                                   have q96 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q94) q89
                                   have q97 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q93 q95) q96
                                   have q98 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q10 q91 q97
                                   have q99 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q100 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q99
                                   have q101 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (|q2|)) q100 (@Cash.Proof.ajs ℝ _ _ _)
                                   have q103 := And.left (And.right (@Cash.Rules.abs_rule ℝ q3 (a i)))
                                   have q104 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q12 _ _ (@Cash.Proof.normAtom ℝ q3 (|a i|)) q49 (@Cash.Proof.aj ℝ _ q12 _)) q103
                                   have q105 := And.right (And.right (@Cash.Rules.abs_rule ℝ q3 (a j)))
                                   have q106 := @Cash.Proof.cLeaf ℝ q3 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q107 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (Cash.Proof.leaf ⟨1, 0, 0⟩ q26)
                                   have q108 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (|a j|)) (Cash.Proof.normNeg _ _ _ q57 q106) q107
                                   have q109 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q108 (And.left q105)
                                   have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
                                   have q111 := Cash.Proof.mulR _ _ _ _ _ _ q65 q110 (@Cash.Proof.aj ℝ _ q70 _)
                                   have q112 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q61 rfl
                                   have q113 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q27 rfl
                                   have q114 := Cash.Proof.mulR _ _ _ _ _ _ q112 q113 (@Cash.Proof.ajs ℝ _ _ q41)
                                   let q115 := Cash.Proof.leaf ⟨1, 0, 0⟩ q71
                                   let q116 := Cash.Proof.leaf ⟨0, 1, 0⟩ q73
                                   have q117 := @Cash.Proof.aj ℝ q3 q75 (Cash.Proof.node q115 q116)
                                   have q118 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q70 q41) (@Cash.Proof.aj ℝ q3 q115 q116) q117
                                   have q119 := Cash.Proof.hmul _ _ _ _ _ q104 q109 (Cash.Proof.mulL _ _ _ _ _ _ q111 q114 q118)
                                   have q120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q71) rfl
                                   have q121 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q73) rfl
                                   have q122 := Cash.Proof.mulL _ _ _ _ _ _ q120 q121 (@Cash.Proof.aj ℝ _ _ _)
                                   let q123 := Cash.Proof.leaf ⟨1, 0, 1⟩ q71
                                   let q124 := Cash.Proof.leaf ⟨0, 1, 1⟩ q73
                                   have q125 := @Cash.Proof.aj ℝ q3 q87 (Cash.Proof.node q123 q124)
                                   have q126 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q119 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q81 q122 q125)
                                   have q128 := @Cash.Proof.aLeaf ℝ q3 q69 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                   let q129 := Cash.Proof.leaf ⟨0, 1, 1⟩ q69
                                   let q130 := Cash.Proof.node q12 q86
                                   have q131 := Cash.Proof.both _ _ _ _ _ _ _ q128 (@Cash.Proof.aj ℝ q3 q12 q86) (@Cash.Proof.aj ℝ q3 q129 q130)
                                   let q132 := Cash.Proof.node q129 q130
                                   have q133 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q132
                                   let q134 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
                                   have q135 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q132) (Cash.Proof.node q123 (Cash.Proof.node q124 q134))
                                   have q136 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q131 q133) q135
                                   have q138 := @Cash.Proof.cLeaf ℝ q3 q69 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                   have q139 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q140 := @Cash.Proof.aLeaf ℝ q3 q33 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
                                   have q141 := Cash.Proof.both _ _ _ _ _ _ _ q139 q140 (@Cash.Proof.azl ℝ q3 q41)
                                   have q142 := @Cash.Proof.both ℝ _ q85 q92 q129 q130 Cash.Proof.z q41 q41 q138 q141 (@Cash.Proof.azl ℝ q3 q41)
                                   have q143 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q94 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q132 Cash.Proof.z q41 q41 q99 q142 (@Cash.Proof.azl ℝ q3 q41)
                                   have q144 := @Cash.Proof.cLeaf ℝ q3 q71 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                   have q145 := @Cash.Proof.cLeaf ℝ q3 q73 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                   have q146 := @Cash.Proof.right0 ℝ _ q124 q134 (Cash.Proof.leaf ⟨1, 0, 1⟩ q73) Cash.Proof.z q134 q145 (@Cash.Proof.azl ℝ q3 q134)
                                   have q147 := Cash.Proof.both _ _ _ _ _ _ _ q144 q146 (@Cash.Proof.azl ℝ q3 q134)
                                   have q148 := Cash.Proof.both _ _ _ _ _ _ _ q143 q147 (@Cash.Proof.aj ℝ q3 q41 q134)
                                   have q150 := @Cash.Proof.cLeaf ℝ q3 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q151 := Cash.Proof.both _ _ _ _ _ _ _ q40 q150 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                   have q156 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q27 rfl
                                   have q157 := Cash.Proof.mulR _ _ _ _ _ _ q112 q156 (@Cash.Proof.ajs ℝ q3 q116 q34)
                                   let q158 := Cash.Proof.node q70 q34
                                   have q159 := @Cash.Proof.aj ℝ q3 q158 (Cash.Proof.node q72 q116)
                                   have q160 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q70 q34) (@Cash.Proof.aj ℝ q3 q72 q116) q159
                                   have q161 := Cash.Proof.hmul _ _ _ _ _ q104 q60 (Cash.Proof.mulL _ _ _ _ _ _ q68 q157 q160)
                                   have q162 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q33) rfl
                                   have q163 := Cash.Proof.mulL _ _ _ _ _ _ q79 q162 (@Cash.Proof.aj ℝ _ q85 _)
                                   have q164 := Cash.Proof.mulL _ _ _ _ _ _ q82 q121 (@Cash.Proof.aj ℝ q3 q88 q124)
                                   have q165 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q85 (Cash.Proof.leaf ⟨1, 0, 1⟩ q33)) (Cash.Proof.node q88 q124)
                                   have q166 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q161 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q163 q164 q165)
                                   have q167 := Cash.Proof.hmul _ _ _ _ _ q54 q109 (@Cash.Proof.mulL ℝ _ q12 _ _ _ _ _ q111 (@Cash.Proof.mulR ℝ _ _ _ _ q74 q34 _ q62 q28 (@Cash.Proof.ajs ℝ _ q74 q34))
                                     (@Cash.Proof.both ℝ _ q70 q115 q34 q74 q158 _ _ (@Cash.Proof.aj ℝ q3 q70 q34) (@Cash.Proof.aj ℝ _ q115 q74) (@Cash.Proof.aj ℝ _ q158 _)))
                                   have q168 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q167 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.mulL ℝ _ q158 _ _ _ _ _ q163 (@Cash.Proof.mulL ℝ _ q115 q74 _ q123 _ _ q120 q83
                                     (@Cash.Proof.aj ℝ _ q123 _)) (@Cash.Proof.aj ℝ _ _ _))
                                   have q170 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q158
                                   have q171 := @Cash.Proof.aLeaf ℝ q3 q69 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                                   have q172 := @Cash.Proof.aLeaf ℝ q3 q33 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                                   have q173 := Cash.Proof.both _ _ _ _ _ _ _ q171 q172 (@Cash.Proof.aj ℝ q3 q70 q34)
                                   have q174 := @Cash.Proof.cLeaf ℝ q3 q73 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                   have q175 := Cash.Proof.right0 _ _ _ _ _ q174 (@Cash.Proof.azl ℝ q3 q134)
                                   have q176 := Cash.Proof.both _ _ _ _ _ _ _ q144 q175 (@Cash.Proof.azl ℝ q3 q134)
                                   have q177 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q158) q134
                                   have q178 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q173 q170) q176 q177
                                   have q180 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q12
                                   have q181 := @Cash.Proof.cLeaf ℝ q3 q69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q182 := @Cash.Proof.cLeaf ℝ q3 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q183 := Cash.Proof.left1 _ _ _ _ _ q182 (@Cash.Proof.azr ℝ q3 q12)
                                   have q184 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q69) (Cash.Proof.node q12 q41) q70 q34 Cash.Proof.z q12 q12 q181 q183 (@Cash.Proof.azl ℝ q3 q12)
                                   have q185 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q184 q180) q150 (@Cash.Proof.azr ℝ _ _)
                                   have q187 := Cash.Proof.both _ _ _ _ _ _ _ q99 q139 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                   have q189 := fun (q1 : ¬|q2| ≤ 1) => have q102 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q101 (Cash.Proof.negLE _ _ _ q1) :); have q127 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q102 q126
                                     (@Cash.Proof.both ℝ _ _ _ q87 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q87) (@Cash.Proof.right1 ℝ _ q123 q124 _ _ _ (@Cash.Proof.ajs ℝ _ _ q124) (@Cash.Proof.aj ℝ _ q123 _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                     have q137 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q14 q20 q24) q127 q136 :);
                                     have q149 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q98 q137 q148 :); have q153 := (fun (q46 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q34 q35)) =>
                                     have q152 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q46 q149 q151 :); (Cash.Proof.hfalse q152 :) :); have q154 := (Or.resolve_left (Or.imp q38 q44 (And.right q45)) q153 :);
                                     have q155 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q14 q20 q24) q154 (@Cash.Proof.right0 ℝ _ q41 q35 _ _ _ (@Cash.Proof.left1 ℝ _ _ q12 q41 _ _
                                     (@Cash.Proof.aj ℝ _ q12 q41) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q35)) :); have q169 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q168 q102 (@Cash.Proof.both ℝ _ _ _ _ q134 _ _ _
                                     (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.left1 ℝ _ q123 _ q134 _ _ (@Cash.Proof.aj ℝ _ _ q134) (@Cash.Proof.aj ℝ _ q123 _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                     have q179 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q166 q169 q178 :); have q186 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q155 q179 q185 :);
                                     have q188 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q10 q186 q187 :); (Cash.Proof.hfalse q188 :)
                                   exact Classical.byContradiction q189)
  rw [blend_trace,ideal]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _ _ _ _ _ _ _ _
   let q2 := a i * a j
   let q3 := traceDue ℚ K (b i) (b j) i j
   let q4 := traceDue K K (b i) (b j) i j
   let q5 := blend q2 q3 q4
   let q6 := ping ℚ (b 0) i j
   let q7 := ping K (b 0) i j
   let q8 := 1 + M ^ 2
   let q9 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q10 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q11 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q6) q11
   let q13 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q3) q12 (@Cash.Proof.ajs ℝ q9 q14 q15)
   have q17 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q18 := @Cash.Proof.cLeaf ℝ q9 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   let q20 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
   have q21 := @Cash.Proof.both ℝ _ q15 q14 q19 q20 Cash.Proof.z Cash.Proof.z Cash.Proof.z q17 q18 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   let q22 := q3 - q6
   let q23 := |q22|
   let q24 := Cash.Proof.pre q23 1 Cash.Proof.eps
   let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
   have q26 := @Cash.Proof.aj ℝ q9 q25 (Cash.Proof.node q19 q20)
   have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q23) (@Cash.Proof.normNeg _ q9 _ _ _ q16 q21) q26
   let q28 := |q22|
   let q29 := -q22
   have q30 := @And.right (0 ≤ q28) (q22 ≤ q28 ∧ q29 ≤ q28 ∧ (q28 = q22 ∨ q28 = q29)) (@Cash.Rules.abs_rule ℝ q9 q22)
   have q31 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 (And.left q30)
   let q32 := Cash.Proof.pre (a j) 1 Cash.Proof.eps
   have q33 := Cash.Proof.preL (a i) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q32)
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
   have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (a i)) (@Cash.Proof.normAtom ℝ q9 (a j)) q34
   let q36 := Cash.Proof.pre (a i) 1 q32
   have q37 := @Cash.Proof.cLeaf ℝ q9 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (|q2|)) (Cash.Proof.normNeg _ _ _ q35 q37) (@Cash.Proof.ajs ℝ _ _ _)
   have q39 := And.left (And.right (@Cash.Rules.abs_rule ℝ q9 q2))
   have q40 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q38 q39
   have q41 := @Cash.Proof.preL ℝ _ (a j) Cash.Proof.eps q24 q24 1 (@Cash.Proof.epsL ℝ q9 q24)
   let q42 := Cash.Proof.pre (a j) 1 q24
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ (a i) q32 q24 q42 1 q41) (@Eq.refl Bool true)
   let q44 := Cash.Proof.pre |q2| 1 Cash.Proof.eps
   have q45 := Cash.Proof.preR q23 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q44)
   have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 (@Eq.refl Bool true)
   let q47 := Cash.Proof.pre (a i) 1 q42
   let q48 := Cash.Proof.pre q23 1 q44
   let q49 := Cash.Proof.leaf ⟨1, 0, 0⟩ q48
   have q50 := @Cash.Proof.ajs ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q47) q49
   have q51 := Cash.Proof.preL (a j) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q10)
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (a i) _ _ _ 1 q51) (@Eq.refl Bool true)
   have q53 := Cash.Proof.preR q6 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q44)
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
   let q55 := Cash.Proof.pre (a i) 1 (Cash.Proof.pre (a j) 1 q10)
   let q56 := Cash.Proof.leaf ⟨0, 1, 0⟩ q55
   let q57 := Cash.Proof.pre q6 1 q44
   have q58 := @Cash.Proof.aj ℝ q9 q56 (Cash.Proof.leaf ⟨1, 0, 0⟩ q57)
   have q59 := @Cash.Proof.preL ℝ _ (a j) Cash.Proof.eps q13 q13 1 (@Cash.Proof.epsL ℝ q9 q13)
   let q60 := Cash.Proof.pre (a j) 1 q13
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ (a i) q32 q13 q60 1 q59) (@Eq.refl Bool true)
   have q62 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q44)
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q62 rfl
   let q64 := Cash.Proof.pre (a i) 1 q60
   let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ q64
   let q66 := Cash.Proof.pre q3 1 q44
   have q67 := @Cash.Proof.aj ℝ q9 q65 (Cash.Proof.leaf ⟨0, 1, 0⟩ q66)
   have q68 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q52 q54 q58) (Cash.Proof.mulL _ _ _ _ _ _ q61 q63 q67) (@Cash.Proof.ajs ℝ _ _ _)
   have q69 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q43 q46 q50) q68 (@Cash.Proof.aj ℝ _ _ _)
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q64) (@Eq.refl Bool true)
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q66) (@Eq.refl Bool true)
   let q72 := Cash.Proof.leaf ⟨1, 0, 1⟩ q64
   let q73 := Cash.Proof.leaf ⟨0, 1, 1⟩ q66
   have q74 := Cash.Proof.mulL _ _ _ _ _ _ q70 q71 (@Cash.Proof.aj ℝ q9 q72 q73)
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q55) (@Eq.refl Bool true)
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q57) (@Eq.refl Bool true)
   let q77 := Cash.Proof.leaf ⟨0, 1, 1⟩ q55
   let q78 := Cash.Proof.leaf ⟨1, 0, 1⟩ q57
   have q79 := Cash.Proof.mulL _ _ _ _ _ _ q75 q76 (@Cash.Proof.aj ℝ q9 q77 q78)
   let q80 := Cash.Proof.node q72 q73
   let q81 := Cash.Proof.node q77 q78
   have q82 := Cash.Proof.mulL _ _ _ _ _ _ q74 q79 (@Cash.Proof.aj ℝ q9 q80 q81)
   have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q48) (@Eq.refl Bool true)
   have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q47) (@Eq.refl Bool true)
   let q85 := Cash.Proof.leaf ⟨1, 0, 1⟩ q48
   let q86 := Cash.Proof.leaf ⟨0, 1, 1⟩ q47
   have q87 := Cash.Proof.mulL _ _ _ _ _ _ q83 q84 (@Cash.Proof.aj ℝ q9 q85 q86)
   have q88 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q85 q86) (Cash.Proof.node q80 q81)
   have q89 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q40 q31 q69) (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q87 q82 q88)
   have q90 := And.right (And.right (@Cash.Rules.abs_rule ℝ q9 q2))
   have q91 := @Cash.Proof.cLeaf ℝ q9 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q92 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q35 q37) q91
   let q93 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
   have q94 := @Cash.Proof.ajs ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q44) q93
   have q95 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (|q2|)) q92 q94
   have q96 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q95 (And.left q90)
   have q97 := @Cash.Proof.cLeaf ℝ q9 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q98 := @Cash.Proof.both ℝ _ q19 q20 q15 q14 Cash.Proof.z Cash.Proof.z Cash.Proof.z q11 q97 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   let q99 := Cash.Proof.node q15 q14
   have q100 := @Cash.Proof.normNeg ℝ _ q29 (Cash.Proof.node q19 q20) q99 (@Cash.Proof.normNeg _ q9 _ _ _ q16 q21) q98
   have q101 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q23) q100 (@Cash.Proof.aj ℝ q9 q25 q99)
   have q102 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q101 (And.left (And.right q30))
   have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ (a i) q32 q24 q42 1 q41) rfl
   let q104 := Cash.Proof.leaf ⟨1, 0, 0⟩ q47
   have q105 := Cash.Proof.mulL _ _ _ _ _ _ q103 q46 (@Cash.Proof.ajs ℝ q9 q104 q49)
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (a i) _ _ _ 1 q51) rfl
   have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q53 rfl
   let q108 := Cash.Proof.leaf ⟨0, 1, 0⟩ q57
   have q109 := Cash.Proof.mulL _ _ _ _ _ _ q106 q107 (@Cash.Proof.aj ℝ q9 q56 q108)
   have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ (a i) q32 q13 q60 1 q59) rfl
   have q111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 rfl
   let q112 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
   have q113 := Cash.Proof.mulL _ _ _ _ _ _ q110 q111 (@Cash.Proof.aj ℝ q9 q65 q112)
   let q114 := Cash.Proof.node q56 q108
   let q115 := Cash.Proof.node q65 q112
   have q116 := Cash.Proof.mulR _ _ _ _ _ _ q109 q113 (@Cash.Proof.ajs ℝ q9 q114 q115)
   have q117 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q49 q104) (Cash.Proof.node q115 q114)
   have q118 := Cash.Proof.hmul _ _ _ _ _ q96 q102 (Cash.Proof.mulR _ _ _ _ _ _ q105 q116 q117)
   have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q47) rfl
   let q120 := Cash.Proof.leaf ⟨1, 0, 1⟩ q47
   have q121 := Cash.Proof.mulL _ _ _ _ _ _ q83 q119 (@Cash.Proof.aj ℝ q9 q85 q120)
   have q122 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q66) rfl
   let q123 := Cash.Proof.leaf ⟨1, 0, 1⟩ q66
   have q124 := Cash.Proof.mulL _ _ _ _ _ _ q70 q122 (@Cash.Proof.aj ℝ q9 q72 q123)
   have q125 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q57) rfl
   let q126 := Cash.Proof.leaf ⟨0, 1, 1⟩ q57
   have q127 := Cash.Proof.mulL _ _ _ _ _ _ q75 q125 (@Cash.Proof.aj ℝ q9 q77 q126)
   let q128 := Cash.Proof.node q72 q123
   let q129 := Cash.Proof.node q77 q126
   have q130 := Cash.Proof.mulL _ _ _ _ _ _ q124 q127 (@Cash.Proof.aj ℝ q9 q128 q129)
   have q131 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q85 q120) (Cash.Proof.node q128 q129)
   have q132 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q118 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q121 q130 q131)
   have q133 := @Cash.Proof.aLeaf ℝ q9 q48 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
   have q134 := @Cash.Proof.cLeaf ℝ q9 q47 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q135 := @Cash.Proof.both ℝ _ q85 q86 q85 q120 q49 Cash.Proof.z q49 q133 q134 (@Cash.Proof.azr ℝ q9 q49)
   have q136 := @Cash.Proof.aLeaf ℝ q9 q64 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
   have q137 := @Cash.Proof.cLeaf ℝ q9 q66 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q138 := @Cash.Proof.both ℝ _ q72 q73 q72 q123 q65 Cash.Proof.z q65 q136 q137 (@Cash.Proof.azr ℝ q9 q65)
   have q139 := @Cash.Proof.aLeaf ℝ q9 q55 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
   have q140 := @Cash.Proof.cLeaf ℝ q9 q57 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q141 := @Cash.Proof.both ℝ _ q77 q78 q77 q126 q56 Cash.Proof.z q56 q139 q140 (@Cash.Proof.azr ℝ q9 q56)
   let q142 := Cash.Proof.node q65 q56
   have q143 := @Cash.Proof.both ℝ _ q80 q81 q128 q129 q65 q56 q142 q138 q141 (@Cash.Proof.aj ℝ q9 q65 q56)
   have q144 := Cash.Proof.both _ _ _ _ _ _ _ q135 q143 (@Cash.Proof.aj ℝ q9 q49 q142)
   have q145 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q89 q132 q144
   let q146 := Cash.Proof.pre q7 1 Cash.Proof.eps
   have q147 := @Cash.Proof.cLeaf ℝ q9 q146 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q148 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q7) q147
   let q149 := Cash.Proof.pre q4 1 Cash.Proof.eps
   let q150 := Cash.Proof.leaf ⟨1, 0, 0⟩ q149
   let q151 := Cash.Proof.leaf ⟨0, 1, 0⟩ q146
   have q152 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q4) q148 (@Cash.Proof.aj ℝ q9 q150 q151)
   have q153 := @Cash.Proof.cLeaf ℝ q9 q149 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q154 := @Cash.Proof.cLeaf ℝ q9 q146 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q155 := Cash.Proof.leaf ⟨0, 1, 0⟩ q149
   let q156 := Cash.Proof.leaf ⟨1, 0, 0⟩ q146
   have q157 := @Cash.Proof.both ℝ _ q150 q151 q155 q156 Cash.Proof.z Cash.Proof.z Cash.Proof.z q153 q154 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   let q158 := q4 - q7
   let q159 := |q158|
   let q160 := Cash.Proof.pre q159 1 Cash.Proof.eps
   let q161 := Cash.Proof.leaf ⟨1, 0, 0⟩ q160
   have q162 := @Cash.Proof.aj ℝ q9 q155 (Cash.Proof.node q161 q156)
   have q163 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q161 q156) q162
   have q164 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q159) (Cash.Proof.normNeg _ _ _ q152 q157) q163
   let q165 := |q158|
   let q166 := -q158
   have q167 := @And.right (0 ≤ q165) (q158 ≤ q165 ∧ q166 ≤ q165 ∧ (q165 = q158 ∨ q165 = q166)) (@Cash.Rules.abs_rule ℝ q9 q158)
   have q168 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q164 (And.left q167)
   have q169 := @Cash.Proof.preL ℝ _ (a j) Cash.Proof.eps q149 q149 1 (@Cash.Proof.epsL ℝ q9 q149)
   let q170 := Cash.Proof.pre (a j) 1 q149
   have q171 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ (a i) q32 q149 q170 1 q169) (@Eq.refl Bool true)
   have q172 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q44)
   have q173 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q172 rfl
   let q174 := Cash.Proof.pre (a i) 1 q170
   let q175 := Cash.Proof.leaf ⟨0, 1, 0⟩ q174
   let q176 := Cash.Proof.pre q4 1 q44
   have q177 := @Cash.Proof.aj ℝ q9 q175 (Cash.Proof.leaf ⟨0, 1, 0⟩ q176)
   have q178 := @Cash.Proof.preL ℝ _ (a j) Cash.Proof.eps q160 q160 1 (@Cash.Proof.epsL ℝ q9 q160)
   let q179 := Cash.Proof.pre (a j) 1 q160
   have q180 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ (a i) q32 q160 q179 1 q178) (@Eq.refl Bool true)
   have q181 := Cash.Proof.preR q159 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q44)
   have q182 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q181 (@Eq.refl Bool true)
   let q183 := Cash.Proof.pre (a i) 1 q179
   let q184 := Cash.Proof.pre q159 1 q44
   let q185 := Cash.Proof.leaf ⟨1, 0, 0⟩ q184
   have q186 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q183) q185
   have q187 := Cash.Proof.preL (a j) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q146)
   have q188 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (a i) _ _ _ 1 q187) (@Eq.refl Bool true)
   have q189 := Cash.Proof.preR q7 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q44)
   have q190 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q189 rfl
   let q191 := Cash.Proof.pre (a i) 1 (Cash.Proof.pre (a j) 1 q146)
   let q192 := Cash.Proof.leaf ⟨1, 0, 0⟩ q191
   let q193 := Cash.Proof.pre q7 1 q44
   have q194 := @Cash.Proof.aj ℝ q9 q192 (Cash.Proof.leaf ⟨1, 0, 0⟩ q193)
   have q195 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q180 q182 q186) (Cash.Proof.mulL _ _ _ _ _ _ q188 q190 q194) (@Cash.Proof.ajs ℝ _ _ _)
   have q196 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q171 q173 q177) q195 (@Cash.Proof.aj ℝ _ _ _)
   have q197 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q191) (@Eq.refl Bool true)
   have q198 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q193) (@Eq.refl Bool true)
   let q199 := Cash.Proof.leaf ⟨1, 0, 1⟩ q191
   let q200 := Cash.Proof.leaf ⟨1, 0, 1⟩ q193
   have q201 := Cash.Proof.mulL _ _ _ _ _ _ q197 q198 (@Cash.Proof.aj ℝ q9 q199 q200)
   have q202 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q183) (@Eq.refl Bool true)
   have q203 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q184) (@Eq.refl Bool true)
   let q204 := Cash.Proof.leaf ⟨1, 0, 1⟩ q183
   let q205 := Cash.Proof.leaf ⟨1, 0, 1⟩ q184
   have q206 := Cash.Proof.mulL _ _ _ _ _ _ q202 q203 (@Cash.Proof.aj ℝ q9 q204 q205)
   let q207 := Cash.Proof.node q199 q200
   let q208 := Cash.Proof.node q204 q205
   have q209 := Cash.Proof.mulL _ _ _ _ _ _ q201 q206 (@Cash.Proof.aj ℝ q9 q207 q208)
   have q210 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q174) (@Eq.refl Bool true)
   have q211 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q176) (@Eq.refl Bool true)
   let q212 := Cash.Proof.leaf ⟨0, 1, 1⟩ q174
   let q213 := Cash.Proof.leaf ⟨0, 1, 1⟩ q176
   have q214 := Cash.Proof.mulL _ _ _ _ _ _ q210 q211 (@Cash.Proof.aj ℝ q9 q212 q213)
   have q215 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q212 q213) (Cash.Proof.node q207 q208)
   have q216 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q96 q168 q196) (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q214 q209 q215)
   let q217 := Cash.Proof.node q212 q49
   have q218 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q49 q212) (@Cash.Proof.aj ℝ q9 q217 q213)
   let q219 := Cash.Proof.node q207 q56
   have q220 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q56 q207) (@Cash.Proof.aj ℝ q9 q219 q208)
   let q221 := Cash.Proof.node q219 q208
   have q222 := Cash.Proof.left1 _ _ _ _ _ q220 (@Cash.Proof.aj ℝ q9 q65 q221)
   let q223 := Cash.Proof.node q217 q213
   have q224 := @Cash.Proof.aj ℝ q9 q223 (Cash.Proof.node q65 q221)
   have q225 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q145 q216 (Cash.Proof.both _ _ _ _ _ _ _ q218 q222 q224)
   let q226 := Cash.Proof.pre q8⁻¹ 1 Cash.Proof.eps
   have q227 := Cash.Proof.preL η _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q226)
   have q228 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q227 (@Eq.refl Bool true)
   have q229 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 η) (@Cash.Proof.normAtom ℝ q9 (q8⁻¹)) q228
   have q230 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
   have q231 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q9 3) q230
   let q232 := Cash.Proof.pre η 1 q226
   have q233 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ q9 q232) (@Eq.refl Bool true)
   have q234 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q9 η q8) q229) q231 q233
   have q235 := @Cash.Proof.cLeaf ℝ q9 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q236 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
   have q237 := @Cash.Proof.normNeg ℝ _ q23 q25 q236 (@Cash.Proof.normAtom ℝ q9 q23) q235
   let q238 := Cash.Proof.leaf ⟨1, 0, 2⟩ q232
   have q239 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) q234) q237 (@Cash.Proof.ajs ℝ q9 q238 q236)
   have q240 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q239 h1
   have q241 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q24) (@Eq.refl Bool true)
   have q242 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨2, 0, 0⟩) (⟨2, 0, 2⟩) (@Cash.Proof.epsR ℝ q9 q232) rfl
   let q243 := Cash.Proof.leaf ⟨0, 2, 0⟩ q24
   let q244 := Cash.Proof.leaf ⟨2, 0, 2⟩ q232
   have q245 := Cash.Proof.mulL _ _ _ _ _ _ q241 q242 (@Cash.Proof.aj ℝ q9 q243 q244)
   have q246 := Cash.Proof.hmul _ _ _ _ _ q240 (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) q245
   let q247 := Cash.Proof.node q199 q244
   have q248 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q199 q244) (@Cash.Proof.aj ℝ q9 q247 q200)
   let q249 := Cash.Proof.node q247 q200
   have q250 := Cash.Proof.left0 _ _ _ _ _ q248 (@Cash.Proof.aj ℝ q9 q249 q56)
   let q251 := Cash.Proof.node q249 q56
   have q252 := Cash.Proof.left0 _ _ _ _ _ q250 (@Cash.Proof.aj ℝ q9 q251 q208)
   let q253 := Cash.Proof.node q251 q208
   have q254 := Cash.Proof.left1 _ _ _ _ _ q252 (@Cash.Proof.aj ℝ q9 q65 q253)
   have q255 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q223 q243) (Cash.Proof.node q65 q253)
   have q256 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q223 q243) q254 q255
   have q257 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q225 q246 q256
   have q258 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ (a i) q32 q149 q170 1 q169) rfl
   let q259 := Cash.Proof.leaf ⟨1, 0, 0⟩ q174
   have q260 := @Cash.Proof.normMul ℝ _ q2 q4 q93 q150 q259 q35 (@Cash.Proof.normAtom ℝ q9 q4) q258
   have q261 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q9) (Cash.Proof.normNeg _ _ _ q35 q37) (@Cash.Proof.aj ℝ _ _ _)
   have q262 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q13) rfl
   have q263 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ (a i) q32 q13 q60 1 q59) rfl
   let q264 := Cash.Proof.leaf ⟨0, 1, 0⟩ q64
   have q265 := Cash.Proof.mulL _ _ _ _ _ _ q262 q263 (@Cash.Proof.ajs ℝ q9 q14 q264)
   have q266 := Cash.Proof.normMul _ _ _ _ _ q261 (@Cash.Proof.normAtom ℝ q9 q3) q265
   have q267 := @Cash.Proof.aj ℝ q9 q259 (Cash.Proof.node q264 q14)
   have q268 := Cash.Proof.normMul _ _ _ _ _ q35 (@Cash.Proof.normAtom ℝ q9 q7) q188
   have q269 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q10) rfl
   have q270 := Cash.Proof.mulL _ _ _ _ _ _ q269 q52 (@Cash.Proof.aj ℝ q9 q19 q56)
   have q271 := Cash.Proof.normMul _ _ _ _ _ q261 (@Cash.Proof.normAtom ℝ q9 q6) q270
   have q272 := @Cash.Proof.aj ℝ q9 q19 (Cash.Proof.node q192 q56)
   have q273 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q192 q56) q272
   have q274 := @Cash.Proof.cLeaf ℝ q9 q191 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q275 := @Cash.Proof.cLeaf ℝ q9 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q276 := Cash.Proof.leaf ⟨0, 1, 0⟩ q191
   let q277 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
   have q278 := @Cash.Proof.both ℝ _ q192 q56 q276 q277 Cash.Proof.z Cash.Proof.z Cash.Proof.z q274 q275 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q279 := Cash.Proof.both _ _ _ _ _ _ _ q11 q278 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q280 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q268 q271 q273) q279
   let q281 := Cash.Proof.node q276 q14
   have q282 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q14 q276) (@Cash.Proof.aj ℝ q9 q281 q277)
   let q283 := Cash.Proof.node q264 q15
   let q284 := Cash.Proof.node q281 q277
   have q285 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q264 q15) q282 (@Cash.Proof.aj ℝ q9 q283 q284)
   have q286 := @Cash.Proof.aj ℝ q9 q259 (Cash.Proof.node q283 q284)
   have q287 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q260 q266 q267) q280 (Cash.Proof.left1 _ _ _ _ _ q285 q286)
   let q288 := Cash.Proof.leaf ⟨0, 1, 0⟩ q232
   let q289 := Cash.Proof.node q276 q288
   have q290 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q276 q288) (@Cash.Proof.aj ℝ q9 q289 q14)
   let q291 := Cash.Proof.node q289 q14
   have q292 := Cash.Proof.left0 _ _ _ _ _ q290 (@Cash.Proof.aj ℝ q9 q291 q277)
   let q293 := Cash.Proof.node q291 q277
   have q294 := Cash.Proof.left1 _ _ _ _ _ q292 (@Cash.Proof.aj ℝ q9 q283 q293)
   have q295 := @Cash.Proof.aj ℝ q9 q259 (Cash.Proof.node q283 q293)
   have q296 := @Cash.Proof.cLeaf ℝ q9 q232 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q297 := @Cash.Proof.normNeg ℝ _ (η / q8) (Cash.Proof.leaf ⟨1, 0, 0⟩ q232) q288 (Eq.trans (@Cash.Rules.div_rule ℝ q9 η q8) q229) q296
   have q298 := Cash.Proof.normSub (q5 - (q2 * q7 + (1 - q2) * q6)) _ _ _ _ q287 q297 (Cash.Proof.left1 _ _ _ _ _ q294 q295)
   have q300 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q9) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q301 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q23) q300 (@Cash.Proof.azr ℝ q9 q25)
   have q302 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q301 (And.left (@Cash.Rules.abs_rule ℝ q9 q22))
   have q303 := @Cash.Proof.cLeaf ℝ q9 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q304 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 (|q2|)) q303
   have q305 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q44)
   have q306 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q9) q304 q305
   have q307 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q306 ab
   have q308 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q24) rfl
   have q309 := Cash.Proof.preL q23 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q44)
   have q310 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q309 (@Eq.refl Bool true)
   let q311 := Cash.Proof.leaf ⟨0, 1, 0⟩ q48
   have q312 := Cash.Proof.mulR _ _ _ _ _ _ q308 q310 (@Cash.Proof.ajs ℝ q9 q25 q311)
   have q314 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q159) q300 (@Cash.Proof.azr ℝ q9 q161)
   have q315 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q314 (And.left (@Cash.Rules.abs_rule ℝ q9 q158))
   have q316 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q160) (@Eq.refl Bool true)
   have q317 := Cash.Proof.preL q159 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q44)
   have q318 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q317 (@Eq.refl Bool true)
   let q319 := Cash.Proof.leaf ⟨0, 1, 0⟩ q184
   have q320 := Cash.Proof.mulR _ _ _ _ _ _ q316 q318 (@Cash.Proof.aj ℝ q9 q161 q319)
   let q321 := Cash.Proof.node q161 q264
   have q322 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q264 q161) (@Cash.Proof.aj ℝ q9 q321 q15)
   let q323 := Cash.Proof.node q321 q15
   let q324 := Cash.Proof.node q293 q319
   have q325 := Cash.Proof.both _ _ _ _ _ _ _ q322 (@Cash.Proof.aj ℝ q9 q293 q319) (@Cash.Proof.aj ℝ q9 q323 q324)
   have q326 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node (Cash.Proof.node q259 q311) q25) (Cash.Proof.node q323 q324)
   have q328 := @Cash.Proof.cLeaf ℝ q9 q160 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q329 := Cash.Proof.leaf ⟨0, 1, 0⟩ q160
   have q330 := @Cash.Proof.normNeg ℝ _ q159 q161 q329 (@Cash.Proof.normAtom ℝ q9 q159) q328
   have q331 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) q234) q330 (@Cash.Proof.ajs ℝ q9 q238 q329)
   have q332 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q331 h2
   have q333 := @Cash.Proof.cLeaf ℝ q9 q149 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q334 := @Cash.Proof.both ℝ _ q155 q156 q150 q151 Cash.Proof.z Cash.Proof.z Cash.Proof.z q333 q147 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q335 := @Cash.Proof.normNeg ℝ _ q166 (Cash.Proof.node q155 q156) (Cash.Proof.node q150 q151) (Cash.Proof.normNeg _ _ _ q152 q157) q334
   have q336 := @Cash.Proof.aj ℝ q9 q150 (Cash.Proof.node q161 q151)
   have q337 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q161 q151) q336
   have q338 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q159) q335 q337
   have q339 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q338 (And.left (And.right q167))
   have q340 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ (a i) q32 q149 q170 1 q169) rfl
   have q341 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q172 rfl
   let q342 := Cash.Proof.leaf ⟨1, 0, 0⟩ q176
   have q343 := Cash.Proof.mulL _ _ _ _ _ _ q340 q341 (@Cash.Proof.aj ℝ q9 q175 q342)
   have q344 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ (a i) q32 q160 q179 1 q178) rfl
   let q345 := Cash.Proof.leaf ⟨0, 1, 0⟩ q183
   have q346 := Cash.Proof.mulL _ _ _ _ _ _ q344 q182 (@Cash.Proof.aj ℝ q9 q345 q185)
   have q347 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (a i) _ _ _ 1 q187) rfl
   have q348 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q189 rfl
   let q349 := Cash.Proof.leaf ⟨0, 1, 0⟩ q193
   have q350 := Cash.Proof.mulL _ _ _ _ _ _ q347 q348 (@Cash.Proof.aj ℝ q9 q192 q349)
   let q351 := Cash.Proof.node q345 q185
   let q352 := Cash.Proof.node q192 q349
   have q353 := Cash.Proof.mulR _ _ _ _ _ _ q346 q350 (@Cash.Proof.ajs ℝ q9 q351 q352)
   have q354 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q175 q342) (Cash.Proof.node q352 q351)
   have q355 := Cash.Proof.hmul _ _ _ _ _ q40 q339 (Cash.Proof.mulR _ _ _ _ _ _ q343 q353 q354)
   have q356 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q176) rfl
   let q357 := Cash.Proof.leaf ⟨1, 0, 1⟩ q176
   have q358 := Cash.Proof.mulL _ _ _ _ _ _ q210 q356 (@Cash.Proof.aj ℝ q9 q212 q357)
   have q359 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q193) rfl
   let q360 := Cash.Proof.leaf ⟨0, 1, 1⟩ q193
   have q361 := Cash.Proof.mulL _ _ _ _ _ _ q197 q359 (@Cash.Proof.aj ℝ q9 q199 q360)
   have q362 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q183) rfl
   let q363 := Cash.Proof.leaf ⟨0, 1, 1⟩ q183
   have q364 := Cash.Proof.mulL _ _ _ _ _ _ q362 q203 (@Cash.Proof.aj ℝ q9 q363 q205)
   let q365 := Cash.Proof.node q199 q360
   let q366 := Cash.Proof.node q363 q205
   have q367 := Cash.Proof.mulL _ _ _ _ _ _ q361 q364 (@Cash.Proof.aj ℝ q9 q365 q366)
   let q368 := Cash.Proof.node q212 q357
   have q369 := @Cash.Proof.aj ℝ q9 q368 (Cash.Proof.node q365 q366)
   have q370 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q355 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q358 q367 q369)
   let q371 := Cash.Proof.node q199 q238
   have q372 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q238 q199) (@Cash.Proof.aj ℝ q9 q371 q360)
   let q373 := Cash.Proof.node q371 q360
   have q374 := Cash.Proof.right0 _ _ _ _ _ q372 (@Cash.Proof.aj ℝ q9 q373 q366)
   let q375 := Cash.Proof.node q373 q366
   have q376 := Cash.Proof.left1 _ _ _ _ _ q374 (@Cash.Proof.aj ℝ q9 q329 q375)
   have q377 := @Cash.Proof.aj ℝ q9 q368 (Cash.Proof.node q329 q375)
   have q378 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q332 q370 (Cash.Proof.right1 _ _ _ _ _ q376 q377)
   have q379 := @Cash.Proof.aLeaf ℝ q9 q174 (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   let q380 := Cash.Proof.leaf ⟨1, 0, 1⟩ q174
   have q381 := Cash.Proof.left0 _ _ _ _ _ q379 (@Cash.Proof.aj ℝ q9 q380 q311)
   let q382 := Cash.Proof.node q380 q311
   have q383 := Cash.Proof.right0 _ _ _ _ _ q381 (@Cash.Proof.aj ℝ q9 q382 q357)
   let q384 := Cash.Proof.node q382 q357
   have q385 := Cash.Proof.left0 _ _ _ _ _ q383 (@Cash.Proof.aj ℝ q9 q384 q25)
   have q386 := Cash.Proof.left0 _ _ _ _ _ q328 (@Cash.Proof.azl ℝ q9 q264)
   have q387 := Cash.Proof.left0 _ _ _ _ _ q386 (@Cash.Proof.aj ℝ q9 q264 q15)
   have q388 := @Cash.Proof.aLeaf ℝ q9 q191 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q389 := @Cash.Proof.aLeaf ℝ q9 q232 (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 2, 2⟩) rfl
   let q390 := Cash.Proof.leaf ⟨0, 1, 1⟩ q191
   let q391 := Cash.Proof.leaf ⟨0, 2, 2⟩ q232
   have q392 := Cash.Proof.both _ _ _ _ _ _ _ q388 q389 (@Cash.Proof.aj ℝ q9 q390 q391)
   let q393 := Cash.Proof.node q390 q391
   let q394 := Cash.Proof.node q360 q14
   have q395 := Cash.Proof.both _ _ _ _ _ _ _ q392 (@Cash.Proof.ajs ℝ q9 q14 q360) (@Cash.Proof.aj ℝ q9 q393 q394)
   let q396 := Cash.Proof.node q393 q394
   have q397 := Cash.Proof.left0 _ _ _ _ _ q395 (@Cash.Proof.aj ℝ q9 q396 q277)
   have q398 := @Cash.Proof.aLeaf ℝ q9 q184 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   let q399 := Cash.Proof.leaf ⟨0, 1, 1⟩ q184
   have q400 := Cash.Proof.right1 _ _ _ _ _ q398 (@Cash.Proof.aj ℝ q9 q363 q399)
   let q401 := Cash.Proof.node q396 q277
   let q402 := Cash.Proof.node q363 q399
   have q403 := Cash.Proof.both _ _ _ _ _ _ _ q397 q400 (@Cash.Proof.aj ℝ q9 q401 q402)
   have q404 := Cash.Proof.both _ _ _ _ _ _ _ q387 q403 (@Cash.Proof.aj ℝ _ q283 _)
   have q405 := Cash.Proof.both _ _ _ _ _ _ _ q385 q404 (@Cash.Proof.aj ℝ _ _ _)
   have q407 := @Cash.Proof.cLeaf ℝ q9 q174 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q408 := @Cash.Proof.cLeaf ℝ q9 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q409 := @Cash.Proof.both ℝ _ q212 q49 q380 q311 Cash.Proof.z Cash.Proof.z Cash.Proof.z q407 q408 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q410 := @Cash.Proof.cLeaf ℝ q9 q176 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q411 := @Cash.Proof.both ℝ _ q217 q213 q382 q357 Cash.Proof.z Cash.Proof.z Cash.Proof.z q409 q410 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q412 := @Cash.Proof.aLeaf ℝ q9 q24 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q413 := @Cash.Proof.both ℝ _ q223 q243 q384 q25 Cash.Proof.z q236 q236 q411 q412 (@Cash.Proof.azl ℝ q9 q236)
   have q414 := @Cash.Proof.cLeaf ℝ q9 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q415 := @Cash.Proof.right0 ℝ _ q264 q15 q65 Cash.Proof.z q15 q414 (@Cash.Proof.azl ℝ q9 q15)
   have q416 := @Cash.Proof.cLeaf ℝ q9 q191 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q417 := @Cash.Proof.cLeaf ℝ q9 q232 (⟨2, 0, 2⟩) (⟨0, 2, 2⟩) rfl
   have q418 := @Cash.Proof.both ℝ _ q199 q244 q390 q391 Cash.Proof.z Cash.Proof.z Cash.Proof.z q416 q417 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q419 := @Cash.Proof.cLeaf ℝ q9 q193 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q420 := @Cash.Proof.right0 ℝ _ q360 q14 q200 Cash.Proof.z q14 q419 (@Cash.Proof.azl ℝ q9 q14)
   have q421 := @Cash.Proof.both ℝ _ q247 q200 q393 q394 Cash.Proof.z q14 q14 q418 q420 (@Cash.Proof.azl ℝ q9 q14)
   have q422 := @Cash.Proof.both ℝ _ q249 q56 q396 q277 q14 Cash.Proof.z q14 q421 q275 (@Cash.Proof.azr ℝ q9 q14)
   have q423 := @Cash.Proof.cLeaf ℝ q9 q183 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q424 := @Cash.Proof.cLeaf ℝ q9 q184 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q425 := @Cash.Proof.both ℝ _ q204 q205 q363 q399 Cash.Proof.z Cash.Proof.z Cash.Proof.z q423 q424 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q426 := @Cash.Proof.both ℝ _ q251 q208 q401 q402 q14 Cash.Proof.z q14 q422 q425 (@Cash.Proof.azr ℝ q9 q14)
   have q427 := @Cash.Proof.both ℝ _ q65 q253 q283 (Cash.Proof.node q401 q402) q15 q14 q99 q415 q426 (@Cash.Proof.aj ℝ q9 q15 q14)
   have q428 := Cash.Proof.both _ _ _ _ _ _ _ q413 q427 (@Cash.Proof.aj ℝ q9 q236 q99)
   have q431 := fun (q1 : ¬q5 - blend q2 q6 q7 ≤ η / q8) => have q299 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q298 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q313 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q299
     (Cash.Proof.hmul _ _ _ _ _ q302 q307 q312) (@Cash.Proof.left0 ℝ _ q259 _ _ _ _ (@Cash.Proof.right0 ℝ _ q311 q25 q259 _ _ (@Cash.Proof.aj ℝ _ q259 q311) (@Cash.Proof.aj ℝ _ _ q25)) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q327 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q313 (Cash.Proof.hmul _ _ _ _ _ q315 q307 q320) (Cash.Proof.left1 _ _ _ _ _ q325 q326) :);
     have q406 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q327 q378 q405 :); have q429 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q257 q406 q428 :);
     have q430 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q31 q429 (@Cash.Proof.both ℝ _ q25 _ q236 q99 _ _ _ q235 q98 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q430 :)
   exact Classical.byContradiction q431)

end OAI.NumberTheory.RankCircuits.DES
