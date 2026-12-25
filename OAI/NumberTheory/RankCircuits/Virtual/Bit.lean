-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Virtual.InstallSensor

/-!
# A finite slab test suffices to copy a bit
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]


variable {K : Type} [Field K] {v : K →+* L}

lemma bit_band {d ε : ℝ} (hd : 0 < d) (he : 0 < ε) :
    ∃ i : Band, 2*ε ≤ i.a*d ∧ 2*d * Real.log ((2*i.a+i.b)/(i.a+i.b)) ≤ ε := by
  let a := 2*ε/d
  let b := a+2*d*a/ε
  have pa : 0 < a := by (set_option backward.isDefEq.respectTransparency false in
                         let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                         have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         have q4 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre ε 1 Cash.Proof.eps)
                         have q5 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q4 rfl
                         have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 2) (@Cash.Proof.normAtom ℝ q2 ε) q5
                         have q7 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre d⁻¹ 1 Cash.Proof.eps)
                         have q8 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL ε _ _ _ 1 q7) rfl
                         have q9 := Cash.Proof.normMul _ _ _ _ _ q6 (@Cash.Proof.normAtom ℝ q2 (d⁻¹)) q8
                         have q10 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (2 * ε) d) q9
                         let q11 := Cash.Proof.pre ε 1 (Cash.Proof.pre d⁻¹ 1 Cash.Proof.eps)
                         have q12 := @Cash.Proof.cLeaf ℝ q2 q11 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                         have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q10 q12) (@Cash.Proof.azl ℝ _ _)
                         have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q16 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
                         have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ε) q15 q16
                         have q18 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q17 he
                         have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q21 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d⁻¹ 1 Cash.Proof.eps))
                         have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (d⁻¹)) q20 q21
                         have q24 := fun (q19 : 0 < d⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q22 q19
                         let q26 := Cash.Proof.pre d 1 Cash.Proof.eps
                         have q27 := @Cash.Proof.cLeaf ℝ q2 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 d) q27
                         have q29 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q26)
                         have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q28 q29
                         have q32 := fun (q25 : d ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q30 q25
                         have q33 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 d))
                         have q35 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26)
                         have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 d) q15 q35
                         have q37 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q36 hd
                         have q38 := @Cash.Proof.cLeaf ℝ q2 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q40 := fun (q34 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q26)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q34 q37 q38)
                         have q41 := Or.resolve_right (Or.imp q24 q32 (And.left q33)) q40
                         have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL ε _ _ _ 1 q7) rfl
                         have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q11) rfl
                         have q44 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q18 q41 q42) (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q43
                         have q45 := @Cash.Proof.cLeaf ℝ q2 q11 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q47 := fun (q1 : ¬0 < a) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (Cash.Proof.negLT _ _ _ q1) :); have q46 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q14 q44 q45 :);
                           (Cash.Proof.hfalse q46 :)
                         exact Classical.byContradiction q47)
  have ab : a < b := by (set_option backward.isDefEq.respectTransparency false in
                         let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                         have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         let q4 := Cash.Proof.pre ε 1 Cash.Proof.eps
                         have q5 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q4) rfl
                         have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 2) (@Cash.Proof.normAtom ℝ q2 ε) q5
                         have q7 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre d⁻¹ 1 Cash.Proof.eps)
                         have q8 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL ε _ _ _ 1 q7) rfl
                         have q9 := Cash.Proof.normMul _ _ _ _ _ q6 (@Cash.Proof.normAtom ℝ q2 (d⁻¹)) q8
                         have q10 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (2 * ε) d) q9
                         have q11 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre d 1 Cash.Proof.eps)
                         have q12 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q11 rfl
                         have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 2) (@Cash.Proof.normAtom ℝ q2 d) q12
                         have q14 := Cash.Proof.preR ε _ _ _ 1 (Cash.Proof.preL d _ _ _ 1 q7)
                         have q15 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q14 rfl
                         have q16 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre ε⁻¹ 1 Cash.Proof.eps)
                         have q17 := Cash.Proof.preL d _ _ _ 1 (Cash.Proof.preL (d⁻¹) _ _ _ 1 q16)
                         have q18 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (Cash.Proof.preL ε _ _ _ 1 q17) rfl
                         have q19 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q13 q10 q15) (@Cash.Proof.normAtom ℝ q2 (ε⁻¹)) q18
                         have q20 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (2 * d * a) ε) q19
                         have q21 := Cash.Proof.normAdd _ _ _ _ _ q10 q20 (@Cash.Proof.ajs ℝ _ _ _)
                         have q22 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre ε 1 (Cash.Proof.pre d⁻¹ 1 Cash.Proof.eps)) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                         have q23 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre ε 1 (Cash.Proof.pre d 1 (Cash.Proof.pre d⁻¹ 1 (Cash.Proof.pre ε⁻¹ 1 Cash.Proof.eps)))) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                         have q24 := Cash.Proof.both _ _ _ _ _ _ _ q23 q22 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q25 := Cash.Proof.normSub _ _ _ _ _ q10 (Cash.Proof.normNeg _ _ _ q21 q24) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q22 (@Cash.Proof.azr ℝ _ _))
                         have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q28 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps))
                         have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 d) q27 q28
                         have q30 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q29 hd
                         have q31 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre ε 1 (Cash.Proof.pre d⁻¹ 1 Cash.Proof.eps))
                         have q32 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q31 rfl
                         have q33 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ q10 q27 (@Cash.Proof.azr ℝ _ _)) pa
                         have q34 := Cash.Proof.hmul _ _ _ _ _ q33 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) q32
                         have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                         have q36 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q30 q34 q35
                         have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q39 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε⁻¹ 1 Cash.Proof.eps))
                         have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (ε⁻¹)) q38 q39
                         have q42 := fun (q37 : 0 < ε⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q40 q37
                         have q44 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q45 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 ε) q44
                         have q46 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                         have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q45 q46
                         have q49 := fun (q43 : ε ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q47 q43
                         have q50 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 ε))
                         have q52 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                         have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ε) q27 q52
                         have q54 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q53 he
                         have q55 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q57 := fun (q51 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q51 q54 q55)
                         have q58 := Or.resolve_right (Or.imp q42 q49 (And.left q50)) q57
                         have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL ε _ _ _ 1 q17) rfl
                         have q60 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q36 q58 q59
                         have q61 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre ε 1 (Cash.Proof.pre d 1 (Cash.Proof.pre d⁻¹ 1 (Cash.Proof.pre ε⁻¹ 1 Cash.Proof.eps))))
                         have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q61 (@Eq.refl Bool true)
                         have q63 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q60 (@Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl) q62
                         have q65 := fun (q1 : ¬a < b) => have q26 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 (Cash.Proof.negLT _ _ _ q1) :); have q64 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q26 q63
                           (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) :); (Cash.Proof.hfalse q64 :)
                         exact Classical.byContradiction q65)
  refine ⟨⟨a,b,pa,ab⟩,show 2*ε ≤ a*d by (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                         let q5 := Cash.Proof.pre ε 1 Cash.Proof.eps
                                         have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 ε) q6
                                         let q8 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
                                         have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q7 (@Cash.Proof.azl ℝ q4 q8)
                                         have q11 := fun (q3 : ε = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q9 q3
                                         let q13 := Cash.Proof.pre ε⁻¹ 1 Cash.Proof.eps
                                         have q14 := Cash.Proof.preL ε _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q13)
                                         have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                                         have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ε) (@Cash.Proof.normAtom ℝ q4 (ε⁻¹)) q15
                                         have q17 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre ε 1 q13) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (Cash.Proof.normNeg _ _ _ q16 q17) (@Cash.Proof.aj ℝ _ _ _)
                                         have q20 := fun (q12 : ε * ε⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q18 q12
                                         have q21 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 ε))
                                         have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                         have q24 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                         have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ε) q23 q24
                                         have q26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 he
                                         have q27 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q29 := fun (q22 : Cash.Proof.Holds Cash.Proof.Kind.eq q8) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q22 q26 q27)
                                         have q30 := Or.resolve_left (Or.imp q11 q20 (And.right (And.right q21))) q29
                                         let q31 := Cash.Proof.pre d⁻¹ 1 Cash.Proof.eps
                                         have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 (Cash.Proof.pre d 1 q31)) rfl
                                         have q33 := Cash.Proof.preR (d⁻¹) _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q13)
                                         have q34 := Cash.Proof.preL ε _ _ _ 1 (Cash.Proof.preR d _ _ _ 1 q33)
                                         have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q34 rfl
                                         have q36 := Cash.Proof.mulL _ _ _ _ _ _ q32 q35 (@Cash.Proof.ajs ℝ _ _ _)
                                         have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 (Cash.Proof.pre d 1 q31)) rfl
                                         have q38 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre ε 1 (Cash.Proof.pre d 1 (Cash.Proof.pre d⁻¹ 1 q13)))
                                         have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q38 (@Eq.refl Bool true)
                                         have q40 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 (Cash.Proof.pre d 1 (Cash.Proof.pre d⁻¹ 1 q13)))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d 1 q31))
                                         have q41 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q30 q36) (Cash.Proof.mulL _ _ _ _ _ _ q39 q37 q40)
                                         have q42 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q5) rfl
                                         have q43 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 ε) q42
                                         have q44 := Cash.Proof.preL ε _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q31)
                                         have q45 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q44 rfl
                                         have q46 := Cash.Proof.normMul _ _ _ _ _ q43 (@Cash.Proof.normAtom ℝ q4 (d⁻¹)) q45
                                         have q47 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (2 * ε) d) q46
                                         have q48 := Cash.Proof.preR d _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q31)
                                         have q49 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL ε _ _ _ 1 q48) rfl
                                         have q50 := Cash.Proof.normMul _ _ _ _ _ q47 (@Cash.Proof.normAtom ℝ q4 d) q49
                                         have q51 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre ε 1 (Cash.Proof.pre d 1 q31)) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                         have q52 := Cash.Proof.normSub _ _ _ _ _ q43 (Cash.Proof.normNeg _ _ _ q50 q51) (@Cash.Proof.ajs ℝ _ _ _)
                                         have q54 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                         have q55 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre ε 1 (Cash.Proof.pre d 1 q31))
                                         have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) q55 (@Eq.refl Bool true)
                                         have q57 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre ε 1 (Cash.Proof.pre d 1 q31))) (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                         have q60 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                         have q61 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13)
                                         have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (ε⁻¹)) q60 q61
                                         have q64 := fun (q59 : 0 < ε⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q62 q59
                                         have q67 := fun (q65 : ε ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 q65
                                         have q70 := fun (q68 : Cash.Proof.Holds Cash.Proof.Kind.ge q8) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q68 q26 q27)
                                         have q71 := Or.resolve_right (Or.imp q64 q67 (And.left q21)) q70
                                         have q72 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ ε _ q13 _ 1 (@Cash.Proof.preL ℝ _ d q31 q13 _ 1 (@Cash.Proof.preL ℝ _ _ _ q13 q13 1
                                           (@Cash.Proof.epsL ℝ q4 q13)))) rfl
                                         have q73 := Cash.Proof.mulL _ _ _ _ _ _ q72 q15 (@Cash.Proof.aj ℝ _ _ _)
                                         let q76 := Cash.Proof.pre d 1 Cash.Proof.eps
                                         have q77 := @Cash.Proof.cLeaf ℝ q4 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q78 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 d) q77
                                         have q79 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q76)
                                         have q80 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q78 q79
                                         have q82 := fun (q75 : d = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q80 q75
                                         have q84 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre d 1 q31) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q85 := Cash.Proof.preL d _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q31)
                                         have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 rfl
                                         have q87 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 d) (@Cash.Proof.normAtom ℝ q4 (d⁻¹)) q86
                                         have q88 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (Cash.Proof.normNeg _ _ _ q87 q84) (@Cash.Proof.aj ℝ _ _ _)
                                         have q90 := fun (q83 : d * d⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q88 q83
                                         have q91 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 d))
                                         have q93 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q76)
                                         have q94 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 d) q23 q93
                                         have q95 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q94 hd
                                         have q96 := @Cash.Proof.cLeaf ℝ q4 q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q98 := fun (q92 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q76)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q92 q95 q96)
                                         have q99 := Or.resolve_left (Or.imp q82 q90 (And.right (And.right q91))) q98
                                         have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                         have q101 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 (Cash.Proof.pre d 1 q31)) rfl
                                         have q102 := Cash.Proof.mulL _ _ _ _ _ _ q100 q101 (@Cash.Proof.aj ℝ _ _ _)
                                         have q103 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q99 q102) q30 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.aj ℝ _ _ _)
                                           (@Cash.Proof.azl ℝ _ _))
                                         have q106 := fun (q1 : ¬2 * ε ≤ a * d) => have q53 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q52 (Cash.Proof.negLE _ _ _ q1) :); have q58 := (Cash.Proof.hmul _ _ _ _ _ q53
                                           (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q56 q54 q57) :); have q74 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q58 q71 q73 :);
                                           have q104 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q74 q103 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q17 (@Cash.Proof.azr ℝ _ _))
                                           (@Cash.Proof.aj ℝ _ _ _)) :); have q105 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q41 q104 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                           (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q105 :)
                                         exact Classical.byContradiction q106), ?_⟩
  change 2*d * Real.log ((2*a+b)/(a+b)) ≤ ε
  have u := Real.log_le_sub_one_of_pos (show 0 < (2*a+b)/(a+b) by (set_option backward.isDefEq.respectTransparency false in
                                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                   let q3 := a + b
                                                                   let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                   let q5 := Cash.Proof.pre a 1 Cash.Proof.eps
                                                                   have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q6
                                                                   have q8 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                                                   have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b) q7 q8
                                                                   have q10 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.gt _ _ _ q9 ab
                                                                   have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                   have q12 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                                                   have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q11 q12
                                                                   have q14 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 pa
                                                                   have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                                   have q16 := Cash.Proof.hmul _ _ _ _ _ q14 (@Cash.Proof.hpos ℝ q4 (⟨3, 0, 0⟩) rfl) q15
                                                                   have q17 := @Cash.Proof.aLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q18 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ q5)
                                                                   have q19 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q10 q16 (Cash.Proof.left1 _ _ _ _ _ q17 q18)
                                                                   have q22 := fun (q20 : 0 < q3⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                                                                     (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q20
                                                                   have q24 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q25 := Cash.Proof.both _ _ _ _ _ _ _ q24 q6 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                   have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ a b _ _ _ (@Cash.Proof.normAtom ℝ q4 a) (@Cash.Proof.normAtom ℝ q4 b) (@Cash.Proof.ajs ℝ _ _ _)) q25
                                                                   have q27 := @Cash.Proof.azl ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5))
                                                                   have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q26 q27
                                                                   have q30 := fun (q23 : q3 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 q23
                                                                   have q31 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 q3))
                                                                   have q33 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q34 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q35 := Cash.Proof.both _ _ _ _ _ _ _ q33 q34 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                   have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                                   have q37 := Cash.Proof.hmul _ _ _ _ _ q14 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q36
                                                                   have q38 := @Cash.Proof.aLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q39 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                                                   have q40 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q10 q37 (Cash.Proof.left1 _ _ _ _ _ q38 q39)
                                                                   have q42 := fun (q32 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                                     ⟨0, 1, 0⟩ q5))) => have q41 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q32 q40 q35 :); (Cash.Proof.hfalse q41 :)
                                                                   have q43 := Or.resolve_right (Or.imp q22 q30 (And.left q31)) q42
                                                                   have q44 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps)
                                                                   have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL b _ _ _ 1 q44) rfl
                                                                   have q46 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q44) rfl
                                                                   have q47 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 (Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre a 1
                                                                     (Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps)))
                                                                   have q48 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q19 q43 (Cash.Proof.mulL _ _ _ _ _ _ q45 q46 q47)
                                                                   have q49 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q5) rfl
                                                                   have q50 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 a) q49
                                                                   have q51 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q5) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                                                                   have q52 := Cash.Proof.normAdd _ _ _ _ _ q50 (@Cash.Proof.normAtom ℝ q4 b) q51
                                                                   have q53 := Cash.Proof.normMul _ _ _ _ _ q52 (@Cash.Proof.normAtom ℝ q4 (q3⁻¹)) (Cash.Proof.mulL _ _ _ _ _ _ q45 q46 q47)
                                                                   have q54 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (2 * a + b) q3) q53
                                                                   have q55 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre b 1 (Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q56 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre a 1 (Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps)) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                   have q57 := Cash.Proof.both _ _ _ _ _ _ _ q55 q56 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                   have q58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (Cash.Proof.normNeg _ _ _ q54 q57) (@Cash.Proof.azl ℝ _ _)
                                                                   have q61 := fun (q1 : ¬0 < (2 * a + b) / q3) => have q59 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q58 (@Cash.Proof.negLT ℝ _ _ _ q1) :);
                                                                     have q60 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q48 q59 q57 :); (Cash.Proof.hfalse q60 :)
                                                                   exact Classical.byContradiction q61))
  have h : (b-a)*ε = 2*d*a := by dsimp only [b]; (set_option backward.isDefEq.respectTransparency false in
                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  let q3 := 2 * d * a
                                                  let q4 := (a + q3 / ε - a) * ε
                                                  let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                  let q7 := Cash.Proof.pre ε 1 Cash.Proof.eps
                                                  have q8 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 ε) q8
                                                  have q10 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                                                  have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q9 q10
                                                  have q13 := fun (q5 : ε = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q11 q5
                                                  let q15 := Cash.Proof.pre ε⁻¹ 1 Cash.Proof.eps
                                                  have q16 := Cash.Proof.preL ε _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q15)
                                                  have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                                                  have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 ε) (@Cash.Proof.normAtom ℝ q6 (ε⁻¹)) q17
                                                  have q19 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre ε 1 q15) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (Cash.Proof.normNeg _ _ _ q18 q19) (@Cash.Proof.aj ℝ _ _ _)
                                                  have q22 := fun (q14 : ε * ε⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q20 q14
                                                  have q23 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 ε))
                                                  have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                  have q26 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
                                                  have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 ε) q25 q26
                                                  have q28 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 he
                                                  have q29 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q31 := fun (q24 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q24 q28 q29)
                                                  have q32 := Or.resolve_left (Or.imp q13 q22 (And.right (And.right q23))) q31
                                                  have q33 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre a 1 (Cash.Proof.pre d 1 Cash.Proof.eps))
                                                  have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                                                  have q35 := Cash.Proof.preR d _ _ _ 1 (@Cash.Proof.epsR ℝ q6 (Cash.Proof.pre ε 1 q15))
                                                  have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR a _ _ _ 1 q35) (@Eq.refl Bool true)
                                                  have q37 := Cash.Proof.mulL _ _ _ _ _ _ q34 q36 (@Cash.Proof.ajs ℝ _ _ _)
                                                  have q39 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre d 1 Cash.Proof.eps)
                                                  have q40 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q39 rfl
                                                  have q41 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.normAtom ℝ q6 d) q40
                                                  have q42 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre d 1 Cash.Proof.eps)
                                                  have q43 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preR a _ _ _ 1 q42) rfl
                                                  have q44 := Cash.Proof.normMul _ _ _ _ _ q41 (@Cash.Proof.normAtom ℝ q6 a) q43
                                                  have q45 := Cash.Proof.preL d _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q15)
                                                  have q46 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q45) rfl
                                                  have q47 := Cash.Proof.normMul _ _ _ _ _ q44 (@Cash.Proof.normAtom ℝ q6 (ε⁻¹)) q46
                                                  have q48 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) (Eq.trans (@Cash.Rules.div_rule ℝ q6 q3 ε) q47) (@Cash.Proof.ajs ℝ _ _ _)
                                                  have q49 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 a) q49
                                                  have q51 := Cash.Proof.normSub _ _ _ _ _ q48 q50 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q49 (@Cash.Proof.azr ℝ _ _))
                                                  have q52 := Cash.Proof.preR ε _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q15)
                                                  have q53 := Cash.Proof.preL a _ _ _ 1 (Cash.Proof.preL d _ _ _ 1 q52)
                                                  have q54 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q53 rfl
                                                  have q55 := Cash.Proof.normMul _ _ _ _ _ q51 (@Cash.Proof.normAtom ℝ q6 ε) q54
                                                  have q56 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre a 1 (Cash.Proof.pre d 1 (Cash.Proof.pre ε 1 q15))) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                  have q57 := Cash.Proof.normSub _ _ _ _ _ q44 (Cash.Proof.normNeg _ _ _ q55 q56) (@Cash.Proof.ajs ℝ _ _ _)
                                                  have q58 := fun (q38 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q3) => Cash.Proof.certify _ _ _ _ q57 q38
                                                  have q60 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre a 1 (Cash.Proof.pre d 1 Cash.Proof.eps)) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                  have q61 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre a 1 (Cash.Proof.pre d 1 (Cash.Proof.pre ε 1 q15)))) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre a 1
                                                    (Cash.Proof.pre d 1 Cash.Proof.eps)))
                                                  have q62 := Cash.Proof.normSub _ _ _ _ _ q55 (Cash.Proof.normNeg _ _ _ q44 q60) q61
                                                  have q63 := fun (q59 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q4) => Cash.Proof.certify _ _ _ _ q62 q59
                                                  have q65 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre a 1 (Cash.Proof.pre d 1 Cash.Proof.eps))
                                                  have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q65 rfl
                                                  have q67 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre a 1 (Cash.Proof.pre d 1 (Cash.Proof.pre ε 1 q15)))
                                                  have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q67 (@Eq.refl Bool true)
                                                  have q69 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 (Cash.Proof.pre d 1 (Cash.Proof.pre ε 1 q15)))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1
                                                    (Cash.Proof.pre d 1 Cash.Proof.eps)))
                                                  have q70 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q32 q37) (Cash.Proof.mulL _ _ _ _ _ _ q68 q66 q69)
                                                  have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) q65 rfl
                                                  have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q67 rfl
                                                  have q73 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre a 1 (Cash.Proof.pre d 1 (Cash.Proof.pre ε 1 q15)))) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre a 1
                                                    (Cash.Proof.pre d 1 Cash.Proof.eps)))
                                                  have q74 := Cash.Proof.heqMul _ _ _ q70 (Cash.Proof.mulL _ _ _ _ _ _ q72 q71 q73)
                                                  have q75 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q65 rfl
                                                  have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q67 rfl
                                                  have q77 := Cash.Proof.heqMul _ _ _ q74 (Cash.Proof.mulL _ _ _ _ _ _ q76 q75 q61)
                                                  have q79 := fun (q64 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre a 1 (Cash.Proof.pre d 1 (Cash.Proof.pre ε 1 q15)))) (Cash.Proof.leaf
                                                    ⟨2, 0, 0⟩ (Cash.Proof.pre a 1 (Cash.Proof.pre d 1 Cash.Proof.eps))))) => have q78 := (Cash.Proof.hadd _ _ _ _ _ q64 q77 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
                                                    (@Eq.refl Bool true)) q60 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q78 :)
                                                  have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) q65 rfl
                                                  have q82 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q67 rfl
                                                  have q85 := fun (q1 : ¬q4 = q3) => have q80 := (Or.resolve_left (Or.imp q58 q63 (Cash.Proof.neCases _ _ _ q1)) q79 :); have q83 := (Cash.Proof.hmul _ _ _ _ _ q80 (@Cash.Proof.hpos ℝ q6
                                                    (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q82 q81 q69) :); have q84 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q32 q37) q83
                                                    (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :);
                                                    (Cash.Proof.hfalse q84 :)
                                                  exact Classical.byContradiction q85)
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := a + b
   let q4 := Real.log ((2 * a + b) / q3)
   let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q7 := Cash.Proof.pre b 1 Cash.Proof.eps
   have q8 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q9 := Cash.Proof.pre a 1 Cash.Proof.eps
   have q10 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := Cash.Proof.both _ _ _ _ _ _ _ q8 q10 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ a b _ _ _ (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.ajs ℝ _ _ _)) q11
   let q13 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
   have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q12 (@Cash.Proof.azl ℝ q6 q13)
   have q16 := fun (q5 : q3 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q14 q5
   let q18 := Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps
   have q19 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q18)
   have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
   have q21 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q18)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
   let q23 := Cash.Proof.pre b 1 q18
   let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
   let q25 := Cash.Proof.pre a 1 q18
   let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
   have q27 := Cash.Proof.mulL _ _ _ _ _ _ q20 q22 (@Cash.Proof.aj ℝ q6 q24 q26)
   have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ a b _ _ _ (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q6 (q3⁻¹)) q27
   have q29 := @Cash.Proof.cLeaf ℝ q6 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q30 := @Cash.Proof.cLeaf ℝ q6 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q31 := @Cash.Proof.both ℝ _ q24 q26 (Cash.Proof.leaf ⟨0, 1, 0⟩ q23) (Cash.Proof.leaf ⟨0, 1, 0⟩ q25) Cash.Proof.z Cash.Proof.z Cash.Proof.z q29 q30 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (Cash.Proof.normNeg _ _ _ q28 q31) (@Cash.Proof.aj ℝ _ _ _)
   have q34 := fun (q17 : q3 * q3⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q32 q17
   have q35 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q3))
   have q37 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ b a _ _ _ (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.normNeg ℝ _ a _ _ (@Cash.Proof.normAtom ℝ _ a) q10) (@Cash.Proof.aj ℝ _ _ _)) ab
   have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q39 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
   have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) q38 q39
   have q41 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q40 pa
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q9) rfl
   have q43 := Cash.Proof.hmul _ _ _ _ _ q41 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q42
   have q44 := @Cash.Proof.aLeaf ℝ q6 q9 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   have q45 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
   have q46 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q37 q43 (Cash.Proof.left1 _ _ _ _ _ q44 q45)
   have q47 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q48 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q49 := Cash.Proof.both _ _ _ _ _ _ _ q47 q48 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q51 := fun (q36 : Cash.Proof.Holds Cash.Proof.Kind.eq q13) => have q50 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q36 q46 q49 :); (Cash.Proof.hfalse q50 :)
   have q52 := Or.resolve_left (Or.imp q16 q34 (And.right (And.right q35))) q51
   have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q23) (@Eq.refl Bool true)
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q25) (@Eq.refl Bool true)
   have q56 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q23) (Cash.Proof.leaf ⟨0, 1, 0⟩ q25) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q24 q26 (Cash.Proof.node q24 q26) q54 q55 (@Cash.Proof.aj ℝ q6 q24 q26)
   have q57 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q24 q26)
   have q58 := Cash.Proof.heqMul _ _ _ q52 (Cash.Proof.mulL _ _ _ _ _ _ q53 q56 q57)
   have q61 := fun (q59 : 0 < q3⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (q3⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6)
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q59
   have q64 := fun (q62 : q3 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 q62
   have q67 := fun (q65 : Cash.Proof.Holds Cash.Proof.Kind.ge q13) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q13 _ _ q65 q46 q49)
   have q68 := Or.resolve_right (Or.imp q61 q64 (And.left q35)) q67
   have q69 := @Cash.Proof.aLeaf ℝ q6 q25 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q70 := Cash.Proof.leaf ⟨2, 0, 0⟩ q25
   have q71 := Cash.Proof.left1 _ _ _ _ _ q69 (@Cash.Proof.aj ℝ q6 q24 q70)
   let q72 := Cash.Proof.node q24 q70
   have q73 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q72
   have q74 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q58 (Cash.Proof.hmul _ _ _ _ _ q41 q68 q22) (Cash.Proof.left1 _ _ _ _ _ q71 q73)
   let q75 := Cash.Proof.pre ε 1 Cash.Proof.eps
   let q76 := Cash.Proof.leaf ⟨1, 0, 0⟩ q75
   have q77 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 ε) q38 (@Cash.Proof.azr ℝ q6 q76)
   have q78 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q77 he
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 q75) rfl
   have q80 := Cash.Proof.preR ε _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q23)
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q80 rfl
   have q82 := Cash.Proof.preR ε _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q25)
   have q83 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q82 rfl
   let q84 := Cash.Proof.pre ε 1 q23
   let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ q84
   let q86 := Cash.Proof.pre ε 1 q25
   let q87 := Cash.Proof.leaf ⟨2, 0, 0⟩ q86
   have q88 := Cash.Proof.mulL _ _ _ _ _ _ q81 q83 (@Cash.Proof.aj ℝ q6 q85 q87)
   have q89 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q75) (Cash.Proof.node q85 q87)
   have q90 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q74 q78 (Cash.Proof.mulL _ _ _ _ _ _ q79 q88 q89)
   have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q75) rfl
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q80 rfl
   have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q82 rfl
   let q94 := Cash.Proof.leaf ⟨0, 1, 0⟩ q84
   let q95 := Cash.Proof.leaf ⟨0, 1, 0⟩ q86
   have q96 := Cash.Proof.mulL _ _ _ _ _ _ q92 q93 (@Cash.Proof.aj ℝ q6 q94 q95)
   have q97 := @Cash.Proof.ajs ℝ q6 q76 (Cash.Proof.node q94 q95)
   have q98 := Cash.Proof.heqMul _ _ _ q52 (Cash.Proof.mulL _ _ _ _ _ _ q91 q96 q97)
   have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q75) rfl
   have q100 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) (@Cash.Proof.epsR ℝ q6 q84) (@Eq.refl Bool true)
   have q101 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) (@Cash.Proof.epsR ℝ q6 q86) (@Eq.refl Bool true)
   let q102 := Cash.Proof.leaf ⟨0, 3, 1⟩ q84
   let q103 := Cash.Proof.leaf ⟨0, 3, 1⟩ q86
   have q104 := Cash.Proof.mulL _ _ _ _ _ _ q100 q101 (@Cash.Proof.aj ℝ q6 q102 q103)
   let q105 := Cash.Proof.node q102 q103
   have q106 := @Cash.Proof.aj ℝ q6 q105 (Cash.Proof.leaf ⟨3, 0, 1⟩ q75)
   have q107 := Cash.Proof.heqMul _ _ _ q98 (Cash.Proof.mulL _ _ _ _ _ _ q104 q99 q106)
   let q108 := Cash.Proof.pre d 1 Cash.Proof.eps
   have q109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q108) rfl
   have q110 := Cash.Proof.preR d _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q23)
   have q111 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q110 rfl
   have q112 := Cash.Proof.preR d _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q25)
   have q113 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q112 rfl
   let q114 := Cash.Proof.pre d 1 q23
   let q115 := Cash.Proof.leaf ⟨0, 1, 0⟩ q114
   let q116 := Cash.Proof.pre d 1 q25
   let q117 := Cash.Proof.leaf ⟨0, 1, 0⟩ q116
   have q118 := Cash.Proof.mulL _ _ _ _ _ _ q111 q113 (@Cash.Proof.aj ℝ q6 q115 q117)
   let q119 := Cash.Proof.leaf ⟨1, 0, 0⟩ q108
   let q120 := Cash.Proof.node q115 q117
   have q121 := Cash.Proof.mulL _ _ _ _ _ _ q109 q118 (@Cash.Proof.aj ℝ q6 q119 q120)
   have q122 := Cash.Proof.hadd _ _ _ _ _ q107 (Cash.Proof.heqMul _ _ _ q52 q121) (@Cash.Proof.both ℝ _ q105 _ q119 q120 _ _ _ (@Cash.Proof.aj ℝ _ q105 q119) (@Cash.Proof.aj ℝ _ _ q120) (@Cash.Proof.aj ℝ _ _ _))
   have q123 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q108) rfl
   have q124 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.normAtom ℝ q6 d) q123
   let q125 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q126 := Cash.Proof.preL d _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q125)
   have q127 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q126 (@Eq.refl Bool true)
   have q128 := Cash.Proof.normMul _ _ _ _ _ q124 (@Cash.Proof.normAtom ℝ q6 q4) q127
   have q129 := @Cash.Proof.cLeaf ℝ q6 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q130 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 ε) q129
   have q131 := Cash.Proof.normSub _ _ _ _ _ q128 q130 (@Cash.Proof.aj ℝ _ _ _)
   have q133 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q75) rfl
   let q134 := Cash.Proof.pre d 1 q125
   have q135 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q134) (@Eq.refl Bool true)
   let q136 := Cash.Proof.leaf ⟨1, 0, 0⟩ q134
   have q137 := @Cash.Proof.aj ℝ q6 q136 (Cash.Proof.leaf ⟨0, 1, 1⟩ q75)
   let q139 := Cash.Proof.node q136 q119
   have q140 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q119 q136) (@Cash.Proof.aj ℝ q6 q105 q139)
   have q141 := @Cash.Proof.aLeaf ℝ q6 q75 (⟨3, 0, 1⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) rfl
   have q142 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨3, 0, 1⟩ q75) q120 (Cash.Proof.leaf ⟨0, 1, 1⟩ q75) q76 (Cash.Proof.node q76 q120) q141 (@Cash.Proof.aj ℝ q6 q76 q120)
   have q143 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q105 q139) (Cash.Proof.node q76 q120)
   have q145 := Cash.Proof.preL d _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q9)
   have q146 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q145 rfl
   have q147 := Cash.Proof.normMul _ _ _ _ _ q124 (@Cash.Proof.normAtom ℝ q6 a) q146
   have q148 := Cash.Proof.preR ε _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q7)
   have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q148 rfl
   have q150 := Cash.Proof.preR ε _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q9)
   have q151 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q150 rfl
   have q152 := Cash.Proof.mulL _ _ _ _ _ _ q149 q151 (@Cash.Proof.aj ℝ _ _ _)
   have q153 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ b a _ _ _ (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.normNeg ℝ _ a _ _ (@Cash.Proof.normAtom ℝ q6 a) q10) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q6 ε) q152
   let q154 := Cash.Proof.pre ε 1 q7
   have q155 := @Cash.Proof.cLeaf ℝ q6 q154 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q156 := Cash.Proof.pre ε 1 q9
   have q157 := @Cash.Proof.cLeaf ℝ q6 q156 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q158 := Cash.Proof.both _ _ _ _ _ _ _ q155 q157 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q159 := Cash.Proof.normSub _ _ _ _ _ q147 (Cash.Proof.normNeg _ _ _ q153 q158) (@Cash.Proof.ajs ℝ _ _ _)
   have q160 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q159 h
   have q161 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 (Cash.Proof.pre d 1 q9)) rfl
   have q162 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q154) rfl
   have q163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q156) rfl
   have q164 := Cash.Proof.mulL _ _ _ _ _ _ q162 q163 (@Cash.Proof.aj ℝ _ _ _)
   have q165 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q154) (Cash.Proof.leaf ⟨0, 1, 0⟩ q156)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre d 1 q9))
   have q166 := Cash.Proof.heqMul _ _ _ q160 (Cash.Proof.mulL _ _ _ _ _ _ q164 q161 q165)
   have q167 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (Cash.Proof.preL d _ _ _ 1 q21) rfl
   have q168 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL ε _ _ _ 1 q19) rfl
   have q169 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL ε _ _ _ 1 q21) rfl
   have q170 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q154) (Cash.Proof.leaf ⟨0, 1, 0⟩ q156) (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) q85 q95 (Cash.Proof.node q85 q95) q168 q169 (@Cash.Proof.aj ℝ q6 q85 q95)
   have q171 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q85 q95) (Cash.Proof.leaf ⟨0, 2, 0⟩ q116)
   have q172 := Cash.Proof.heqMul _ _ _ q166 (Cash.Proof.mulL _ _ _ _ _ _ q170 q167 q171)
   have q173 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q116) (@Eq.refl Bool true)
   have q174 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q84) rfl
   have q175 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q86) rfl
   let q176 := Cash.Proof.leaf ⟨1, 0, 1⟩ q84
   let q177 := Cash.Proof.leaf ⟨0, 1, 1⟩ q86
   have q178 := Cash.Proof.mulL _ _ _ _ _ _ q174 q175 (@Cash.Proof.aj ℝ q6 q176 q177)
   let q179 := Cash.Proof.node q176 q177
   have q180 := Cash.Proof.mulL _ _ _ _ _ _ q178 q173 (@Cash.Proof.aj ℝ q6 q179 q117)
   have q181 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 d) q38 (@Cash.Proof.azr ℝ q6 q119)
   have q182 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q181 hd
   have q183 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q9) rfl
   have q184 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.normAtom ℝ q6 a) q183
   have q185 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ q9) (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
   have q186 := Cash.Proof.normAdd _ _ _ _ _ q184 (@Cash.Proof.normAtom ℝ q6 b) q185
   have q187 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q21 rfl
   have q188 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨2, 0, 0⟩ q9) (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) q24 q70 q72 q20 q187 (@Cash.Proof.aj ℝ q6 q24 q70)
   have q189 := Cash.Proof.normMul _ _ _ _ _ q186 (@Cash.Proof.normAtom ℝ q6 (q3⁻¹)) q188
   have q190 := Eq.trans (@Cash.Rules.div_rule ℝ q6 (2 * a + b) q3) q189
   have q191 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q192 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q6) q191
   have q193 := @Cash.Proof.ajs ℝ q6 q72 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q194 := @Cash.Proof.cLeaf ℝ q6 q125 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q195 := Cash.Proof.leaf ⟨0, 1, 0⟩ q125
   have q196 := @Cash.Proof.normNeg ℝ _ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q125) q195 (@Cash.Proof.normAtom ℝ q6 q4) q194
   have q197 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q195
   have q198 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q195) q72
   have q199 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q190 q192 q193) q196 (Cash.Proof.left0 _ _ _ _ _ q197 q198)
   have q200 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q199 u
   have q201 := @Cash.Proof.preL ℝ _ d Cash.Proof.eps q23 q23 1 (@Cash.Proof.epsL ℝ q6 q23)
   have q202 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q201 (@Eq.refl Bool true)
   have q203 := @Cash.Proof.preL ℝ _ d Cash.Proof.eps q25 q25 1 (@Cash.Proof.epsL ℝ q6 q25)
   have q204 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q203 (@Eq.refl Bool true)
   let q205 := Cash.Proof.leaf ⟨1, 0, 0⟩ q114
   let q206 := Cash.Proof.leaf ⟨2, 0, 0⟩ q116
   have q207 := Cash.Proof.mulR _ _ _ _ _ _ q202 q204 (@Cash.Proof.aj ℝ q6 q205 q206)
   have q208 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q108) rfl
   have q209 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q126 rfl
   let q210 := Cash.Proof.leaf ⟨0, 1, 0⟩ q134
   have q211 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q108) q210
   let q212 := Cash.Proof.node q210 (Cash.Proof.leaf ⟨0, 1, 0⟩ q108)
   have q213 := @Cash.Proof.aj ℝ q6 q212 (Cash.Proof.node q205 q206)
   have q214 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q208 q209 q211) q207 q213
   have q215 := @Cash.Proof.aLeaf ℝ q6 q116 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   let q216 := Cash.Proof.leaf ⟨1, 0, 0⟩ q116
   have q217 := Cash.Proof.right1 _ _ _ _ _ q215 (@Cash.Proof.aj ℝ q6 q205 q216)
   have q218 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q179 q212) (Cash.Proof.node q205 q216)
   have q219 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q179 q212) q217 q218
   have q220 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q172 q180) (Cash.Proof.hmul _ _ _ _ _ q182 q200 q214) q219
   have q221 := @Cash.Proof.cLeaf ℝ q6 q134 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q222 := @Cash.Proof.cLeaf ℝ q6 q108 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q223 := @Cash.Proof.both ℝ _ q136 q119 q210 (Cash.Proof.leaf ⟨0, 1, 0⟩ q108) Cash.Proof.z Cash.Proof.z Cash.Proof.z q221 q222 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q224 := @Cash.Proof.aLeaf ℝ q6 q84 (⟨0, 3, 1⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) rfl
   have q225 := @Cash.Proof.aLeaf ℝ q6 q86 (⟨0, 3, 1⟩) (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) rfl
   let q226 := Cash.Proof.leaf ⟨0, 2, 0⟩ q86
   have q227 := Cash.Proof.both _ _ _ _ _ _ _ q224 q225 (@Cash.Proof.aj ℝ q6 q94 q226)
   let q228 := Cash.Proof.node q94 q226
   have q229 := Cash.Proof.both _ _ _ _ _ _ _ q227 q223 (@Cash.Proof.azr ℝ q6 q228)
   have q230 := @Cash.Proof.cLeaf ℝ q6 q114 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q231 := @Cash.Proof.cLeaf ℝ q6 q116 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q232 := @Cash.Proof.both ℝ _ q115 q117 q205 q216 Cash.Proof.z Cash.Proof.z Cash.Proof.z q230 q231 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q233 := @Cash.Proof.left1 ℝ _ q76 q120 (Cash.Proof.node q205 q216) Cash.Proof.z q76 q232 (@Cash.Proof.azr ℝ q6 q76)
   have q234 := Cash.Proof.both _ _ _ _ _ _ _ q229 q233 (@Cash.Proof.aj ℝ q6 q228 q76)
   have q237 := fun (q1 : ¬2 * d * q4 ≤ ε) => have q132 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q131 (@Cash.Proof.negLE ℝ _ _ ε q1) :); have q138 := (Cash.Proof.hmul _ _ _ _ _ q132 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q135 q133 q137) :); have q144 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q122 q138 (Cash.Proof.both _ _ _ _ _ _ _ q140 q142 q143) :);
     have q235 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q144 q220 q234 :); have q236 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q90 q235 (@Cash.Proof.both ℝ _ _ _ q228 q76 _ _ _
     (@Cash.Proof.both ℝ _ q85 q87 q94 q226 _ _ _ (@Cash.Proof.cLeaf ℝ _ q84 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q86 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q75 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q236 :)
   exact Classical.byContradiction q237)

abbrev bitWord (S : Scene) (L : Type) [NormedField L] {α : Type} (z : α → Bool) : Word S L α :=
  .leaf (fun j => if z j then 1 else 0)

def Quiet (F : Frame S) (d ε : ℝ) (T : Finset Band) {α : Type}
    (N : Word S L α → ℝ) (z : α → Bool) :=
  ∀ j ∈ T, N ((bitWord S L z).cut F (F.slab j) (F.slab_cell j)) ≤ exp (ε-d*j.a)

lemma copy_bit (I : Integral v) (F : Frame S) (d ε : ℝ) (hd : 0 < d) (he : 0 < ε) :
    ∃ T, ∀ {α : Type} [Finite α] [Nonempty α] (W : World S v α)
      {x : ℝ} {z : α → Bool}, W.c.Holds (S.core x) z →
      Quiet F d ε T (W.profile x) z →
      W.eng.cost (W.c + Config.record (S.core (x+d)) z) W.tape ≤ W.eng.cost W.c W.tape + ε := by
  obtain ⟨i,ia,fee⟩ := bit_band hd he
  obtain ⟨T,m⟩ := mesh F i (div_pos he hd)
  refine ⟨T, ?_⟩
  intro α _ _ W x z hz q
  let b : Sensor K α := ⟨i,fun j => if z j then 1 else 0,x,d⟩
  have hx : Interior b x := by simp [Interior,Sensor.plus,Sensor.minus,b,hd]
  have hr : W.c.Holds (S.core x) b.read := hz.comp (fun o => if o then 1 else 0)
  suffices known : W.Known b x F by
    apply (W.eng.bit W.good z i x d hd).trans
    exact add_le_add (World.install_sensor I hx hr known).le (EReal.coe_le_coe fee)
  have bit : readWord S v b = bitWord S L z := by
    apply congrArg Word.leaf; funext j; cases e : z j <;> simp [readVal,b,e]
  unfold World.Known
  rw [show b.lo x = i.a by simp [Sensor.lo,b,Sensor.plus,hd.ne'],
      show b.hi x = i.b by simp [Sensor.hi,b,Sensor.minus,hd.ne'],bit]
  apply to_slabs
  apply via_mesh_slab (W.realistic x) m
  intro j hj
  refine ⟨d*j.a-ε,fun r hr => ?_,by simpa using q j hj⟩
  apply (min_le_left ..).trans
  simp only [Sensor.plus,b]
  (set_option backward.isDefEq.respectTransparency false in
   let qq3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let qq4 := Cash.Proof.pre d 1 Cash.Proof.eps
   have qq5 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 d) qq5
   have qq7 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq4)
   have qq8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq3) qq6 qq7
   have qq10 := fun (qq2 : d = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq8 qq2
   have qq12 := @Cash.Proof.epsL ℝ qq3 (Cash.Proof.pre d⁻¹ 1 Cash.Proof.eps)
   have qq13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d _ _ _ 1 qq12) rfl
   have qq14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 d) (@Cash.Proof.normAtom ℝ qq3 (d⁻¹)) qq13
   have qq15 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre d 1 (Cash.Proof.pre d⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq3) (Cash.Proof.normNeg _ _ _ qq14 qq15) (@Cash.Proof.aj ℝ _ _ _)
   have qq18 := fun (qq11 : d * d⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq16 qq11
   have qq19 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq3 d))
   have qq21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq3) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
   have qq22 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq4)
   have qq23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 d) qq21 qq22
   have qq24 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq23 hd
   have qq25 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq27 := fun (qq20 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ qq4)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq20 qq24 qq25)
   have qq28 := Or.resolve_left (Or.imp qq10 qq18 (And.right (And.right qq19))) qq27
   have qq29 := @Cash.Proof.epsL ℝ qq3 (Cash.Proof.pre ε 1 Cash.Proof.eps)
   have qq30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq29 rfl
   have qq31 := @Cash.Proof.epsR ℝ qq3 (Cash.Proof.pre d⁻¹ 1 Cash.Proof.eps)
   have qq32 := Cash.Proof.preL d _ _ _ 1 (Cash.Proof.preR ε _ _ _ 1 qq31)
   have qq33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq32 rfl
   have qq34 := Cash.Proof.mulL _ _ _ _ _ _ qq30 qq33 (@Cash.Proof.ajs ℝ _ _ _)
   have qq35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL ε _ _ _ 1 qq12) rfl
   have qq36 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 ε) (@Cash.Proof.normAtom ℝ qq3 (d⁻¹)) qq35
   have qq37 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre j.a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq38 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre j.b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq39 := Cash.Proof.both _ _ _ _ _ _ _ qq37 qq38 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
   have qq40 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) qq39
   have qq41 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq3 ε d) qq36) qq40 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have qq42 := And.right (@And.right _ _ (@Mesh.tiny S F i T _ m j hj))
   have qq43 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq41 qq42
   have qq44 := @Cash.Proof.epsL ℝ qq3 (Cash.Proof.pre j.a 1 Cash.Proof.eps)
   have qq45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d _ _ _ 1 qq44) rfl
   have qq46 := @Cash.Proof.epsL ℝ qq3 (Cash.Proof.pre j.b 1 Cash.Proof.eps)
   have qq47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL d _ _ _ 1 qq46) rfl
   have qq48 := @Cash.Proof.epsL ℝ qq3 (Cash.Proof.pre ε 1 (Cash.Proof.pre d⁻¹ 1 Cash.Proof.eps))
   have qq49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d _ _ _ 1 qq48) rfl
   have qq50 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 (Cash.Proof.pre ε 1 (Cash.Proof.pre d⁻¹ 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d 1 (Cash.Proof.pre j.b 1 Cash.Proof.eps)))
   have qq51 := Cash.Proof.mulR _ _ _ _ _ _ qq45 (Cash.Proof.mulR _ _ _ _ _ _ qq49 qq47 qq50) (@Cash.Proof.ajs ℝ _ _ _)
   have qq52 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq53 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 r) qq52
   have qq54 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre j.b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))
   have qq55 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 j.b) qq53 qq54
   have qq56 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq55 (And.right hr)
   have qq57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d _ _ _ 1 qq46) rfl
   have qq58 := @Cash.Proof.epsL ℝ qq3 (Cash.Proof.pre r 1 Cash.Proof.eps)
   have qq59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL d _ _ _ 1 qq58) rfl
   have qq60 := Cash.Proof.mulR _ _ _ _ _ _ qq57 qq59 (@Cash.Proof.aj ℝ _ _ _)
   have qq61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d _ _ _ 1 qq58) rfl
   have qq62 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq63 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 x) qq62
   have qq64 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ x d _ _ _ (@Cash.Proof.normAtom ℝ _ x) (@Cash.Proof.normAtom ℝ qq3 d) (@Cash.Proof.ajs ℝ _ _ _)) qq63 (Cash.Proof.left1 _ _ _ _ _ qq62 qq22)
   have qq65 := Cash.Proof.normMul _ _ _ _ _ qq64 (@Cash.Proof.normAtom ℝ qq3 r) qq61
   have qq66 := @Cash.Proof.epsR ℝ qq3 (Cash.Proof.pre i.a 1 Cash.Proof.eps)
   have qq67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR d _ _ _ 1 qq66) rfl
   have qq68 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 i.a) (@Cash.Proof.normAtom ℝ qq3 d) qq67
   have qq69 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre d 1 (Cash.Proof.pre i.a 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq70 := Cash.Proof.normSub _ _ _ _ _ qq65 (Cash.Proof.normNeg _ _ _ qq68 qq69) (@Cash.Proof.aj ℝ _ _ _)
   have qq71 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq72 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 ε) qq71
   have qq73 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normMul ℝ _ d _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 d) (@Cash.Proof.normAtom ℝ _ _) qq45) qq72 (@Cash.Proof.ajs ℝ _ _ _)
   have qq74 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq75 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre d 1 (Cash.Proof.pre j.a 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq76 := Cash.Proof.both _ _ _ _ _ _ _ qq74 qq75 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
   have qq77 := Cash.Proof.normSub _ _ _ _ _ qq70 (Cash.Proof.normNeg _ _ _ qq73 qq76) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have qq79 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre d 1 (Cash.Proof.pre r 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq80 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 (Cash.Proof.pre j.b 1 Cash.Proof.eps)))
   have qq81 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 (Cash.Proof.pre j.b 1 Cash.Proof.eps)))
   have qq82 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq79 qq80) qq81
   have qq83 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 (Cash.Proof.pre j.b 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 0⟩ (Cash.Proof.pre d 1 (Cash.Proof.pre i.a 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d 1 (Cash.Proof.pre j.a 1 Cash.Proof.eps))))
   have qq86 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq29 rfl
   have qq87 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 2) (@Cash.Proof.normAtom ℝ qq3 ε) qq86
   have qq88 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq89 := Cash.Proof.normSub _ _ _ _ _ qq68 (Cash.Proof.normNeg _ _ _ qq87 qq88) (@Cash.Proof.ajs ℝ _ _ _)
   have qq90 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq89 ia
   have qq91 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre d 1 (Cash.Proof.pre i.a 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq92 := @Cash.Proof.aLeaf ℝ qq3 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq93 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 (Cash.Proof.pre ε 1 (Cash.Proof.pre d⁻¹ 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
   have qq94 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 (Cash.Proof.pre ε 1 (Cash.Proof.pre d⁻¹ 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps)))
   have qq95 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq92 qq93) qq91 qq94
   have qq98 := fun (qq1 : ¬(x + d - x) * r - i.a * d ≤ d * j.a - ε) => have qq78 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq77 (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq84 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _
     (Cash.Proof.hmul _ _ _ _ _ qq24 qq56 qq60) qq78 (Cash.Proof.right0 _ _ _ _ _ qq82 qq83) :); have qq85 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq24 qq43 qq51) qq84
     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ qq75 (@Cash.Proof.azr ℝ _ _))
     (@Cash.Proof.aj ℝ _ _ _)) :); have qq96 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq85 qq90 qq95 :); have qq97 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ qq28 qq34) qq96
     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) qq71 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) :); (Cash.Proof.hfalse qq97 :)
   exact Classical.byContradiction qq98)

end OAI.NumberTheory.RankCircuits.Virtual
