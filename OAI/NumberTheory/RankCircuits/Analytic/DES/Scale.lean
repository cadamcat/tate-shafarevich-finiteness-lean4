-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Hue

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Zeta Tally

/-- Compact normalized shape shelf. -/
structure Shelf (D : ℝ) (A : Band) : Prop where
  large : 10 ≤ D
  lo : D⁻¹ ≤ A.a
  hi : A.b ≤ D
  gap : D⁻¹ ≤ A.b - A.a
  ratio : A.b ≤ 2*A.a

def refBand : Band := ⟨1,1.5,by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                 have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q3
                                 have q5 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                 have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q4 q5
                                 have q8 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q10 := fun (q1 : @Not (@LT.lt ℝ _ 0 1)) => have q7 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (Cash.Proof.negLT _ _ _ q1) :); have q9 := (Cash.Proof.hadd _ _ _ _ _ q7 (@Cash.Proof.hpos ℝ q2
                                   (⟨1, 0, 0⟩) rfl) q8 :); (Cash.Proof.hfalse q9 :)
                                 exact Classical.byContradiction q10),by (set_option backward.isDefEq.respectTransparency false in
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
                                                                          have q18 := fun (q1 : @Not (@LT.lt ℝ _ 1 (OfScientific.ofScientific 15 true 1))) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12
                                                                            (Cash.Proof.negLT _ _ _ q1) :); have q17 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q15 q16 :); (Cash.Proof.hfalse q17 :)
                                                                          exact Classical.byContradiction q18)⟩

def shift (A : Band) (i : ℝ) := A.scale (exp i)

lemma shift_a (A : Band) (i : ℝ) : (shift A i).a = exp i * A.a := A.a_scale (exp_pos i)

lemma shift_b (A : Band) (i : ℝ) : (shift A i).b = exp i * A.b := A.b_scale (exp_pos i)

lemma shift_comp (A : Band) (i j : ℝ) :
    shift (shift A i) j = shift A (j+i) := by
  unfold shift
  rw [exp_add, A.scale_mul (exp_pos _) (exp_pos _)]

lemma shift_zero (A : Band) : shift A 0 = A := by simp [shift]

lemma shift_ell (A : Band) (i : ℝ) : (shift A i).ell = A.ell := A.ell_scale (exp_pos i)

lemma shift_mu (A : Band) (i : ℝ) : (shift A i).mu = A.mu / exp i := A.mu_scale (exp_pos i)

variable {A B : Band} {D M : ℝ}

lemma shelf_ref (h : 10 ≤ D) : Shelf D refBand := by
  refine ⟨h,?_,?_,?_,?_⟩ <;> simp only [refBand] <;> (first
                                                      | (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                         have q3 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                         have q4 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨10, 0, 0⟩) rfl) q3
                                                         have q5 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                                         have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 10) q5
                                                         let q7 := Cash.Proof.pre D 1 Cash.Proof.eps
                                                         let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                         have q9 := @Cash.Proof.ajs ℝ q2 q8 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                                                         have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q6 q9
                                                         have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 h
                                                         have q12 := Cash.Proof.right0 _ _ _ _ _ q5 (@Cash.Proof.azl ℝ q2 q8)
                                                         have q13 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q4 q11 q12
                                                         have q14 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q14
                                                         let q16 := Cash.Proof.pre D⁻¹ 1 Cash.Proof.eps
                                                         have q17 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                         have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (D⁻¹)) q15 q17
                                                         have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q7) rfl
                                                         have q21 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q16)
                                                         have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
                                                         have q23 := Cash.Proof.mulR _ _ _ _ _ _ q20 q22 (@Cash.Proof.ajs ℝ _ _ _)
                                                         have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9, 0, 0⟩) (⟨9, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                         have q26 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨9, 0, 0⟩) rfl) q25
                                                         have q28 := @Cash.Proof.cLeaf ℝ q2 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q28
                                                         have q30 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                                                         have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q29 q30
                                                         have q33 := fun (q27 : D = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q31 q27
                                                         have q35 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre D 1 q16) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ D _ q8 _ _ (@Cash.Proof.normAtom ℝ q2 D) (@Cash.Proof.invOther ℝ _ D D q8 _ (@Cash.Proof.normAtom ℝ q2 D)
                                                           (@Cash.Proof.normAtom ℝ q2 D) (@Cash.Proof.normAtom ℝ q2 (D⁻¹))) q22) q35
                                                         let q37 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre D 1 q16)
                                                         have q38 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q37
                                                         have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q36 q38
                                                         have q41 := fun (q34 : D * D⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q39 q34
                                                         have q42 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 D))
                                                         have q44 := @Cash.Proof.cLeaf ℝ q2 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q46 := fun (q43 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)) => have q45 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q43 q13 q44 :);
                                                           (Cash.Proof.hfalse q45 :)
                                                         have q47 := Or.resolve_left (Or.imp q33 q41 (And.right (And.right q42))) q46
                                                         have q48 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 9, 0⟩) rfl
                                                         have q49 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 9, 0⟩ Cash.Proof.eps) (Cash.Proof.node q37 q8)
                                                         have q50 := Cash.Proof.both _ _ _ _ _ _ _ q48 (@Cash.Proof.aj ℝ q2 q37 q8) q49
                                                         have q51 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q26 (Cash.Proof.hadd _ _ _ _ _ q47 q11 q50) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                           (@Cash.Proof.azl ℝ _ _))
                                                         have q53 := fun (q1 : ¬D⁻¹ ≤ 1) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 (Cash.Proof.negLE _ _ _ q1) :);
                                                           have q24 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q13 q19 q23 :); have q52 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q24 q51
                                                           (@Cash.Proof.both ℝ _ _ _ q37 q8 _ _ _ q35 q44 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q52 :)
                                                         exact Classical.byContradiction q53)
                                                      | (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                         have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                         have q4 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q2 10)
                                                         have q5 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                         have q6 := Cash.Proof.mLeaf _ _ _ (⟨15, 0, 0⟩) (⟨1, 0, 9⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                         have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 15) (Cash.Proof.invConst _ _ _ q4 q5) q6
                                                         have q8 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (Nat.cast 15) (10 ^ 1)) q7
                                                         have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre D 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q9
                                                         have q11 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨3, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps))
                                                         have q12 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q2 15 1) q8) q10 q11
                                                         have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17, 0, 1⟩) (⟨17, 0, 1⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                         have q15 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨17, 0, 1⟩) rfl) q14
                                                         have q16 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                                         have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 10) q16
                                                         have q18 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                                                         have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q17 q18
                                                         have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 h
                                                         have q21 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨17, 0, 1⟩) (⟨0, 10, 0⟩) (⟨0, 3, 1⟩) rfl
                                                         have q22 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 3, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps))
                                                         have q23 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q15 q20 (Cash.Proof.right0 _ _ _ _ _ q21 q22)
                                                         have q24 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
                                                         have q25 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre D 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q26 := Cash.Proof.both _ _ _ _ _ _ _ q24 q25 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                         have q28 := fun (q1 : ¬OfScientific.ofScientific 15 true 1 ≤ D) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :);
                                                           have q27 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q23 q26 :); (Cash.Proof.hfalse q27 :)
                                                         exact Classical.byContradiction q28)
                                                      | (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                         have q3 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                         have q4 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨10, 0, 0⟩) rfl) q3
                                                         have q5 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                                         have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 10) q5
                                                         let q7 := Cash.Proof.pre D 1 Cash.Proof.eps
                                                         let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                         have q9 := @Cash.Proof.ajs ℝ q2 q8 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                                                         have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q6 q9
                                                         have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 h
                                                         have q12 := Cash.Proof.right0 _ _ _ _ _ q5 (@Cash.Proof.azl ℝ q2 q8)
                                                         have q13 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q4 q11 q12
                                                         have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                         have q15 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q2 10)
                                                         have q16 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                         have q17 := Cash.Proof.mLeaf _ _ _ (⟨15, 0, 0⟩) (⟨1, 0, 9⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                         have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 15) (Cash.Proof.invConst _ _ _ q15 q16) q17
                                                         have q19 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (Nat.cast 15) (10 ^ 1)) q18
                                                         have q20 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q20
                                                         have q22 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨3, 0, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) rfl
                                                         have q23 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q2 15 1) q19) q21 q22
                                                         have q24 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                         let q25 := Cash.Proof.pre D⁻¹ 1 Cash.Proof.eps
                                                         have q26 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q25) (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps)
                                                         have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (D⁻¹)) (Cash.Proof.normNeg _ _ _ q23 q24) q26
                                                         have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                         have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q25) rfl
                                                         have q31 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q25)
                                                         have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q7) rfl
                                                         have q34 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q25)
                                                         have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q34 rfl
                                                         have q36 := Cash.Proof.mulR _ _ _ _ _ _ q33 q35 (@Cash.Proof.ajs ℝ _ _ _)
                                                         have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                         have q39 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨8, 0, 0⟩) rfl) q38
                                                         have q41 := @Cash.Proof.cLeaf ℝ q2 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q41
                                                         have q43 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                                                         have q44 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q42 q43
                                                         have q46 := fun (q40 : D = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q44 q40
                                                         let q48 := Cash.Proof.pre D 1 q25
                                                         have q49 := @Cash.Proof.cLeaf ℝ q2 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ D _ q8 _ _ (@Cash.Proof.normAtom ℝ q2 D) (@Cash.Proof.invOther ℝ _ D D q8 _ (@Cash.Proof.normAtom ℝ q2 D)
                                                           (@Cash.Proof.normAtom ℝ q2 D) (@Cash.Proof.normAtom ℝ q2 (D⁻¹))) (@Cash.Proof.mLeaf ℝ _ q7 q25 _ _ _ _ q34 rfl)) q49
                                                         have q51 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q48)
                                                         have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q50 q51
                                                         have q54 := fun (q47 : D * D⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q52 q47
                                                         have q55 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 D))
                                                         have q57 := @Cash.Proof.cLeaf ℝ q2 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q59 := fun (q56 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)) => have q58 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q56 q13 q57 :);
                                                           (Cash.Proof.hfalse q58 :)
                                                         have q60 := Or.resolve_left (Or.imp q46 q54 (And.right (And.right q55))) q59
                                                         have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                         have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q48) rfl
                                                         have q63 := Cash.Proof.mulL _ _ _ _ _ _ q61 q62 (@Cash.Proof.aj ℝ _ _ _)
                                                         have q64 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 8, 0⟩) rfl
                                                         let q65 := Cash.Proof.leaf ⟨0, 2, 0⟩ q48
                                                         have q66 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 8, 0⟩ Cash.Proof.eps) (Cash.Proof.node q65 q8)
                                                         have q67 := Cash.Proof.both _ _ _ _ _ _ _ q64 (@Cash.Proof.aj ℝ q2 q65 q8) q66
                                                         have q68 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q60 q63) q11 q67
                                                         have q69 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q39 q68 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                                                         have q71 := fun (q1 : ¬D⁻¹ ≤ OfScientific.ofScientific 15 true 1 - 1) => have q28 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                           have q32 := (Cash.Proof.hmul _ _ _ _ _ q28 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q29 q30 q31) :);
                                                           have q37 := (Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q13 q32 q36 :); have q70 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q37 q69
                                                           (@Cash.Proof.both ℝ _ _ _ q65 q8 _ _ _ (@Cash.Proof.cLeaf ℝ _ q48 _ _ rfl) q57 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q70 :)
                                                         exact Classical.byContradiction q71)
                                                      | (set_option backward.isDefEq.respectTransparency false in
                                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                         let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                         have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                         have q5 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q3 10)
                                                         have q6 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                         have q7 := Cash.Proof.mLeaf _ _ _ (⟨15, 0, 0⟩) (⟨1, 0, 9⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                         have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 15) (Cash.Proof.invConst _ _ _ q5 q6) q7
                                                         have q9 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (Nat.cast 15) (10 ^ 1)) q8
                                                         have q10 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                         have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normOne ℝ q3) q10
                                                         have q12 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                         have q13 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨3, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) rfl
                                                         have q14 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q3 15 1) q9) (Cash.Proof.normNeg _ _ _ q11 q12) q13
                                                         have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                         have q17 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q16
                                                         have q18 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                         have q20 := fun (q1 : @Not (@LE.le ℝ _ (OfScientific.ofScientific 15 true 1) (2 * 1))) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 (Cash.Proof.negLE _ _ _ q1) :);
                                                           have q19 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15 q17 q18 :); (Cash.Proof.hfalse q19 :)
                                                         exact Classical.byContradiction q20))

set_option maxHeartbeats 4000000 in
lemma Shelf.mu_lo (h : Shelf D A) : D⁻¹^3 ≤ A.mu := by
  obtain ⟨_,_,_,_,_⟩ := h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 qi5
   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q4 := Cash.Proof.pre D⁻¹ 1 Cash.Proof.eps
   let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
   let q6 := A.a⁻¹
   let q7 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q8 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (D⁻¹)) q8
   let q10 := Cash.Proof.pre A.a 1 Cash.Proof.eps
   have q11 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 A.a) q11
   let q13 := Cash.Proof.pre A.b 1 Cash.Proof.eps
   let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 A.b) q12 (@Cash.Proof.aj ℝ q3 q14 q15)
   let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q4
   have q18 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q14 q17) (@Cash.Proof.aj ℝ _ _ q15)
   have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q16 q9 q18) qi4
   have q22 := fun (q20 : 0 < A.a⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 A.a) (@Cash.Proof.normAtom ℝ q3 A.a)
     (@Cash.Proof.normAtom ℝ _ q6)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q20
   have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q12 (@Cash.Proof.azl ℝ q3 q15)
   have q26 := fun (q23 : A.a ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 q23
   have q27 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 A.a))
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q10) rfl
   have q30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 A.a) q29
   have q31 := @Cash.Proof.cLeaf ℝ q3 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 A.b) q31
   let q33 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
   have q34 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ q10) q33
   have q35 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q30 q32 q34) qi5
   have q36 := @Cash.Proof.cLeaf ℝ q3 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q37 := @Cash.Proof.aLeaf ℝ q3 q10 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q38 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
   have q39 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (Band.lt A)
   have q40 := Cash.Proof.hadd _ _ _ _ _ q35 q39 (Cash.Proof.both _ _ _ _ _ _ _ q36 q37 q38)
   have q41 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q43 := fun (q28 : Cash.Proof.Holds Cash.Proof.Kind.ge q15) => have q42 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q28 q40 q41 :); (Cash.Proof.hfalse q42 :)
   have q44 := Or.resolve_right (Or.imp q22 q26 (And.left q27)) q43
   have q45 := Cash.Proof.preR q6 _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q13)
   have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
   have q47 := Cash.Proof.preR q6 _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q4)
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q47 rfl
   let q49 := Cash.Proof.pre q6 1 q13
   let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
   let q51 := Cash.Proof.pre q6 1 q4
   let q52 := Cash.Proof.leaf ⟨0, 1, 0⟩ q51
   have q53 := Cash.Proof.mulL _ _ _ _ _ _ q46 q48 (@Cash.Proof.ajs ℝ q3 q50 q52)
   have q54 := Cash.Proof.preL A.a _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q7)
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q54 rfl
   let q56 := Cash.Proof.pre A.a 1 q7
   let q57 := Cash.Proof.leaf ⟨0, 1, 0⟩ q56
   have q58 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q52 q50) q57
   have q59 := Cash.Proof.hmul _ _ _ _ _ q19 q44 (Cash.Proof.mulL _ _ _ _ _ _ q53 q55 q58)
   let q61 := Cash.Proof.pre D 1 Cash.Proof.eps
   have q62 := @Cash.Proof.cLeaf ℝ q3 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q63 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 D) q62
   let q64 := Cash.Proof.leaf ⟨0, 1, 0⟩ q61
   have q65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q63 (@Cash.Proof.azl ℝ q3 q64)
   have q67 := fun (q60 : D = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q65 q60
   have q69 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q3 D) (@Cash.Proof.normAtom ℝ q3 D) (@Cash.Proof.normAtom ℝ q3 (D⁻¹))
   have q70 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q4)
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
   have q72 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 D) q69 q71
   let q73 := Cash.Proof.pre D 1 q4
   have q74 := @Cash.Proof.cLeaf ℝ q3 q73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q75 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q72 q74) (@Cash.Proof.aj ℝ _ _ _)
   have q77 := fun (q68 : D * D⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q75 q68
   have q78 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 D))
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q81 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨10, 0, 0⟩) rfl) q80
   have q82 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q83 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 10) q82
   have q84 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q61) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
   have q85 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 D) q83 q84
   have q86 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q85 qi1
   have q87 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q61)
   have q88 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q81 q86 (Cash.Proof.right0 _ _ _ _ _ q82 q87)
   have q89 := @Cash.Proof.cLeaf ℝ q3 q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q91 := fun (q79 : Cash.Proof.Holds Cash.Proof.Kind.eq q64) => have q90 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q79 q88 q89 :); (Cash.Proof.hfalse q90 :)
   have q92 := Or.resolve_left (Or.imp q67 q77 (And.right (And.right q78))) q91
   let q93 := Cash.Proof.pre D⁻¹ 2 Cash.Proof.eps
   have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q93) rfl
   have q95 := Cash.Proof.preB (D⁻¹) _ _ _ 1 2 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL D _ _ _ 1 q95) rfl
   have q97 := Cash.Proof.mulL _ _ _ _ _ _ q94 q96 (@Cash.Proof.aj ℝ _ _ _)
   have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q93) rfl
   let q99 := Cash.Proof.pre D⁻¹ 3 Cash.Proof.eps
   let q100 := Cash.Proof.pre D 1 q99
   have q101 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q3 q100) rfl
   have q102 := Cash.Proof.mulL _ _ _ _ _ _ q98 q101 (@Cash.Proof.aj ℝ _ _ _)
   have q103 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q92 q97) q102
   have q105 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q32 (@Cash.Proof.azl ℝ q3 q33)
   have q107 := fun (q104 : A.b = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q105 q104
   have q109 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q3 A.b) (@Cash.Proof.normAtom ℝ q3 A.b) (@Cash.Proof.normAtom ℝ q3 (A.b⁻¹))
   let q110 := Cash.Proof.pre A.b⁻¹ 1 Cash.Proof.eps
   have q111 := Cash.Proof.preL A.b _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q110)
   have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q111 rfl
   have q113 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 A.b) q109 q112
   let q114 := Cash.Proof.pre A.b 1 q110
   have q115 := @Cash.Proof.cLeaf ℝ q3 q114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q116 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q113 q115) (@Cash.Proof.aj ℝ _ _ _)
   have q118 := fun (q108 : A.b * A.b⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q116 q108
   have q119 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 A.b))
   have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q13) rfl
   have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q3 q10) rfl
   have q123 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ q13) (Cash.Proof.leaf ⟨0, 2, 0⟩ q10)
   have q124 := Cash.Proof.hmul _ _ _ _ _ q39 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q121 q122 q123)
   have q125 := @Cash.Proof.aLeaf ℝ q3 q13 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   have q126 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q127 := Cash.Proof.both _ _ _ _ _ _ _ q125 q126 (@Cash.Proof.azr ℝ q3 q14)
   have q128 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q35 q124 q127
   have q130 := fun (q120 : Cash.Proof.Holds Cash.Proof.Kind.eq q33) => have q129 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q120 q128 q36 :); (Cash.Proof.hfalse q129 :)
   have q131 := Or.resolve_left (Or.imp q107 q118 (And.right (And.right q119))) q130
   have q132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q7) rfl
   have q133 := @Cash.Proof.preR ℝ _ q6 q114 Cash.Proof.eps q114 1 (@Cash.Proof.epsR ℝ q3 q114)
   have q134 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q133 (@Eq.refl Bool true)
   let q135 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
   let q136 := Cash.Proof.pre q6 1 q114
   have q137 := @Cash.Proof.aj ℝ q3 q135 (Cash.Proof.leaf ⟨0, 1, 0⟩ q136)
   have q138 := Cash.Proof.heqMul _ _ _ q131 (Cash.Proof.mulL _ _ _ _ _ _ q132 q134 q137)
   have q141 := fun (q139 : 0 < A.b⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ q109 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q139
   have q144 := fun (q142 : A.b ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q105 q142
   have q147 := fun (q145 : Cash.Proof.Holds Cash.Proof.Kind.ge q33) => have q146 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q145 q128 q36 :); (Cash.Proof.hfalse q146 :)
   have q148 := Or.resolve_right (Or.imp q141 q144 (And.left q119)) q147
   have q149 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q110)
   have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q149 rfl
   have q151 := Cash.Proof.preR A.b _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q110)
   have q152 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q6 _ _ _ 1 q151) (@Eq.refl Bool true)
   let q153 := Cash.Proof.pre q6 1 q110
   have q154 := Cash.Proof.preR A.a _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q153)
   have q155 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q154 (@Eq.refl Bool true)
   let q156 := Cash.Proof.leaf ⟨1, 0, 0⟩ q136
   let q157 := Cash.Proof.pre A.a 1 q153
   let q158 := Cash.Proof.leaf ⟨0, 1, 0⟩ q157
   have q159 := Cash.Proof.mulR _ _ _ _ _ _ q152 q155 (@Cash.Proof.ajs ℝ q3 q156 q158)
   have q160 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q44 q148 q150) q39 q159
   have q163 := fun (q161 : A.a = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q24 q161
   have q165 := @Cash.Proof.cLeaf ℝ q3 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q166 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q3 A.a) (@Cash.Proof.normAtom ℝ q3 A.a) (@Cash.Proof.normAtom ℝ q3 q6)
   have q167 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
   let q168 := Cash.Proof.leaf ⟨1, 0, 0⟩ q56
   have q169 := @Cash.Proof.normMul ℝ _ A.a (A.a⁻¹) (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) q135 q168 (@Cash.Proof.normAtom ℝ q3 A.a) q166 q167
   have q170 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q57
   have q171 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q169 q165) q170
   have q173 := fun (q164 : A.a * A.a⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q171 q164
   have q176 := fun (q174 : Cash.Proof.Holds Cash.Proof.Kind.eq q15) => have q175 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q174 q40 q41 :); (Cash.Proof.hfalse q175 :)
   have q177 := Or.resolve_left (Or.imp q163 q173 (And.right (And.right q27))) q176
   have q178 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q110) rfl
   have q179 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL A.a _ _ _ 1 q149) (@Eq.refl Bool true)
   have q180 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q110) q158
   have q181 := Cash.Proof.heqMul _ _ _ q177 (Cash.Proof.mulL _ _ _ _ _ _ q178 q179 q180)
   have q182 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q157) (@Eq.refl Bool true)
   have q183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q110) rfl
   have q184 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q157) (Cash.Proof.leaf ⟨0, 1, 0⟩ q110)
   have q185 := Cash.Proof.heqMul _ _ _ q181 (Cash.Proof.mulL _ _ _ _ _ _ q182 q183 q184)
   have q186 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q160 q185 (@Cash.Proof.both ℝ _ q158 q156 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q157 _ _ (@Eq.refl Bool true)) (@Cash.Proof.aj ℝ _ q156 _) (@Cash.Proof.azl ℝ _ _))
   have q187 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q138 q186 (@Cash.Proof.left1 ℝ _ q135 _ _ _ _ (@Cash.Proof.right0 ℝ _ q156 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q136 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _))
     (@Cash.Proof.aj ℝ _ q135 _))
   have q188 := Cash.Proof.preR q6 _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q61)
   have q189 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q188 rfl
   have q190 := Cash.Proof.preR (A.b⁻¹) _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q61)
   have q191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q190 rfl
   have q192 := Cash.Proof.mulR _ _ _ _ _ _ q189 q191 (@Cash.Proof.ajs ℝ _ _ _)
   have q193 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q45 rfl
   have q194 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q111 rfl
   let q195 := Cash.Proof.leaf ⟨0, 1, 0⟩ q49
   let q196 := Cash.Proof.leaf ⟨1, 0, 0⟩ q114
   have q197 := Cash.Proof.mulR _ _ _ _ _ _ q193 q194 (@Cash.Proof.aj ℝ q3 q195 q196)
   let q198 := Cash.Proof.pre A.b⁻¹ 1 q61
   let q199 := Cash.Proof.leaf ⟨0, 1, 0⟩ q198
   let q200 := Cash.Proof.pre q6 1 q61
   let q201 := Cash.Proof.leaf ⟨1, 0, 0⟩ q200
   let q202 := Cash.Proof.node q195 q199
   have q203 := @Cash.Proof.aj ℝ q3 q202 (Cash.Proof.node q201 q196)
   have q204 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q195 q199) (@Cash.Proof.ajs ℝ q3 q196 q201) q203
   have q205 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ D _ _ q33 _ (@Cash.Proof.normAtom ℝ q3 D) q32 (@Cash.Proof.ajs ℝ _ _ q33)) qi3
   have q206 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q205 q187 (Cash.Proof.mulL _ _ _ _ _ _ q197 q192 q204)
   have q207 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q7) rfl
   have q208 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q3 q136) (@Eq.refl Bool true)
   let q209 := Cash.Proof.leaf ⟨0, 10, 0⟩ q136
   have q210 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨10, 0, 0⟩ q7) q209
   have q211 := Cash.Proof.heqMul _ _ _ q138 (Cash.Proof.mulL _ _ _ _ _ _ q207 q208 q210)
   have q212 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q3 (D⁻¹))
   have q213 := Cash.Proof.preB (D⁻¹) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q214 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q213 rfl
   have q215 := Cash.Proof.preB (D⁻¹) _ _ _ 2 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q216 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q215 rfl
   have q217 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q212 q214) (@Cash.Proof.normAtom ℝ q3 (D⁻¹)) q216
   have q218 := @Cash.Proof.cLeaf ℝ q3 q110 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q219 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (A.b⁻¹)) q218
   have q220 := @Cash.Proof.aj ℝ q3 q135 (Cash.Proof.leaf ⟨0, 1, 0⟩ q110)
   have q221 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q6) q219 q220
   have q222 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q223 := @Cash.Proof.cLeaf ℝ q3 q110 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q224 := Cash.Proof.both _ _ _ _ _ _ _ q222 q223 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q225 := Cash.Proof.normSub _ _ _ _ _ q217 (Cash.Proof.normNeg _ _ _ q221 q224) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q227 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q110) rfl
   have q228 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q99) rfl
   have q229 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q3 q7) rfl
   have q230 := Cash.Proof.mulL _ _ _ _ _ _ q228 q229 (@Cash.Proof.aj ℝ _ _ _)
   let q231 := Cash.Proof.leaf ⟨10, 0, 0⟩ q99
   let q232 := Cash.Proof.leaf ⟨10, 0, 0⟩ q110
   have q233 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q231 (Cash.Proof.leaf ⟨0, 10, 0⟩ q7)) q232
   have q236 := Cash.Proof.preL A.b _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q99)
   have q237 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q236 rfl
   have q238 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q45 rfl
   let q239 := Cash.Proof.pre A.b 1 q99
   let q240 := Cash.Proof.leaf ⟨1, 0, 0⟩ q239
   have q241 := Cash.Proof.mulR _ _ _ _ _ _ q237 q238 (@Cash.Proof.ajs ℝ q3 q240 q195)
   have q242 := Cash.Proof.mulR _ _ _ _ _ _ q241 q112 (@Cash.Proof.aj ℝ _ _ q196)
   have q243 := Cash.Proof.preL A.a _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q99)
   have q244 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q243 rfl
   have q245 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q54 rfl
   let q246 := Cash.Proof.pre A.a 1 q99
   let q247 := Cash.Proof.leaf ⟨0, 1, 0⟩ q246
   have q248 := Cash.Proof.mulR _ _ _ _ _ _ q244 q245 (@Cash.Proof.aj ℝ q3 q247 q168)
   have q249 := Cash.Proof.preL A.a _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q110)
   have q250 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q249 rfl
   let q251 := Cash.Proof.node q247 q168
   let q252 := Cash.Proof.pre A.a 1 q110
   let q253 := Cash.Proof.leaf ⟨0, 1, 0⟩ q252
   have q254 := Cash.Proof.mulR _ _ _ _ _ _ q248 q250 (@Cash.Proof.ajs ℝ q3 q251 q253)
   have q255 := Cash.Proof.mulL _ _ _ _ _ _ q242 q254 (@Cash.Proof.both ℝ _ _ q196 q253 q251 _ _ _ (@Cash.Proof.aj ℝ _ _ q253) (@Cash.Proof.ajs ℝ _ q196 q251) (@Cash.Proof.aj ℝ _ _ _))
   have q257 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q258 := Cash.Proof.normSub _ _ _ _ _ q69 q257 (@Cash.Proof.azr ℝ q3 q5)
   have q260 := fun (q256 : 0 < D⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q258 q256
   have q263 := fun (q261 : D ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q65 q261
   have q266 := fun (q264 : Cash.Proof.Holds Cash.Proof.Kind.ge q64) => have q265 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q264 q88 q89 :); (Cash.Proof.hfalse q265 :)
   have q267 := Or.resolve_right (Or.imp q260 q263 (And.left q78)) q266
   have q268 := Cash.Proof.preR A.a _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q4)
   have q269 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q268 rfl
   have q270 := Cash.Proof.preR A.b _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q4)
   have q271 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q270 rfl
   have q272 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q213 rfl
   have q273 := Cash.Proof.mulR _ _ _ _ _ _ q271 q272 (@Cash.Proof.ajs ℝ _ _ _)
   let q274 := Cash.Proof.leaf ⟨0, 1, 0⟩ q93
   let q275 := Cash.Proof.pre A.b 1 q4
   let q276 := Cash.Proof.leaf ⟨1, 0, 0⟩ q275
   let q277 := Cash.Proof.pre A.a 1 q4
   let q278 := Cash.Proof.leaf ⟨0, 1, 0⟩ q277
   have q279 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q274 q276) q278
   have q280 := Cash.Proof.hmul _ _ _ _ _ q267 q19 (Cash.Proof.mulR _ _ _ _ _ _ q273 q269 q279)
   let q281 := Cash.Proof.node q195 q240
   let q282 := Cash.Proof.node q276 q253
   have q283 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q253 q276) (@Cash.Proof.aj ℝ q3 q281 q282)
   let q284 := Cash.Proof.node q281 q282
   have q285 := Cash.Proof.right1 _ _ _ _ _ q283 (@Cash.Proof.aj ℝ q3 q274 q284)
   let q286 := Cash.Proof.node q278 q251
   have q287 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q251 q278) (@Cash.Proof.aj ℝ q3 q286 q196)
   have q288 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q274 q284) (Cash.Proof.node q286 q196)
   let q290 := Cash.Proof.node q231 q282
   have q291 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q231 q282) (@Cash.Proof.aj ℝ q3 q281 q290)
   let q292 := Cash.Proof.node q281 q290
   have q293 := Cash.Proof.right1 _ _ _ _ _ q291 (@Cash.Proof.aj ℝ q3 q274 q292)
   let q294 := Cash.Proof.node q278 q209
   have q295 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q209 q278) (@Cash.Proof.aj ℝ q3 q294 q251)
   let q296 := Cash.Proof.node q294 q251
   let q297 := Cash.Proof.node q196 q232
   have q298 := Cash.Proof.both _ _ _ _ _ _ _ q295 (@Cash.Proof.ajs ℝ q3 q232 q196) (@Cash.Proof.aj ℝ q3 q296 q297)
   have q299 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q274 q292) (Cash.Proof.node q296 q297)
   have q301 := @Cash.Proof.aLeaf ℝ q3 q49 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q302 := Cash.Proof.leaf ⟨0, 2, 0⟩ q49
   have q303 := Cash.Proof.right0 _ _ _ _ _ q301 (@Cash.Proof.aj ℝ q3 q302 q240)
   let q304 := Cash.Proof.node q276 q199
   have q305 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q199 q276) (@Cash.Proof.aj ℝ q3 q304 q253)
   let q306 := Cash.Proof.node q304 q253
   have q307 := Cash.Proof.right1 _ _ _ _ _ q305 (@Cash.Proof.aj ℝ q3 q231 q306)
   let q308 := Cash.Proof.node q302 q240
   let q309 := Cash.Proof.node q231 q306
   have q310 := Cash.Proof.both _ _ _ _ _ _ _ q303 q307 (@Cash.Proof.aj ℝ q3 q308 q309)
   let q311 := Cash.Proof.node q308 q309
   have q312 := Cash.Proof.right1 _ _ _ _ _ q310 (@Cash.Proof.aj ℝ q3 q274 q311)
   let q313 := Cash.Proof.node q247 q201
   have q314 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q201 q247) (@Cash.Proof.aj ℝ q3 q313 q168)
   let q315 := Cash.Proof.node q313 q168
   have q316 := Cash.Proof.right1 _ _ _ _ _ q314 (@Cash.Proof.aj ℝ q3 q294 q315)
   have q317 := @Cash.Proof.aLeaf ℝ q3 q114 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q318 := Cash.Proof.leaf ⟨2, 0, 0⟩ q114
   have q319 := Cash.Proof.right0 _ _ _ _ _ q317 (@Cash.Proof.aj ℝ q3 q318 q232)
   let q320 := Cash.Proof.node q318 q232
   have q321 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q294 q315) q320
   have q322 := Cash.Proof.both _ _ _ _ _ _ _ q312 (Cash.Proof.both _ _ _ _ _ _ _ q316 q319 q321) (@Cash.Proof.aj ℝ _ _ _)
   let q324 := Cash.Proof.leaf ⟨0, 2, 0⟩ q100
   let q325 := Cash.Proof.node q168 q324
   have q326 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q324 q168) (@Cash.Proof.aj ℝ q3 q313 q325)
   let q327 := Cash.Proof.node q313 q325
   have q328 := Cash.Proof.right1 _ _ _ _ _ q326 (@Cash.Proof.aj ℝ q3 q294 q327)
   let q329 := Cash.Proof.node q294 q327
   have q330 := Cash.Proof.right0 _ _ _ _ _ q328 (@Cash.Proof.aj ℝ q3 q329 q320)
   have q331 := @Cash.Proof.aLeaf ℝ q3 q93 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q332 := Cash.Proof.leaf ⟨1, 0, 0⟩ q93
   let q333 := Cash.Proof.node q332 q311
   have q334 := @Cash.Proof.right0 ℝ _ q274 q311 (Cash.Proof.leaf ⟨2, 0, 0⟩ q93) q332 q333 q331 (@Cash.Proof.aj ℝ q3 q332 q311)
   have q335 := @Cash.Proof.aj ℝ q3 q333 (Cash.Proof.node q329 q320)
   have q337 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q4)
   have q338 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q337 rfl
   let q339 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
   have q340 := Cash.Proof.mulL _ _ _ _ _ _ q272 q338 (@Cash.Proof.ajs ℝ q3 q274 q339)
   have q341 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q268 rfl
   have q342 := Cash.Proof.preR A.a _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q7)
   have q343 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q342 rfl
   let q344 := Cash.Proof.leaf ⟨1, 0, 0⟩ q277
   have q345 := Cash.Proof.mulL _ _ _ _ _ _ q341 q343 (@Cash.Proof.aj ℝ q3 q344 q57)
   let q346 := Cash.Proof.node q339 q274
   have q347 := @Cash.Proof.aj ℝ q3 q346 (Cash.Proof.node q344 q57)
   have q348 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q17 _ (@Cash.Proof.normAtom ℝ q3 A.a) q9 (@Cash.Proof.ajs ℝ _ _ q17)) qi2
   let q351 := Cash.Proof.leaf ⟨0, 10, 0⟩ q157
   let q352 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q339
   let q353 := Cash.Proof.node q351 q274
   have q354 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q274 q351) (@Cash.Proof.aj ℝ q3 q352 q353)
   let q355 := Cash.Proof.leaf ⟨10, 0, 0⟩ q136
   let q356 := Cash.Proof.leaf ⟨0, 1, 0⟩ q73
   let q357 := Cash.Proof.node q344 q355
   have q358 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q344 q355) (@Cash.Proof.aj ℝ q3 q356 q357)
   let q359 := Cash.Proof.node q356 q357
   have q360 := Cash.Proof.left0 _ _ _ _ _ q358 (@Cash.Proof.aj ℝ q3 q359 q57)
   have q361 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q352 q353) (Cash.Proof.node q359 q57)
   have q362 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q3 q157) rfl
   have q363 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q136) rfl
   have q364 := @Cash.Proof.mulL ℝ _ q158 q156 (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) q351 q355 (Cash.Proof.node q351 q355) q362 q363 (@Cash.Proof.aj ℝ q3 q351 q355)
   have q365 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q160 (@Cash.Proof.hpos ℝ q3 (⟨10, 0, 0⟩) rfl) q364
   have q367 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q249 rfl
   have q368 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q243 rfl
   have q369 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q54 rfl
   let q370 := Cash.Proof.leaf ⟨1, 0, 0⟩ q246
   have q371 := Cash.Proof.mulR _ _ _ _ _ _ q368 q369 (@Cash.Proof.aj ℝ q3 q370 q57)
   let q372 := Cash.Proof.node q370 q57
   let q373 := Cash.Proof.leaf ⟨1, 0, 0⟩ q252
   have q374 := Cash.Proof.mulR _ _ _ _ _ _ q371 q367 (@Cash.Proof.ajs ℝ q3 q372 q373)
   have q376 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q267 q267 q214) q267 q216
   have q377 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q378 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (@Cash.Proof.epsR ℝ q3 q61) rfl
   have q379 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 9⟩ q61)
   have q380 := Cash.Proof.hmul _ _ _ _ _ q86 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 9⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q377 q378 q379)
   have q381 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q99) rfl
   have q382 := Cash.Proof.preR D _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q99)
   have q383 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) q382 rfl
   have q384 := Cash.Proof.mulR _ _ _ _ _ _ q381 q383 (@Cash.Proof.aj ℝ _ _ _)
   have q385 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q376 q380 q384
   have q386 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q3 q99) rfl
   have q387 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q100) rfl
   have q388 := Cash.Proof.mulL _ _ _ _ _ _ q386 q387 (@Cash.Proof.aj ℝ _ _ _)
   have q389 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q385 (@Cash.Proof.hpos ℝ q3 (⟨10, 0, 0⟩) rfl) q388
   have q391 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q392 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q56) (@Eq.refl Bool true)
   let q393 := Cash.Proof.leaf ⟨2, 0, 0⟩ q56
   have q394 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q393
   have q395 := Cash.Proof.heqMul _ _ _ q177 (Cash.Proof.mulL _ _ _ _ _ _ q391 q392 q394)
   have q396 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q190 rfl
   have q397 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q99)
   have q398 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q397 rfl
   have q399 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q188 rfl
   have q400 := Cash.Proof.mulR _ _ _ _ _ _ q398 q399 (@Cash.Proof.ajs ℝ _ _ _)
   let q401 := Cash.Proof.leaf ⟨0, 1, 0⟩ q200
   let q402 := Cash.Proof.leaf ⟨1, 0, 0⟩ q100
   let q403 := Cash.Proof.node q401 q402
   let q404 := Cash.Proof.leaf ⟨1, 0, 0⟩ q198
   have q405 := Cash.Proof.mulR _ _ _ _ _ _ q400 q396 (@Cash.Proof.ajs ℝ q3 q403 q404)
   have q406 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q111 rfl
   have q407 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q236 rfl
   have q408 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q45 rfl
   let q409 := Cash.Proof.leaf ⟨0, 1, 0⟩ q239
   have q410 := Cash.Proof.mulR _ _ _ _ _ _ q407 q408 (@Cash.Proof.ajs ℝ q3 q409 q50)
   let q411 := Cash.Proof.node q50 q409
   let q412 := Cash.Proof.leaf ⟨0, 1, 0⟩ q114
   have q413 := Cash.Proof.mulR _ _ _ _ _ _ q410 q406 (@Cash.Proof.aj ℝ q3 q411 q412)
   let q414 := Cash.Proof.node q411 q404
   have q415 := @Cash.Proof.aj ℝ q3 q414 (Cash.Proof.node q403 q412)
   have q416 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q411 q404) (@Cash.Proof.ajs ℝ q3 q412 q403) q415
   have q418 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q414
   let q419 := Cash.Proof.node q393 q402
   have q420 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q393 q402) (@Cash.Proof.aj ℝ q3 q401 q419)
   let q421 := Cash.Proof.node q401 q419
   have q422 := Cash.Proof.right0 _ _ _ _ _ q420 (@Cash.Proof.aj ℝ q3 q421 q412)
   have q423 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q414) (Cash.Proof.node q421 q412)
   let q425 := Cash.Proof.leaf ⟨0, 10, 0⟩ q99
   let q426 := Cash.Proof.node q404 q373
   have q427 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q373 q404) (@Cash.Proof.aj ℝ q3 q425 q426)
   let q428 := Cash.Proof.node q425 q426
   have q429 := Cash.Proof.right1 _ _ _ _ _ q427 (@Cash.Proof.aj ℝ q3 q411 q428)
   let q430 := Cash.Proof.node q411 q428
   have q431 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q430
   have q432 := @Cash.Proof.aLeaf ℝ q3 q56 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   have q433 := @Cash.Proof.aLeaf ℝ q3 q100 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q434 := Cash.Proof.leaf ⟨2, 0, 0⟩ q100
   have q435 := Cash.Proof.both _ _ _ _ _ _ _ q432 q433 (@Cash.Proof.aj ℝ q3 q168 q434)
   let q436 := Cash.Proof.node q370 q401
   let q437 := Cash.Proof.node q168 q434
   have q438 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q370 q401) q435 (@Cash.Proof.aj ℝ q3 q436 q437)
   have q439 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q436 q437) q412
   have q440 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q429 q431) (Cash.Proof.right0 _ _ _ _ _ q438 q439) (@Cash.Proof.aj ℝ _ _ _)
   have q442 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   have q443 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q339
   let q444 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q339
   have q445 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q339 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q444 q442 q443
   have q446 := Cash.Proof.left0 _ _ _ _ _ q445 (@Cash.Proof.aj ℝ q3 q444 q353)
   have q447 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q444 q353) q430
   have q448 := @Cash.Proof.cLeaf ℝ q3 q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q449 := @Cash.Proof.right0 ℝ _ q168 q434 q57 Cash.Proof.z q434 q448 (@Cash.Proof.azl ℝ q3 q434)
   let q450 := Cash.Proof.node q436 q434
   have q451 := @Cash.Proof.right1 ℝ _ q436 q437 q57 q434 q450 q449 (@Cash.Proof.aj ℝ q3 q436 q434)
   have q452 := Cash.Proof.left1 _ _ _ _ _ q451 (@Cash.Proof.aj ℝ q3 q359 q450)
   have q453 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q359 q450) q412
   have q454 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q446 q447) (Cash.Proof.right0 _ _ _ _ _ q452 q453) (@Cash.Proof.aj ℝ _ _ _)
   have q456 := Cash.Proof.preL A.b _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q4)
   have q457 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q456 rfl
   have q458 := Cash.Proof.mulL _ _ _ _ _ _ q457 q71 (@Cash.Proof.aj ℝ _ _ _)
   have q459 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q131 (Cash.Proof.hmul _ _ _ _ _ q205 q267 q458) (@Cash.Proof.both ℝ _ _ q412 _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ q412 _) (@Cash.Proof.aj ℝ _ _ _))
   have q460 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q157) rfl
   have q461 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q3 q110) rfl
   let q462 := Cash.Proof.leaf ⟨10, 0, 0⟩ q157
   let q463 := Cash.Proof.leaf ⟨0, 10, 0⟩ q110
   have q464 := Cash.Proof.mulL _ _ _ _ _ _ q460 q461 (@Cash.Proof.aj ℝ q3 q462 q463)
   have q465 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q462
   let q466 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q462
   let q467 := Cash.Proof.leaf ⟨0, 1, 0⟩ q275
   have q468 := Cash.Proof.left0 _ _ _ _ _ q465 (@Cash.Proof.aj ℝ q3 q466 q467)
   let q469 := Cash.Proof.leaf ⟨1, 0, 0⟩ q73
   let q470 := Cash.Proof.node q412 q463
   have q471 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q412 q463) (@Cash.Proof.aj ℝ q3 q469 q470)
   have q472 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q466 q467) (Cash.Proof.node q469 q470)
   have q473 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q459 (Cash.Proof.heqMul _ _ _ q181 q464) (Cash.Proof.both _ _ _ _ _ _ _ q468 q471 q472)
   have q474 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q475 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q339 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q339 q474 (@Cash.Proof.azl ℝ q3 q339)
   have q476 := @Cash.Proof.cLeaf ℝ q3 q157 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
   have q477 := @Cash.Proof.left0 ℝ _ q351 q274 q462 Cash.Proof.z q274 q476 (@Cash.Proof.azl ℝ q3 q274)
   have q478 := @Cash.Proof.both ℝ _ q444 q353 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q462 q339 q274 q346 q475 q477 (@Cash.Proof.aj ℝ q3 q339 q274)
   let q479 := Cash.Proof.node q467 q404
   have q480 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q404 q467) (@Cash.Proof.aj ℝ q3 q479 q373)
   let q481 := Cash.Proof.node q479 q373
   have q482 := Cash.Proof.left1 _ _ _ _ _ q480 (@Cash.Proof.aj ℝ q3 q425 q481)
   let q483 := Cash.Proof.node q425 q481
   have q484 := Cash.Proof.left1 _ _ _ _ _ q482 (@Cash.Proof.aj ℝ q3 q411 q483)
   let q485 := Cash.Proof.node q411 q483
   have q486 := Cash.Proof.both _ _ _ _ _ _ _ q478 q484 (@Cash.Proof.aj ℝ q3 q346 q485)
   have q487 := @Cash.Proof.cLeaf ℝ q3 q73 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q488 := @Cash.Proof.left0 ℝ _ q356 q357 q469 Cash.Proof.z q357 q487 (@Cash.Proof.azl ℝ q3 q357)
   let q489 := Cash.Proof.node q357 q450
   have q490 := @Cash.Proof.left0 ℝ _ q359 q450 q469 q357 q489 q488 (@Cash.Proof.aj ℝ q3 q357 q450)
   have q491 := @Cash.Proof.aLeaf ℝ q3 q114 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q492 := Cash.Proof.leaf ⟨0, 2, 0⟩ q114
   have q493 := Cash.Proof.right0 _ _ _ _ _ q491 (@Cash.Proof.aj ℝ q3 q492 q463)
   let q494 := Cash.Proof.node q492 q463
   have q495 := Cash.Proof.both _ _ _ _ _ _ _ q490 q493 (@Cash.Proof.aj ℝ q3 q489 q494)
   have q496 := Cash.Proof.both _ _ _ _ _ _ _ q486 q495 (@Cash.Proof.aj ℝ _ _ _)
   have q498 := @Cash.Proof.cLeaf ℝ q3 q93 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q499 := @Cash.Proof.right1 ℝ _ q339 q274 q332 Cash.Proof.z q339 q498 (@Cash.Proof.azr ℝ q3 q339)
   have q500 := @Cash.Proof.aLeaf ℝ q3 q49 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q501 := @Cash.Proof.cLeaf ℝ q3 q239 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q502 := @Cash.Proof.both ℝ _ q302 q240 q50 q409 q195 Cash.Proof.z q195 q500 q501 (@Cash.Proof.azr ℝ q3 q195)
   have q503 := @Cash.Proof.cLeaf ℝ q3 q99 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q504 := @Cash.Proof.cLeaf ℝ q3 q275 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q505 := @Cash.Proof.cLeaf ℝ q3 q198 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q506 := Cash.Proof.both _ _ _ _ _ _ _ q504 q505 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q507 := @Cash.Proof.cLeaf ℝ q3 q252 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q508 := @Cash.Proof.both ℝ _ q304 q253 q479 q373 Cash.Proof.z Cash.Proof.z Cash.Proof.z q506 q507 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q509 := @Cash.Proof.both ℝ _ q231 q306 q425 q481 Cash.Proof.z Cash.Proof.z Cash.Proof.z q503 q508 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q510 := @Cash.Proof.both ℝ _ q308 q309 q411 q483 q195 Cash.Proof.z q195 q502 q509 (@Cash.Proof.azr ℝ q3 q195)
   have q511 := @Cash.Proof.both ℝ _ q332 q311 q346 q485 q339 q195 (Cash.Proof.node q339 q195) q499 q510 (@Cash.Proof.aj ℝ q3 q339 q195)
   have q512 := @Cash.Proof.cLeaf ℝ q3 q277 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q513 := @Cash.Proof.cLeaf ℝ q3 q136 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
   have q514 := @Cash.Proof.both ℝ _ q278 q209 q344 q355 Cash.Proof.z Cash.Proof.z Cash.Proof.z q512 q513 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q515 := @Cash.Proof.cLeaf ℝ q3 q246 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q516 := @Cash.Proof.cLeaf ℝ q3 q200 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q517 := Cash.Proof.both _ _ _ _ _ _ _ q515 q516 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q518 := @Cash.Proof.cLeaf ℝ q3 q100 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q519 := @Cash.Proof.left1 ℝ _ q168 q324 q434 Cash.Proof.z q168 q518 (@Cash.Proof.azr ℝ q3 q168)
   have q520 := @Cash.Proof.both ℝ _ q313 q325 q436 q434 Cash.Proof.z q168 q168 q517 q519 (@Cash.Proof.azl ℝ q3 q168)
   have q521 := @Cash.Proof.both ℝ _ q294 q327 q357 q450 Cash.Proof.z q168 q168 q514 q520 (@Cash.Proof.azl ℝ q3 q168)
   have q522 := @Cash.Proof.cLeaf ℝ q3 q114 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q523 := @Cash.Proof.cLeaf ℝ q3 q110 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q524 := @Cash.Proof.both ℝ _ q318 q232 q492 q463 Cash.Proof.z Cash.Proof.z Cash.Proof.z q522 q523 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q525 := @Cash.Proof.both ℝ _ q329 q320 q489 q494 q168 Cash.Proof.z q168 q521 q524 (@Cash.Proof.azr ℝ q3 q168)
   have q526 := Cash.Proof.both _ _ _ _ _ _ _ q511 q525 (@Cash.Proof.aj ℝ _ _ q168)
   let q531 := Cash.Proof.node q17 q135
   have q532 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q213 rfl
   have q533 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q337 rfl
   have q534 := @Cash.Proof.mulL ℝ _ q17 q135 q5 q274 q339 q346 q532 q533 (@Cash.Proof.ajs ℝ q3 q274 q339)
   have q536 := @Cash.Proof.cLeaf ℝ q3 q93 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q537 := Cash.Proof.left1 _ _ _ _ _ q536 (@Cash.Proof.azr ℝ q3 q339)
   let q538 := Cash.Proof.leaf ⟨0, 1, 0⟩ q100
   have q539 := Cash.Proof.right0 _ _ _ _ _ q537 (@Cash.Proof.aj ℝ q3 q339 q538)
   have q541 := @Cash.Proof.cLeaf ℝ q3 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q542 := @Cash.Proof.right0 ℝ _ q195 q199 q50 Cash.Proof.z q199 q541 (@Cash.Proof.azl ℝ q3 q199)
   let q543 := Cash.Proof.node q52 q199
   have q544 := @Cash.Proof.left1 ℝ _ q52 q50 q202 q199 q543 q542 (@Cash.Proof.aj ℝ q3 q52 q199)
   let q545 := Cash.Proof.node q201 q57
   have q546 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q57 q201) (@Cash.Proof.aj ℝ q3 q545 q196)
   have q547 := @Cash.Proof.aj ℝ q3 q543 (Cash.Proof.node q545 q196)
   have q548 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q59 q206 (Cash.Proof.both _ _ _ _ _ _ _ q544 q546 q547)
   have q549 := @Cash.Proof.cLeaf ℝ q3 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q550 := @Cash.Proof.right0 ℝ _ q52 q199 q339 Cash.Proof.z q199 q549 (@Cash.Proof.azl ℝ q3 q199)
   let q551 := Cash.Proof.node q57 q538
   have q552 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q538 q57) (@Cash.Proof.aj ℝ q3 q201 q551)
   let q553 := Cash.Proof.node q201 q551
   have q554 := Cash.Proof.right0 _ _ _ _ _ q552 (@Cash.Proof.aj ℝ q3 q553 q196)
   have q555 := @Cash.Proof.aj ℝ q3 q199 (Cash.Proof.node q553 q196)
   have q557 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q414
   let q558 := Cash.Proof.node q168 q402
   have q559 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q168 q402) (@Cash.Proof.aj ℝ q3 q401 q558)
   let q560 := Cash.Proof.node q401 q558
   have q561 := Cash.Proof.right0 _ _ _ _ _ q559 (@Cash.Proof.aj ℝ q3 q560 q412)
   have q562 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q414) (Cash.Proof.node q560 q412)
   have q563 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q564 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q56) rfl
   have q565 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q168
   have q566 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q57 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q168 (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 0⟩ Cash.Proof.eps) q168) q563 q564 q565
   have q568 := @Cash.Proof.right0 ℝ _ q168 q402 q57 Cash.Proof.z q402 q448 (@Cash.Proof.azl ℝ q3 q402)
   let q569 := Cash.Proof.node q436 q402
   have q570 := @Cash.Proof.both ℝ _ q370 q57 q401 q558 q436 q402 q569 (@Cash.Proof.aj ℝ q3 q370 q401) q568 (@Cash.Proof.aj ℝ q3 q436 q402)
   have q571 := Cash.Proof.right0 _ _ _ _ _ q570 (@Cash.Proof.aj ℝ q3 q569 q412)
   let q572 := Cash.Proof.node q411 q426
   have q573 := @Cash.Proof.right1 ℝ _ q411 q404 q373 q426 q572 (@Cash.Proof.ajs ℝ q3 q373 q404) (@Cash.Proof.aj ℝ q3 q411 q426)
   have q574 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q572
   have q575 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q572) (Cash.Proof.node q569 q412)
   have q576 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q573 q574) q571 q575
   have q579 := @Cash.Proof.right1 ℝ _ q370 q401 q201 Cash.Proof.z q370 q516 (@Cash.Proof.azr ℝ q3 q370)
   have q580 := @Cash.Proof.cLeaf ℝ q3 q100 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q581 := @Cash.Proof.left1 ℝ _ q57 q538 q402 Cash.Proof.z q57 q580 (@Cash.Proof.azr ℝ q3 q57)
   have q582 := @Cash.Proof.both ℝ _ q201 q551 q436 q402 q370 q57 q372 q579 q581 (@Cash.Proof.aj ℝ q3 q370 q57)
   have q583 := @Cash.Proof.aLeaf ℝ q3 q114 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   let q584 := Cash.Proof.node q372 q412
   have q585 := @Cash.Proof.both ℝ _ q553 q196 q569 q492 q372 q412 q584 q582 q583 (@Cash.Proof.aj ℝ q3 q372 q412)
   have q586 := @Cash.Proof.right0 ℝ _ q404 q373 q199 Cash.Proof.z q373 q505 (@Cash.Proof.azl ℝ q3 q373)
   let q587 := Cash.Proof.node q411 q373
   have q588 := @Cash.Proof.right1 ℝ _ q411 q426 q199 q373 q587 q586 (@Cash.Proof.aj ℝ q3 q411 q373)
   have q589 := Cash.Proof.both _ _ _ _ _ _ _ q588 q585 (@Cash.Proof.aj ℝ q3 q587 q584)
   have q591 := @Cash.Proof.cLeaf ℝ q3 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q592 := @Cash.Proof.both ℝ _ q195 q240 q50 q409 Cash.Proof.z Cash.Proof.z Cash.Proof.z q591 q501 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q593 := @Cash.Proof.both ℝ _ q281 q253 q411 q373 Cash.Proof.z Cash.Proof.z Cash.Proof.z q592 q507 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q594 := Cash.Proof.both _ _ _ _ _ _ _ q515 q165 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q595 := Cash.Proof.both _ _ _ _ _ _ _ q594 q115 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q596 := @Cash.Proof.both ℝ _ (Cash.Proof.node q281 q253) (Cash.Proof.node q251 q196) q587 q584 Cash.Proof.z Cash.Proof.z Cash.Proof.z q593 q595 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q600 := fun (q1 : ¬D⁻¹ ^ 3 ≤ Band.mu A) => have q226 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q225 (Cash.Proof.negLE _ _ _ q1) :); have q234 := (Cash.Proof.hmul _ _ _ _ _ q226 (@Cash.Proof.hpos ℝ q3 (⟨10, 0, 0⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q230 q227 q233) :); have q235 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q211 q234 (@Cash.Proof.both ℝ _ _ q209 _ q232 q231 _ _ (@Cash.Proof.right1 ℝ _ q231 _ _ _ q231 (@Cash.Proof.cLeaf ℝ _ q7 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q231)) (@Cash.Proof.aj ℝ _ q209 q232) (@Cash.Proof.aj ℝ _ q231 _)) :); have q289 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q39 q226 q255) q280
     (Cash.Proof.both _ _ _ _ _ _ _ q285 q287 q288) :); have q300 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q235 q289 (Cash.Proof.both _ _ _ _ _ _ _ q293 q298 q299) :);
     have q323 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q206 q300 q322 :); have q336 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q103 q323 (Cash.Proof.both _ _ _ _ _ _ _ q334 q330 q335) :);
     have q375 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q40 q226 q374 :); have q390 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q375 q389 (@Cash.Proof.both ℝ _ q373 q372 _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q373 _)
     (@Cash.Proof.left1 ℝ _ q370 q57 _ _ _ (@Cash.Proof.aj ℝ _ q57 _) (@Cash.Proof.aj ℝ _ q370 _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q417 := (Cash.Proof.hmul _ _ _ _ _ q205 q226 (Cash.Proof.mulL _ _ _ _ _ _ q413 q405 q416) :);
     have q424 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q395 q417 (Cash.Proof.both _ _ _ _ _ _ _ q418 q422 q423) :); have q441 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q390 q424 q440 :); have q529 := (fun
     (q2 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.node q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7))) => have q349 := (Cash.Proof.hmul _ _ _ _ _ q2 q348 (Cash.Proof.mulR _ _ _ _ _ _ q340 q345 q347) :);
     have q350 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q349 q92 (@Cash.Proof.both ℝ _ q346 _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ q339 q274 _ _ _ (@Cash.Proof.ajs ℝ _ q339 _) (@Cash.Proof.aj ℝ _ _ q274))
     (@Cash.Proof.left0 ℝ _ q344 q57 _ _ _ (@Cash.Proof.ajs ℝ _ q344 _) (@Cash.Proof.aj ℝ _ _ q57)) (@Cash.Proof.aj ℝ _ _ _)) :); have q366 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q350 q365
     (Cash.Proof.both _ _ _ _ _ _ _ q354 q360 q361) :); have q455 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q366 q441 q454 :);
     have q497 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q455 q473 q496 :); have q527 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q336 q497 q526 :);
     have q528 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q59 q527 (@Cash.Proof.both ℝ _ _ q57 _ q168 _ _ _ (@Cash.Proof.both ℝ _ q52 q50 q339 q195 _ _ _ (@Cash.Proof.cLeaf ℝ _ q51 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.cLeaf ℝ _ q49 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) q448 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q528 :) :); have q567 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _
     (Cash.Proof.heqMul _ _ _ q177 q566) q417 (Cash.Proof.both _ _ _ _ _ _ _ q557 q561 q562) :); have q577 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q375 q567 q576 :);
     have q578 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q577 q131 (@Cash.Proof.both ℝ _ _ _ _ q412 q572 _ _ (@Cash.Proof.left0 ℝ _ _ q572 _ _ q572 q474 (@Cash.Proof.azl ℝ _ q572)) (@Cash.Proof.left1 ℝ _ q569 q412 q412 q492 _ q491
     (@Cash.Proof.aj ℝ _ q569 q492)) (@Cash.Proof.aj ℝ _ q572 _)) :); have q598 := (fun (q530 : Cash.Proof.Holds Cash.Proof.Kind.gt q531) =>
     have q535 := (@Cash.Proof.hmul ℝ _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt q531 q5 q346 q530 q267 q534 :); have q540 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q535 (Cash.Proof.heqMul _ _ _ q92 q97) q539 :);
     have q556 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q540 q548 (Cash.Proof.both _ _ _ _ _ _ _ q550 q554 q555) :); have q590 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q556 q578 q589 :);
     have q597 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q39 q226 q255) q590 q596 :); (Cash.Proof.hfalse q597 :) :);
     (Or.elim (@Cash.Proof.branchWeak ℝ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))) q529 q598 :)
   exact Classical.byContradiction q600)

lemma Shelf.mu_hi (h : Shelf D A) : A.mu ≤ D := by
  (set_option backward.isDefEq.respectTransparency false in
   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q5 := fun (q2 : 0 < A.b⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _))
     (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q2
   let q7 := Cash.Proof.pre A.b 1 Cash.Proof.eps
   have q8 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 A.b) q8
   have q10 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
   have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q9 q10
   have q13 := fun (q6 : A.b ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 q6
   have q14 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 A.b))
   have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q17 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
   have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 A.b) q16 q17
   have q19 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 (Band.pos' A)
   have q20 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q22 := fun (q15 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q15 q19 q20)
   have q23 := Or.resolve_right (Or.imp q5 q13 (And.left q14)) q22
   let q25 := Cash.Proof.pre A.a⁻¹ 1 Cash.Proof.eps
   have q26 := @Cash.Proof.cLeaf ℝ q3 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)) q26
   have q28 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q25)
   have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q27 q28
   have q31 := fun (q24 : A.a⁻¹ ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q29 q24
   have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   let q34 := Cash.Proof.pre A.a 1 Cash.Proof.eps
   have q35 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q34)
   have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 A.a) q33 q35
   have q38 := fun (q32 : 0 < A.a) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q36 q32
   have q39 := And.left (And.right (@Cash.Rules.inv_rule ℝ q3 A.a))
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q42 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨10, 0, 0⟩) rfl) q41
   have q43 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre D 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q44 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 D) q43
   let q45 := Cash.Proof.pre A.b⁻¹ 1 Cash.Proof.eps
   have q46 := @Cash.Proof.cLeaf ℝ q3 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (A.b⁻¹)) q46
   let q48 := Cash.Proof.leaf ⟨0, 1, 0⟩ q45
   have q49 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q25) q48
   have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (A.a⁻¹)) q47 q49
   let q51 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps)
   have q52 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q25) (Cash.Proof.node q51 q48)
   have q53 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q48 q51) q52
   have q56 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 10) q56
   have q58 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
   have q59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 D) q57 q58
   have q60 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q59 (large h)
   have q61 := Cash.Proof.hadd _ _ _ _ _ q60 q23 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q63 := @Cash.Proof.cLeaf ℝ q3 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q66 := Cash.Proof.preR A.a _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q45)
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
   have q70 := @Cash.Proof.cLeaf ℝ q3 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q71 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 A.a) q70
   have q72 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
   have q73 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q71 q72
   have q75 := fun (q69 : A.a = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q73 q69
   have q77 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q3 A.a) (@Cash.Proof.normAtom ℝ q3 A.a) (@Cash.Proof.normAtom ℝ q3 (A.a⁻¹))
   have q78 := Cash.Proof.preL A.a _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q25)
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q78 rfl
   have q80 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 A.a) q77 q79
   have q81 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre A.a 1 q25) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q82 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q80 q81) (@Cash.Proof.aj ℝ _ _ _)
   have q84 := fun (q76 : A.a * A.a⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q82 q76
   have q85 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 A.a))
   have q87 := @Cash.Proof.cLeaf ℝ q3 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q92 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q44 (@Cash.Proof.azl ℝ q3 q51)
   have q94 := fun (q91 : D = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q92 q91
   have q96 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q3 D) (@Cash.Proof.normAtom ℝ q3 D) (@Cash.Proof.normAtom ℝ q3 (D⁻¹))
   let q97 := Cash.Proof.pre D⁻¹ 1 Cash.Proof.eps
   have q98 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q97)
   have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q98 rfl
   have q100 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 D) q96 q99
   let q101 := Cash.Proof.pre D 1 q97
   have q102 := @Cash.Proof.cLeaf ℝ q3 q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q103 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q100 q102) (@Cash.Proof.aj ℝ _ _ _)
   have q105 := fun (q95 : D * D⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q103 q95
   have q106 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 D))
   have q108 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre D 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q110 := fun (q107 : Cash.Proof.Holds Cash.Proof.Kind.eq q51) => have q109 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q107 (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q42 q60 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q56
     (@Cash.Proof.azl ℝ _ _))) q108 :); (Cash.Proof.hfalse q109 :)
   have q111 := Or.resolve_left (Or.imp q94 q105 (And.right (And.right q106))) q110
   have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q113 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q101) rfl
   have q114 := Cash.Proof.mulL _ _ _ _ _ _ q112 q113 (@Cash.Proof.aj ℝ _ _ _)
   have q115 := Cash.Proof.preR D _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q34)
   have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q115 rfl
   have q117 := Cash.Proof.preL A.a _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q45)
   have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q117 rfl
   let q119 := Cash.Proof.pre D 1 q34
   let q120 := Cash.Proof.leaf ⟨0, 1, 0⟩ q119
   let q121 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre A.a 1 q45)
   have q122 := Cash.Proof.mulR _ _ _ _ _ _ q116 q118 (@Cash.Proof.ajs ℝ q3 q120 q121)
   have q123 := Cash.Proof.mulR _ _ _ _ _ _ q79 q122 (@Cash.Proof.aj ℝ _ _ _)
   have q125 := @Cash.Proof.cLeaf ℝ q3 q97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q126 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (D⁻¹)) q125
   have q127 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q34) (Cash.Proof.leaf ⟨0, 1, 0⟩ q97)
   have q128 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 A.a) q126 q127
   have q129 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q128 (lo h)
   have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q98 rfl
   have q131 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q34)
   have q132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q131 rfl
   have q133 := Cash.Proof.mulR _ _ _ _ _ _ q130 q132 (@Cash.Proof.aj ℝ _ _ _)
   have q134 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q42 q60 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q56 (@Cash.Proof.azl ℝ _ _))) q129 q133
   have q135 := @Cash.Proof.cLeaf ℝ q3 q119 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q136 := @Cash.Proof.left1 ℝ _ q121 q120 (Cash.Proof.leaf ⟨1, 0, 0⟩ q119) Cash.Proof.z q121 q135 (@Cash.Proof.azr ℝ q3 q121)
   let q137 := Cash.Proof.leaf ⟨0, 1, 0⟩ q101
   have q138 := Cash.Proof.right1 _ _ _ _ _ q136 (@Cash.Proof.aj ℝ q3 q137 q121)
   have q139 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre A.a 1 q25)) (Cash.Proof.node q137 q121)
   have q144 := fun (q1 : ¬Band.mu A ≤ D) => have q54 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q50 q44 q53) (Cash.Proof.negLE _ _ _ q1) :); have q55 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q42 q54
     (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have q62 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q55 q61 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q56 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.both ℝ _ q51 q48 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q45 _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) :); have q65 := (fun (q40 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q25)) => have q64 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q40 q62 q63 :); (Cash.Proof.hfalse q64 :) :);
     have q68 := (Cash.Proof.hmul _ _ _ _ _ q23 (Or.resolve_left (Or.imp q31 q38 q39) q65) q67 :); have q89 := (fun (q86 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q34)) => have q88 := (Cash.Proof.hadd _ _ _ _ _ q86
     (Or.resolve_left (Or.imp q31 q38 q39) q65) q87 :); (Cash.Proof.hfalse q88 :) :); have q90 := (Or.resolve_left (Or.imp q75 q84 (And.right (And.right q85))) q89 :); have q124 := (Cash.Proof.hmul _ _ _ _ _ (Or.resolve_left
     (Or.imp q31 q38 q39) q65) q54 q123 :); have q140 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q124 q134 (Cash.Proof.left1 _ _ _ _ _ q138 q139) :); have q141 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
     (Cash.Proof.heqMul _ _ _ q111 q114) q140 (@Cash.Proof.both ℝ _ _ _ _ _ _ q121 _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.right0 ℝ _ q137 q121 _ _ q121 q102 (@Cash.Proof.azl ℝ _ q121)) (@Cash.Proof.aj ℝ _ _ q121)) :);
     have q142 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q90 q141 (@Cash.Proof.right0 ℝ _ _ q121 _ _ q121 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
     (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ q121)) :); have q143 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q68 q142 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) :); (Cash.Proof.hfalse q143 :)
   exact Classical.byContradiction q144)

lemma Shelf.shift_ratio (h : Shelf D A) (i : ℝ) :
    (shift A i).b ≤ 2 * (shift A i).a := by
  rw [shift_a,shift_b]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q5 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp i) 1 Cash.Proof.eps))
   have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp i)) q4 q5
   have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (exp_pos i)
   have q8 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre A.a 1 Cash.Proof.eps)
   have q9 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q8 rfl
   have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 A.a) q9
   have q11 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre A.b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 A.b) q11
   have q13 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre A.a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre A.b 1 Cash.Proof.eps))
   have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q10 q12 q13) (ratio h)
   have q15 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre A.b 1 Cash.Proof.eps)
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (rexp i) _ _ _ 1 q15) rfl
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL (rexp i) _ _ _ 1 q8) rfl
   have q18 := Cash.Proof.mulR _ _ _ _ _ _ q16 q17 (@Cash.Proof.ajs ℝ _ _ _)
   have q19 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp i) 1 (Cash.Proof.pre A.a 1 Cash.Proof.eps)) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q20 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (rexp i) 1 (Cash.Proof.pre A.a 1 Cash.Proof.eps))
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q20 rfl
   have q22 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp i)) (@Cash.Proof.normAtom ℝ q3 A.a) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (Cash.Proof.preL
     (rexp i) _ _ _ 1 q8) rfl)) q21
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (rexp i) _ _ _ 1 q15) rfl
   have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp i)) (@Cash.Proof.normAtom ℝ q3 A.b) q23
   have q25 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp i) 1 (Cash.Proof.pre A.b 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (rexp i) 1 (Cash.Proof.pre A.a 1 Cash.Proof.eps)))
   have q26 := Cash.Proof.normSub _ _ _ _ _ q24 (Cash.Proof.normNeg _ _ _ q22 q19) q25
   have q29 := fun (q1 : ¬rexp i * A.b ≤ 2 * (rexp i * A.a)) => have q27 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q26 (Cash.Proof.negLE _ _ _ q1) :); have q28 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
     (Cash.Proof.hmul _ _ _ _ _ q7 q14 q18) q27 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q19 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q28 :)
   exact Classical.byContradiction q29)

lemma Shelf.far (h : Shelf D A) (g : Shelf D B) {i j : ℝ} (gap : 2 * D^2 ≤ j-i) :
    (shift A i).b < (shift B j).a ∧
    exp (-2*(j-i)) ≤ (shift A i).a / (shift B j).b := by
  have large := h.large
  have dec : D^2 < exp (j-i) := by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                    have q3 := Cash.Proof.preB D _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                                    have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q3 rfl
                                    have q5 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q2 D)
                                    let q6 := Cash.Proof.pre (rexp (j - i)) 1 Cash.Proof.eps
                                    have q7 := @Cash.Proof.cLeaf ℝ q2 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp (j - i))) q7
                                    let q9 := Cash.Proof.pre D 2 Cash.Proof.eps
                                    have q10 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                    have q11 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q5 q4) q8 q10
                                    have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre i 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 i) q14
                                    let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre j 1 Cash.Proof.eps)
                                    have q17 := @Cash.Proof.aj ℝ q2 q16 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps))
                                    have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 j) q15 q17
                                    have q19 := @Cash.Proof.ajs ℝ q2 q16 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                    have q20 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q16) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps))
                                    have q21 := Cash.Proof.normAdd _ _ _ _ _ q18 (@Cash.Proof.normOne ℝ q2) (Cash.Proof.left0 _ _ _ _ _ q19 q20)
                                    have q22 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q23 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre j 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                    have q25 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre i 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q26 := Cash.Proof.both _ _ _ _ _ _ _ q24 q25 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                    have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp (j - i))) (Cash.Proof.normNeg _ _ _ q21 q26) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                    have q28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 (add_one_le_exp (j - i))
                                    have q29 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q9) rfl
                                    have q30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 2) (Cash.Proof.powDouble _ _ _ _ q5 q4) q29
                                    have q31 := @Cash.Proof.cLeaf ℝ q2 q9 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                    have q32 := Cash.Proof.normSub _ _ _ _ _ q18 (Cash.Proof.normNeg _ _ _ q30 q31) (@Cash.Proof.left0 ℝ _ q16 _ _ _ _ (@Cash.Proof.ajs ℝ _ q16 _) (@Cash.Proof.aj ℝ _ _ _))
                                    have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 gap
                                    have q34 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre j 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    let q35 := Cash.Proof.leaf ⟨0, 2, 0⟩ q9
                                    have q36 := Cash.Proof.right1 _ _ _ _ _ q34 (@Cash.Proof.azr ℝ q2 q35)
                                    have q37 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q35
                                    let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                    have q39 := Cash.Proof.left1 _ _ _ _ _ q14 (@Cash.Proof.azr ℝ q2 q38)
                                    have q40 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q35) q38
                                    have q41 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q36 q37) q39 q40
                                    have q42 := @Cash.Proof.aLeaf ℝ q2 q9 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q43 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                                    have q44 := @Cash.Proof.cLeaf ℝ q2 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q45 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                                    have q46 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q22 q42 q43) q44 q45
                                    have q48 := @Cash.Proof.cLeaf ℝ q2 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q50 := fun (q1 : ¬D ^ 2 < rexp (j - i)) => have q12 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 (Cash.Proof.negLT _ _ _ q1) :); have q13 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2
                                      (⟨1, 0, 0⟩) rfl) q12 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have q47 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q13
                                      (Cash.Proof.hadd _ _ _ _ _ q28 q33 q41) q46 :); have q49 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hsq _ _ q4) q47 q48 :); (Cash.Proof.hfalse q49 :)
                                    exact Classical.byContradiction q50)
  rw [shift_b,shift_b,shift_a,shift_a,
    show exp j = exp (j-i) * exp i from by rw [← exp_add, sub_add_cancel]]
  constructor
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := rexp (j - i)
     let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q5 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp i) 1 Cash.Proof.eps))
     have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp i)) q4 q5
     have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (exp_pos i)
     let q8 := Cash.Proof.pre A.b 1 Cash.Proof.eps
     have q9 := @Cash.Proof.cLeaf ℝ q3 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 A.b) q9
     let q11 := Cash.Proof.pre D 1 Cash.Proof.eps
     let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
     have q13 := @Cash.Proof.ajs ℝ q3 q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
     have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 D) q10 q13
     have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 (hi h)
     have q16 := Cash.Proof.preL (rexp i) _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q8)
     have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q16 rfl
     have q18 := Cash.Proof.preL (rexp i) _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q11)
     have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
     have q20 := Cash.Proof.mulR _ _ _ _ _ _ q17 q19 (@Cash.Proof.ajs ℝ _ _ _)
     have q22 := @Cash.Proof.cLeaf ℝ q3 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 D) q22
     let q24 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
     have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q23 (@Cash.Proof.azl ℝ q3 q24)
     have q27 := fun (q21 : D = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q25 q21
     have q29 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q3 D) (@Cash.Proof.normAtom ℝ q3 D) (@Cash.Proof.normAtom ℝ q3 (D⁻¹))
     let q30 := Cash.Proof.pre D⁻¹ 1 Cash.Proof.eps
     have q31 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q30)
     have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
     have q33 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 D) q29 q32
     let q34 := Cash.Proof.pre D 1 q30
     have q35 := @Cash.Proof.cLeaf ℝ q3 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q33 q35) (@Cash.Proof.aj ℝ _ _ _)
     have q38 := fun (q28 : D * D⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q36 q28
     have q39 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 D))
     have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
     have q42 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨10, 0, 0⟩) rfl) q41
     have q43 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
     have q44 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 10) q43
     have q45 := @Cash.Proof.ajs ℝ q3 q12 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
     have q46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 D) q44 q45
     have q47 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q46 large
     have q48 := Cash.Proof.right0 _ _ _ _ _ q43 (@Cash.Proof.azl ℝ q3 q12)
     have q49 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q42 q47 q48
     have q50 := @Cash.Proof.cLeaf ℝ q3 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q52 := fun (q40 : Cash.Proof.Holds Cash.Proof.Kind.eq q24) => have q51 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q40 q49 q50 :); (Cash.Proof.hfalse q51 :)
     have q53 := Or.resolve_left (Or.imp q27 q38 (And.right (And.right q39))) q52
     have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q34) rfl
     have q55 := Cash.Proof.preB D _ _ _ 1 1 (@Cash.Proof.epsR ℝ q3 q30)
     have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) q55 rfl
     have q57 := Cash.Proof.mulR _ _ _ _ _ _ q54 q56 (@Cash.Proof.ajs ℝ _ _ _)
     have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
     have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsL ℝ q3 q11) rfl
     let q60 := Cash.Proof.leaf ⟨0, 1, 9⟩ q11
     have q61 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q60
     let q62 := Cash.Proof.pre D 2 q30
     let q63 := Cash.Proof.leaf ⟨1, 0, 9⟩ q62
     have q64 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q63
     let q65 := Cash.Proof.leaf ⟨0, 1, 0⟩ q34
     have q66 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q63) (Cash.Proof.node q65 q60)
     have q67 := Cash.Proof.both _ _ _ _ _ _ _ q64 (@Cash.Proof.ajs ℝ q3 q60 q65) q66
     have q68 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q58 q59 q61) q57 q67
     have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q62) rfl
     have q70 := Cash.Proof.mulL _ _ _ _ _ _ q41 q69 (@Cash.Proof.aj ℝ _ _ _)
     have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q3 q34) rfl
     have q72 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9⟩) (⟨10, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q11) rfl
     have q73 := Cash.Proof.mulL _ _ _ _ _ _ q71 q72 (@Cash.Proof.aj ℝ _ _ q24)
     have q74 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q62)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10, 0⟩ q34) q24)
     have q75 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q53 q68) (Cash.Proof.mulL _ _ _ _ _ _ q70 q73 q74)
     have q77 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q78 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q30)
     have q80 := fun (q76 : 0 < D⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q29 q77 q78) q76
     have q83 := fun (q81 : D ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 q81
     have q86 := fun (q84 : Cash.Proof.Holds Cash.Proof.Kind.ge q24) => have q85 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q84 q49 q50 :); (Cash.Proof.hfalse q85 :)
     have q87 := Or.resolve_right (Or.imp q80 q83 (And.left q39)) q86
     have q88 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q3 D)
     have q89 := Cash.Proof.preB D _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
     have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q89 rfl
     have q91 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre D 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q92 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q88 q90) q91
     have q93 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q92 (@Cash.Proof.ajs ℝ _ _ _)
     have q94 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q93 dec
     have q95 := Cash.Proof.preR D _ _ _ 2 (@Cash.Proof.epsR ℝ q3 q30)
     have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q95 rfl
     have q97 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q30)
     have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
     let q99 := Cash.Proof.leaf ⟨0, 1, 0⟩ q62
     let q100 := Cash.Proof.pre q2 1 q30
     let q101 := Cash.Proof.leaf ⟨1, 0, 0⟩ q100
     have q102 := Cash.Proof.mulR _ _ _ _ _ _ q96 q98 (@Cash.Proof.aj ℝ q3 q99 q101)
     have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
     have q104 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q34) rfl
     have q105 := Cash.Proof.mulL _ _ _ _ _ _ q103 q104 (@Cash.Proof.aj ℝ _ _ _)
     have q106 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps) q99
     let q107 := Cash.Proof.leaf ⟨10, 0, 0⟩ q34
     let q108 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps) q99
     have q109 := @Cash.Proof.aj ℝ q3 q108 (Cash.Proof.node q107 q101)
     have q110 := Cash.Proof.both _ _ _ _ _ _ _ q106 (@Cash.Proof.aj ℝ q3 q107 q101) q109
     have q111 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q53 q105) (Cash.Proof.hmul _ _ _ _ _ q87 q94 q102) q110
     have q112 := @Cash.Proof.cLeaf ℝ q3 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q113 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (D⁻¹)) q112
     let q114 := Cash.Proof.pre B.a 1 Cash.Proof.eps
     have q115 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q114) (Cash.Proof.leaf ⟨0, 1, 0⟩ q30)
     have q116 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 B.a) q113 q115
     have q117 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q116 (lo g)
     have q118 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q30)
     have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q118 rfl
     have q120 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q114)
     have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q120 rfl
     let q122 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q114)
     have q123 := @Cash.Proof.ajs ℝ q3 q122 (Cash.Proof.leaf ⟨0, 1, 0⟩ q100)
     have q124 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (@Cash.Proof.hadd ℝ _ _ _ _ _ _ (@Cash.Proof.hmul ℝ _ _ _ q12 q12 _ q49 q49 q90) q94 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q91 (@Cash.Proof.azl ℝ _ _))) q117
       (Cash.Proof.mulR _ _ _ _ _ _ q121 q119 q123)
     have q125 := @Cash.Proof.cLeaf ℝ q3 q100 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q126 := @Cash.Proof.left1 ℝ _ q107 q101 (Cash.Proof.leaf ⟨0, 1, 0⟩ q100) Cash.Proof.z q107 q125 (@Cash.Proof.azr ℝ q3 q107)
     have q127 := Cash.Proof.right0 _ _ _ _ _ q126 (@Cash.Proof.aj ℝ q3 q107 q122)
     have q128 := @Cash.Proof.aj ℝ q3 q108 (Cash.Proof.node q107 q122)
     have q129 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q111 q124 (Cash.Proof.left1 _ _ _ _ _ q127 q128)
     have q130 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q75 q129 (@Cash.Proof.both ℝ _ _ _ q108 _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ q99 _ _ _ q43 (@Cash.Proof.cLeaf ℝ _ q62 _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z))
       (@Cash.Proof.both ℝ _ _ q24 q107 q122 _ _ _ (@Cash.Proof.cLeaf ℝ _ q34 _ _ rfl) (@Cash.Proof.ajs ℝ _ q24 q122) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _))
     have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q18 rfl
     have q132 := Cash.Proof.preL (rexp i) _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q114)
     have q133 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q132) rfl
     let q134 := Cash.Proof.pre q2 1 (Cash.Proof.pre (rexp i) 1 q114)
     have q135 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q134) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp i) 1 q11))
     have q136 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q7 q130 (Cash.Proof.mulR _ _ _ _ _ _ q133 q131 q135)
     have q137 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (rexp i) 1 Cash.Proof.eps)
     have q138 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q137) rfl
     have q139 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) (@Cash.Proof.normAtom ℝ q3 (rexp i)) q138
     have q140 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q132) rfl
     have q141 := Cash.Proof.normMul _ _ _ _ _ q139 (@Cash.Proof.normAtom ℝ q3 B.a) q140
     have q142 := @Cash.Proof.cLeaf ℝ q3 q134 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q143 := @Cash.Proof.normNeg ℝ _ (q2 * rexp i * B.a) (Cash.Proof.leaf ⟨1, 0, 0⟩ q134) (Cash.Proof.leaf ⟨0, 1, 0⟩ q134) q141 q142
     have q144 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
     have q145 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp i)) (@Cash.Proof.normAtom ℝ q3 A.b) q144
     have q146 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp i) 1 q8)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q134)
     have q150 := fun (q1 : ¬rexp i * A.b < q2 * rexp i * B.a) => have q147 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q145 q143 q146) (@Cash.Proof.negLT ℝ _ _ _ q1) :);
       have q148 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q136 q147 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q142 (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) :);
       have q149 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q7 q15 q20) q148 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
       (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q149 :)
     exact Classical.byContradiction q150)
  rw [le_div_iff₀ (mul_pos (mul_pos (exp_pos _) (exp_pos _)) B.pos'),
    neg_mul, exp_neg, two_mul, exp_add, mul_inv]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := rexp (j - i)
   let q3 := q2⁻¹
   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q6 := Cash.Proof.pre B.b 1 Cash.Proof.eps
   let q7 := Cash.Proof.pre q3 1 q6
   let q8 := Cash.Proof.pre D⁻¹ 1 Cash.Proof.eps
   have q9 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 B.b) q9
   let q11 := Cash.Proof.pre D 1 Cash.Proof.eps
   let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
   let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
   have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 D) q10 (@Cash.Proof.aj ℝ q5 q12 q13)
   have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 (hi g)
   let q17 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q18 := @Cash.Proof.cLeaf ℝ q5 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q18
   let q20 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
   have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q19 (@Cash.Proof.azl ℝ q5 q20)
   have q23 := fun (q16 : q2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q21 q16
   have q25 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 q3)
   have q26 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre q3 1 Cash.Proof.eps)
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q26) rfl
   have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q25 q27
   let q29 := Cash.Proof.pre q2 1 (Cash.Proof.pre q3 1 Cash.Proof.eps)
   have q30 := @Cash.Proof.cLeaf ℝ q5 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q28 q30) (@Cash.Proof.aj ℝ _ _ _)
   have q33 := fun (q24 : q2 * q2⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q31 q24
   have q34 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q2))
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q37 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨10, 0, 0⟩) rfl) q36
   have q38 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 10) q38
   have q40 := @Cash.Proof.ajs ℝ q5 q12 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
   have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 D) q39 q40
   have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q41 large
   have q43 := Cash.Proof.right0 _ _ _ _ _ q38 (@Cash.Proof.azl ℝ q5 q12)
   have q44 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q37 q42 q43
   have q45 := Cash.Proof.preB D _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
   have q47 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q44 q44 q46
   have q48 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q5 D)
   have q49 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre D 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q50 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q48 q46) q49
   have q51 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q50 (@Cash.Proof.ajs ℝ _ _ _)
   have q52 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q51 dec
   have q53 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q47 q52 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q49 (@Cash.Proof.azl ℝ _ _))
   have q54 := @Cash.Proof.cLeaf ℝ q5 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q56 := fun (q35 : Cash.Proof.Holds Cash.Proof.Kind.eq q20) => have q55 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q35 q53 q54 :); (Cash.Proof.hfalse q55 :)
   have q57 := Or.resolve_left (Or.imp q23 q33 (And.right (And.right q34))) q56
   have q58 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q11)
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q58) (@Eq.refl Bool true)
   have q60 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q6)
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q60) rfl
   have q62 := Cash.Proof.mulR _ _ _ _ _ _ q59 q61 (@Cash.Proof.ajs ℝ _ _ _)
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q11) rfl
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q6) rfl
   have q65 := Cash.Proof.mulR _ _ _ _ _ _ q63 q64 (@Cash.Proof.aj ℝ q5 q12 q13)
   let q66 := Cash.Proof.pre q2 1 q7
   let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
   let q68 := Cash.Proof.pre q2 1 (Cash.Proof.pre q3 1 q11)
   let q69 := Cash.Proof.leaf ⟨0, 1, 0⟩ q68
   have q70 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q12 q67) (Cash.Proof.node q69 q13)
   have q71 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q12 q67) (@Cash.Proof.ajs ℝ q5 q13 q69) q70
   have q72 := Cash.Proof.heqMul _ _ _ q57 (Cash.Proof.mulL _ _ _ _ _ _ q65 q62 q71)
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q66) (@Eq.refl Bool true)
   let q75 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   let q76 := Cash.Proof.leaf ⟨0, 1, 0⟩ q66
   have q77 := Cash.Proof.mulL _ _ _ _ _ _ q73 q74 (@Cash.Proof.aj ℝ q5 q75 q76)
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q68) (@Eq.refl Bool true)
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
   let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q68
   let q81 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
   have q82 := Cash.Proof.mulL _ _ _ _ _ _ q78 q79 (@Cash.Proof.aj ℝ q5 q80 q81)
   have q83 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q75 q76) (Cash.Proof.node q80 q81)
   have q84 := Cash.Proof.heqMul _ _ _ q72 (Cash.Proof.mulL _ _ _ _ _ _ q77 q82 q83)
   have q85 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q7)
   have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 rfl
   have q87 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q8)
   have q88 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q87 rfl
   let q89 := Cash.Proof.pre q2 1 q8
   have q90 := @Cash.Proof.aj ℝ q5 q67 (Cash.Proof.leaf ⟨0, 1, 0⟩ q89)
   have q94 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q95 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 D) q94
   have q96 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q95 (@Cash.Proof.azl ℝ q5 q75)
   have q98 := fun (q93 : D = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q96 q93
   have q100 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q5 D) (@Cash.Proof.normAtom ℝ q5 D) (@Cash.Proof.normAtom ℝ q5 (D⁻¹))
   have q101 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q8)
   have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q101 rfl
   have q103 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 D) q100 q102
   let q104 := Cash.Proof.pre D 1 q8
   have q105 := @Cash.Proof.cLeaf ℝ q5 q104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q106 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q103 q105) (@Cash.Proof.aj ℝ _ _ _)
   have q108 := fun (q99 : D * D⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q106 q99
   have q109 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 D))
   have q111 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q113 := fun (q110 : Cash.Proof.Holds Cash.Proof.Kind.eq q75) => have q112 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q110 q44 q111 :); (Cash.Proof.hfalse q112 :)
   have q114 := Or.resolve_left (Or.imp q98 q108 (And.right (And.right q109))) q113
   have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q116 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q104) rfl
   have q117 := Cash.Proof.mulL _ _ _ _ _ _ q115 q116 (@Cash.Proof.aj ℝ _ _ _)
   have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsL ℝ q5 q11) rfl
   have q120 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 9⟩ q11)
   have q121 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q29) (@Eq.refl Bool true)
   have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) (Cash.Proof.preL q2 _ _ _ 1 q58) rfl
   let q123 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
   let q124 := Cash.Proof.leaf ⟨1, 0, 9⟩ q68
   have q125 := Cash.Proof.mulR _ _ _ _ _ _ q121 q122 (@Cash.Proof.ajs ℝ q5 q123 q124)
   let q126 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 9⟩ q11)
   have q127 := @Cash.Proof.aj ℝ q5 q126 (Cash.Proof.node q124 q123)
   have q128 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q118 q119 q120) q125 q127
   have q129 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9⟩) (⟨0, 10, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
   have q130 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps) q12
   have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨0, 10, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q68) rfl
   have q132 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q29) rfl
   let q133 := Cash.Proof.leaf ⟨10, 0, 0⟩ q29
   have q134 := Cash.Proof.mulL _ _ _ _ _ _ q131 q132 (@Cash.Proof.aj ℝ q5 q69 q133)
   have q135 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps) q12) (Cash.Proof.node q69 q133)
   have q136 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q115 q129 q130) q134 q135
   have q137 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q57 q128) q136
   have q138 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨0, 10, 0⟩) (⟨0, 10, 0⟩) (⟨0, 20, 0⟩) rfl
   have q139 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 20, 0⟩ Cash.Proof.eps) q12
   let q140 := Cash.Proof.leaf ⟨10, 0, 0⟩ q104
   let q141 := Cash.Proof.node q140 q69
   have q142 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q140 q69) (@Cash.Proof.aj ℝ q5 q141 q133)
   have q143 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 20, 0⟩ Cash.Proof.eps) q12) (Cash.Proof.node q141 q133)
   have q144 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q138 q139) q142 q143
   have q145 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q114 q117) q137 q144
   have q146 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q104) rfl
   have q147 := Cash.Proof.preB D _ _ _ 1 1 (@Cash.Proof.epsR ℝ q5 q8)
   have q148 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) q147 rfl
   have q149 := Cash.Proof.mulR _ _ _ _ _ _ q146 q148 (@Cash.Proof.aj ℝ _ _ _)
   let q150 := Cash.Proof.pre D 2 q8
   have q151 := @Cash.Proof.aj ℝ q5 q126 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q104) (Cash.Proof.leaf ⟨1, 0, 9⟩ q150))
   have q152 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q118 q119 q120) q149 q151
   have q153 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9⟩) (⟨10, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
   have q154 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) q75
   have q155 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q5 q104) rfl
   have q156 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q150) rfl
   have q157 := Cash.Proof.mulL _ _ _ _ _ _ q155 q156 (@Cash.Proof.aj ℝ _ _ _)
   let q158 := Cash.Proof.node (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) q75
   let q159 := Cash.Proof.leaf ⟨0, 10, 0⟩ q104
   have q160 := @Cash.Proof.aj ℝ q5 q158 (Cash.Proof.node q159 (Cash.Proof.leaf ⟨1, 0, 0⟩ q150))
   have q161 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q36 q153 q154) q157 q160
   have q162 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q114 q152) q161
   have q164 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   let q165 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
   have q166 := Cash.Proof.normSub _ _ _ _ _ q100 q164 (@Cash.Proof.azr ℝ q5 q165)
   have q168 := fun (q163 : 0 < D⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q166 q163
   have q171 := fun (q169 : D ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q96 q169
   have q174 := fun (q172 : Cash.Proof.Holds Cash.Proof.Kind.ge q75) => have q173 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q172 q44 q111 :); (Cash.Proof.hfalse q173 :)
   have q175 := Or.resolve_right (Or.imp q168 q171 (And.left q109)) q174
   have q176 := Cash.Proof.preR D _ _ _ 2 (@Cash.Proof.epsR ℝ q5 q8)
   have q177 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q176 rfl
   have q178 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q87 rfl
   let q179 := Cash.Proof.leaf ⟨1, 0, 0⟩ q89
   have q180 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q150) q179
   have q181 := Cash.Proof.hmul _ _ _ _ _ q175 q52 (Cash.Proof.mulR _ _ _ _ _ _ q177 q178 q180)
   have q182 := @Cash.Proof.cLeaf ℝ q5 q150 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q183 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q150) q179 (Cash.Proof.leaf ⟨1, 0, 0⟩ q150) Cash.Proof.z q179 q182 (@Cash.Proof.azl ℝ q5 q179)
   have q184 := Cash.Proof.left1 _ _ _ _ _ q183 (@Cash.Proof.aj ℝ q5 q159 q179)
   have q185 := @Cash.Proof.aj ℝ q5 q158 (Cash.Proof.node q159 q179)
   have q186 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q162 q181 (Cash.Proof.left1 _ _ _ _ _ q184 q185)
   have q187 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q5 q29) rfl
   let q188 := Cash.Proof.leaf ⟨0, 10, 0⟩ q29
   have q189 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) q188
   have q190 := Cash.Proof.heqMul _ _ _ q57 (Cash.Proof.mulL _ _ _ _ _ _ q36 q187 q189)
   have q191 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
   have q192 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨20, 0, 0⟩ Cash.Proof.eps) q75
   let q193 := Cash.Proof.node q188 q179
   have q194 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q188 q179) (@Cash.Proof.aj ℝ q5 q159 q193)
   have q195 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨20, 0, 0⟩ Cash.Proof.eps) q75) (Cash.Proof.node q159 q193)
   have q196 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q191 q192) q194 q195
   have q197 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q190 q186 q196
   have q198 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 20, 0⟩) (⟨20, 0, 0⟩) rfl
   have q199 := Cash.Proof.both _ _ _ _ _ _ _ q198 q94 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q200 := @Cash.Proof.cLeaf ℝ q5 q104 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q201 := @Cash.Proof.left0 ℝ _ q140 q69 q159 Cash.Proof.z q69 q200 (@Cash.Proof.azl ℝ q5 q69)
   have q202 := @Cash.Proof.cLeaf ℝ q5 q29 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q203 := @Cash.Proof.right0 ℝ _ q188 q179 q133 Cash.Proof.z q179 q202 (@Cash.Proof.azl ℝ q5 q179)
   have q204 := @Cash.Proof.both ℝ _ q141 q133 q159 q193 q69 q179 (Cash.Proof.node q69 q179) q201 q203 (@Cash.Proof.aj ℝ q5 q69 q179)
   have q205 := Cash.Proof.both _ _ _ _ _ _ _ q199 q204 (@Cash.Proof.azl ℝ q5 (Cash.Proof.node q69 q179))
   have q206 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q145 q197 q205
   have q207 := @Cash.Proof.cLeaf ℝ q5 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q208 := @Cash.Proof.cLeaf ℝ q5 q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q209 := @Cash.Proof.left1 ℝ _ q81 (Cash.Proof.leaf ⟨0, 1, 0⟩ q89) q179 Cash.Proof.z q81 q208 (@Cash.Proof.azr ℝ q5 q81)
   have q210 := Cash.Proof.both _ _ _ _ _ _ _ q207 q209 (@Cash.Proof.azl ℝ q5 q81)
   have q211 := Cash.Proof.left1 _ _ _ _ _ q210 (@Cash.Proof.aj ℝ q5 q75 q81)
   have q213 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q214 := Cash.Proof.both _ _ _ _ _ _ _ q94 q213 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q216 := fun (q4 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8))) => have q91 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q4 q53
     (Cash.Proof.mulL _ _ _ _ _ _ q86 q88 q90) :); have q92 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q84 q91 (@Cash.Proof.both ℝ _ _ _ q67 _ q75 _ _ (@Cash.Proof.left1 ℝ _ q75 q76 q67 _ q75 (@Cash.Proof.cLeaf ℝ _ q66 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q75)) (@Cash.Proof.left1 ℝ _ q80 q81 _ _ _ (@Cash.Proof.aj ℝ _ q81 _) (@Cash.Proof.aj ℝ _ q80 _)) (@Cash.Proof.aj ℝ _ q75 _)) :);
     have q212 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q92 q206 q211 :); have q215 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15 q212 q214 :); (Cash.Proof.hfalse q215 :)
   have q218 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q219 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp i) 1 Cash.Proof.eps))
   have q220 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp i)) q218 q219
   have q221 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q220 (exp_pos i)
   have q222 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q223 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (D⁻¹)) q222
   let q224 := Cash.Proof.pre A.a 1 Cash.Proof.eps
   have q225 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q224) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
   have q226 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 A.a) q223 q225
   have q227 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q226 (lo h)
   have q228 := Cash.Proof.preL (rexp i) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q224)
   have q229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q228 rfl
   have q230 := Cash.Proof.preL (rexp i) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q8)
   have q231 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q230 rfl
   have q232 := Cash.Proof.mulR _ _ _ _ _ _ q229 q231 (@Cash.Proof.ajs ℝ _ _ _)
   have q233 := Cash.Proof.preR (rexp i) _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q17)
   have q234 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q233 rfl
   have q235 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 (rexp i)) q234
   have q236 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q6)
   have q237 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (rexp i) _ _ _ 1 q236) (@Eq.refl Bool true)
   have q238 := Cash.Proof.normMul _ _ _ _ _ q235 (@Cash.Proof.normAtom ℝ q5 B.b) q237
   have q239 := Cash.Proof.preL q3 _ _ _ 2 (@Cash.Proof.epsL ℝ q5 q6)
   have q240 := Cash.Proof.preR (rexp i) _ _ _ 1 (Cash.Proof.preR q2 _ _ _ 1 q239)
   have q241 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q240 (@Eq.refl Bool true)
   have q242 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q243 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q242 rfl
   have q244 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ q5 q3) q243
   have q245 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (rexp i) 1 q224) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q246 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp i)) (@Cash.Proof.normAtom ℝ q5 A.a) q229) q245
   let q247 := Cash.Proof.pre (rexp i) 1 (Cash.Proof.pre q2 1 (Cash.Proof.pre q3 2 q6))
   have q248 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q247) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp i) 1 q224))
   have q249 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q244 q238 q241) q246 q248
   have q251 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q230 rfl
   have q252 := Cash.Proof.preL (rexp i) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q7)
   have q253 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q252 rfl
   let q254 := Cash.Proof.pre (rexp i) 1 q7
   have q255 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q254) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp i) 1 q8))
   have q258 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q254) (@Eq.refl Bool true)
   have q259 := Cash.Proof.preR (rexp i) _ _ _ 1 (@Cash.Proof.preL ℝ _ q2 _ q7 _ 1 (@Cash.Proof.preB ℝ _ q3 _ q6 q6 1 1 (@Cash.Proof.epsL ℝ q5 q6)))
   have q260 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q259 (@Eq.refl Bool true)
   have q261 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q254) (Cash.Proof.leaf ⟨0, 1, 0⟩ q247)
   have q262 := Cash.Proof.heqMul _ _ _ q57 (Cash.Proof.mulL _ _ _ _ _ _ q258 q260 q261)
   have q267 := fun (q1 : ¬q3 * q3 * (q2 * rexp i * B.b) ≤ rexp i * A.a) => have q250 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q249 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q265 := (fun (q217 : Cash.Proof.Holds Cash.Proof.Kind.gt
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) q165)) => have q256 := (Cash.Proof.hmul _ _ _ _ _ q221 q217 (Cash.Proof.mulR _ _ _ _ _ _ q253 q251 q255) :); have q257 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q250 q256
     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have q263 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q257 q262 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q247 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q254 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _))
     (@Cash.Proof.aj ℝ _ _ _)) :); have q264 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q221 q227 q232) q263 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
     (@Eq.refl Bool true)) q245 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q264 :) :);
     (Or.elim (@Cash.Proof.branchWeak ℝ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))) q216 q265 :)
   exact Classical.byContradiction q267)

/-- High shape tolerance. -/
def Close (A : Band) (i : ℝ) :=
  |A.a - 1| ≤ exp (-3*i) ∧ |A.b - 1.5| ≤ exp (-3*i)

set_option maxHeartbeats 4000000 in
lemma close_shift {i : ℝ}
    (ha : |A.a - exp i| ≤ exp (-2*i))
    (hb : |A.b - 1.5 * exp i| ≤ exp (-2*i)) :
    Close (shift A (-i)) i := by
  rw [Close, shift_a,shift_b,
    show -3*i = -i + -2*i by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                              have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                              let q4 := -i + -2 * i
                              let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                              have q7 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre i 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 i) q7
                              have q9 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                              have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 2) q9
                              have q11 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre i 1 Cash.Proof.eps)
                              have q12 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q11 rfl
                              have q13 := Cash.Proof.normMul _ _ _ _ _ q10 (@Cash.Proof.normAtom ℝ q6 i) q12
                              have q14 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre i 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨0, 3, 0⟩) rfl
                              have q15 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                              have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 3) q15
                              have q17 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) q11 rfl
                              have q18 := Cash.Proof.normMul _ _ _ _ _ q16 (@Cash.Proof.normAtom ℝ q6 i) q17
                              have q19 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre i 1 Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                              have q20 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q8 q13 q14) (Cash.Proof.normNeg _ _ _ q18 q19) q19
                              have q21 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt (-3 * i) q4) => Cash.Proof.certify _ _ _ _ q20 q5
                              have q23 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q8 q13 q14) q19
                              have q25 := fun (q22 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 (-3 * i)) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q18 q23 q19) q22
                              have q27 := @Cash.Proof.mzl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                              have q28 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q6) q27
                              have q30 := fun (q26 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q29 := (Cash.Proof.hadd _ _ _ _ _ q26 q28 (@Cash.Proof.azl ℝ q6 Cash.Proof.z) :); (Cash.Proof.hfalse q29 :)
                              have q33 := fun (q1 : ¬-3 * i = q4) => have q31 := (Or.resolve_left (Or.imp q21 q25 (Cash.Proof.neCases _ _ _ q1)) q30 :); have q32 := (Cash.Proof.hadd _ _ _ _ _ q31 (@Cash.Proof.hz ℝ q6)
                                (@Cash.Proof.azl ℝ q6 Cash.Proof.z) :); (Cash.Proof.hfalse q32 :)
                              exact Classical.byContradiction q33), exp_add, exp_neg]
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 := (rexp i)⁻¹
                      let q3 := q2 * A.a - 1
                      let q4 := |q3|
                      have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q6 := rexp (-2 * i)
                      let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      have q10 := fun (q7 : 0 < (rexp i)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)
                        (@Cash.Proof.normAtom ℝ _ q2)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q7
                      let q12 := Cash.Proof.pre (rexp i) 1 Cash.Proof.eps
                      have q13 := @Cash.Proof.cLeaf ℝ q8 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (rexp i)) q13
                      let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                      have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q14 (@Cash.Proof.azl ℝ q8 q15)
                      have q18 := fun (q11 : rexp i ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 q11
                      have q19 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 (rexp i)))
                      have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                      have q22 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)
                      have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (rexp i)) q21 q22
                      have q24 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23 (exp_pos i)
                      have q25 := @Cash.Proof.cLeaf ℝ q8 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q27 := fun (q20 : Cash.Proof.Holds Cash.Proof.Kind.ge q15) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q20 q24 q25)
                      have q28 := Or.resolve_right (Or.imp q10 q18 (And.left q19)) q27
                      let q29 := Cash.Proof.pre A.a 1 Cash.Proof.eps
                      have q30 := @Cash.Proof.cLeaf ℝ q8 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q31 := Cash.Proof.both _ _ _ _ _ _ _ q30 q25 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                      have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q15 _ (@Cash.Proof.normAtom ℝ _ _) q14 (@Cash.Proof.aj ℝ _ _ q15)) q31
                      let q33 := Cash.Proof.pre |A.a - rexp i| 1 Cash.Proof.eps
                      let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
                      have q35 := @Cash.Proof.aj ℝ q8 q34 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) (Cash.Proof.leaf ⟨1, 0, 0⟩ q12))
                      have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (|A.a - rexp i|)) q32 q35
                      have q37 := And.right (@Cash.Rules.abs_rule ℝ q8 (A.a - rexp i))
                      have q38 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q36 (And.left q37)
                      have q39 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q29)
                      have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q39 rfl
                      let q41 := Cash.Proof.pre q2 1 Cash.Proof.eps
                      have q42 := Cash.Proof.preR (rexp i) _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q41)
                      have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
                      let q44 := Cash.Proof.pre q2 1 q29
                      let q45 := Cash.Proof.leaf ⟨0, 1, 0⟩ q44
                      let q46 := Cash.Proof.pre (rexp i) 1 q41
                      let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
                      have q48 := Cash.Proof.mulR _ _ _ _ _ _ q40 q43 (@Cash.Proof.aj ℝ q8 q45 q47)
                      have q49 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q33)
                      have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
                      let q51 := Cash.Proof.pre q2 1 q33
                      let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
                      have q53 := @Cash.Proof.aj ℝ q8 q52 (Cash.Proof.node q45 q47)
                      have q54 := Cash.Proof.hmul _ _ _ _ _ q28 q38 (Cash.Proof.mulR _ _ _ _ _ _ q50 q48 q53)
                      let q56 := |q3|
                      have q57 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q58 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q8) q57
                      have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
                      let q60 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
                      have q61 := @Cash.Proof.normMul ℝ _ q2 A.a (Cash.Proof.leaf ⟨1, 0, 0⟩ q41) (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) q60 (@Cash.Proof.normAtom ℝ q8 q2) (@Cash.Proof.normAtom ℝ q8 A.a) q59
                      have q62 := @Cash.Proof.ajs ℝ q8 q60 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                      let q63 := Cash.Proof.pre q4 1 Cash.Proof.eps
                      have q64 := @Cash.Proof.cLeaf ℝ q8 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q65 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q4) q64
                      let q66 := Cash.Proof.leaf ⟨0, 1, 0⟩ q63
                      have q67 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q60 q66)
                      have q68 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q60 q66) q67
                      have q69 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q61 q58 q62) q65 q68
                      have q71 := fun (q55 : q56 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q69 q55
                      have q73 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q74 := @Cash.Proof.cLeaf ℝ q8 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q75 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q60 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q45 Cash.Proof.z Cash.Proof.z Cash.Proof.z q73 q74 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                      have q76 := @Cash.Proof.normNeg ℝ _ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q60) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q45) (Cash.Proof.normSub _ _ _ _ _ q61 q58 q62) q75
                      let q77 := Cash.Proof.node q45 q66
                      have q78 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q77
                      have q79 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q45 q66) q78
                      have q81 := fun (q72 : q56 = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q76 q65 q79) q72
                      have q82 := And.right (And.right (@Cash.Rules.abs_rule ℝ q8 q3))
                      have q84 := @Cash.Proof.cLeaf ℝ q8 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q85 := Cash.Proof.both _ _ _ _ _ _ _ q84 q13 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                      have q86 := @Cash.Proof.aj ℝ q8 q34 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) q15)
                      have q87 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (|A.a - rexp i|)) (Cash.Proof.normNeg _ _ _ q32 q85) q86
                      have q88 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q87 (And.left (And.right q37))
                      have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q42 rfl
                      let q90 := Cash.Proof.leaf ⟨0, 1, 0⟩ q46
                      have q91 := Cash.Proof.mulR _ _ _ _ _ _ q59 q89 (@Cash.Proof.aj ℝ q8 q60 q90)
                      let q92 := Cash.Proof.node q60 q90
                      have q93 := Cash.Proof.mulR _ _ _ _ _ _ q50 q91 (@Cash.Proof.aj ℝ q8 q52 q92)
                      let q94 := Cash.Proof.pre q6 1 Cash.Proof.eps
                      have q95 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q94)
                      have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q95 (@Eq.refl Bool true)
                      have q97 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) (@Cash.Proof.normAtom ℝ q8 q6) q96
                      let q98 := Cash.Proof.pre q2 1 q94
                      have q99 := @Cash.Proof.cLeaf ℝ q8 q98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q100 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q4) (Cash.Proof.normNeg _ _ _ q97 q99) (@Cash.Proof.ajs ℝ _ _ _)
                      have q103 := @Cash.Proof.cLeaf ℝ q8 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q104 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (|A.a - rexp i|)) q103
                      have q105 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q94) (Cash.Proof.leaf ⟨0, 1, 0⟩ q33)
                      have q106 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) q104 q105
                      have q107 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q106 ha
                      have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q49 rfl
                      let q109 := Cash.Proof.leaf ⟨1, 0, 0⟩ q98
                      let q110 := Cash.Proof.leaf ⟨0, 1, 0⟩ q51
                      have q111 := Cash.Proof.mulR _ _ _ _ _ _ q96 q108 (@Cash.Proof.ajs ℝ q8 q109 q110)
                      have q114 := fun (q112 : rexp i = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q16 q112
                      have q116 := Cash.Proof.preL (rexp i) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q41)
                      have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q116 rfl
                      have q118 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (rexp i)) (@Cash.Proof.normAtom ℝ q8 (rexp i)) (@Cash.Proof.normAtom ℝ q8 q2)
                      have q119 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (rexp i)) q118 q117
                      have q120 := @Cash.Proof.cLeaf ℝ q8 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q121 := @Cash.Proof.normNeg ℝ _ (rexp i * (rexp i)⁻¹) q47 q90 q119 q120
                      have q122 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q90
                      have q123 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) q121 q122
                      have q125 := fun (q115 : rexp i * (rexp i)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q123 q115
                      have q128 := fun (q126 : Cash.Proof.Holds Cash.Proof.Kind.eq q15) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q126 q24 q25)
                      have q129 := Or.resolve_left (Or.imp q114 q125 (And.right (And.right q19))) q128
                      have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                      have q131 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q46) (@Eq.refl Bool true)
                      have q132 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q47
                      have q133 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q90 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q47 (Cash.Proof.node (Cash.Proof.leaf
                        ⟨0, 1, 0⟩ Cash.Proof.eps) q47) q130 q131 q132
                      have q134 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q28 q107 q111) (Cash.Proof.heqMul _ _ _ q129 q133) (@Cash.Proof.right0 ℝ _ _ q47 _ _ _ (@Cash.Proof.left0 ℝ _ q110 q109 _ _ _
                        (@Cash.Proof.ajs ℝ _ q110 _) (@Cash.Proof.aj ℝ _ _ q109)) (@Cash.Proof.aj ℝ _ _ q47))
                      have q135 := @Cash.Proof.cLeaf ℝ q8 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q136 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                      have q137 := @Cash.Proof.right1 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q110 q52 Cash.Proof.z (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q135 q136
                      have q138 := @Cash.Proof.cLeaf ℝ q8 q98 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q139 := Cash.Proof.leaf ⟨0, 1, 0⟩ q98
                      have q140 := @Cash.Proof.both ℝ _ q52 q139 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q110) q109 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) Cash.Proof.z (Cash.Proof.leaf
                        ⟨0, 1, 0⟩ Cash.Proof.eps) q137 q138 q136
                      have q141 := @Cash.Proof.cLeaf ℝ q8 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q142 := @Cash.Proof.left1 ℝ _ q60 q90 q47 Cash.Proof.z q60 q141 (@Cash.Proof.azr ℝ q8 q60)
                      let q143 := Cash.Proof.leaf ⟨1, 0, 0⟩ q63
                      have q144 := Cash.Proof.left0 _ _ _ _ _ q142 (@Cash.Proof.aj ℝ q8 q60 q143)
                      have q145 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q60 q143)
                      have q151 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q28 q107 q111) q129 (@Cash.Proof.right0 ℝ _ _ q90 _ _ _ (@Cash.Proof.left0 ℝ _ q110 q109 _ _ _ (@Cash.Proof.ajs ℝ _ q110 _)
                        (@Cash.Proof.aj ℝ _ _ q109)) (@Cash.Proof.aj ℝ _ _ q90))
                      have q152 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q110 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) Cash.Proof.z q110 q73 (@Cash.Proof.azl ℝ q8 q110)
                      have q153 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q139 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q110) q109 q110 Cash.Proof.z q110 q152 q138 (@Cash.Proof.azr ℝ q8 q110)
                      have q154 := Cash.Proof.both _ _ _ _ _ _ _ q153 (@Cash.Proof.aj ℝ q8 q60 q90) (@Cash.Proof.aj ℝ q8 q110 q92)
                      have q157 := fun (q1 : ¬q4 ≤ q2 * q6) => have q101 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q100 (@Cash.Proof.negLE ℝ _ q4 _ q1) :); have q102 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
                        (Cash.Proof.hmul _ _ _ _ _ q28 q88 q93) q101 (@Cash.Proof.both ℝ _ q52 q92 _ _ _ _ _ (@Cash.Proof.aj ℝ _ q52 _) (@Cash.Proof.aj ℝ _ q92 _) (@Cash.Proof.aj ℝ _ _ _)) :);
                        have q146 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q102 q134 (Cash.Proof.both _ _ _ _ _ _ _ q140 q144 q145) :); have q148 := (fun (q83 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node
                        (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q77)) => have q147 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q83 q146 (@Cash.Proof.both ℝ _ _ q77 _ _ _ _ _ q57 (@Cash.Proof.both ℝ _ q45 q66 q60 q143 _ _ _
                        (@Cash.Proof.cLeaf ℝ _ q44 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q63 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q147 :) :);
                        have q149 := (Or.resolve_right (Or.imp q71 q81 (And.right q82)) q148 :); have q150 := (Cash.Proof.hadd _ _ _ _ _ q149 q101 (@Cash.Proof.both ℝ _ _ _ q139 q143 _ q60 _ (@Cash.Proof.aj ℝ _ _ q139)
                        (@Cash.Proof.left1 ℝ _ q60 q66 q143 _ q60 (@Cash.Proof.cLeaf ℝ _ q63 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ q8 q60)) (@Cash.Proof.aj ℝ _ _ q60)) :);
                        have q155 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q150 q151 q154 :); have q156 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q54 q155
                        (@Cash.Proof.both ℝ _ q52 _ q110 q92 _ _ _ q135 (@Cash.Proof.both ℝ _ q45 q47 q60 q90 _ _ _ (@Cash.Proof.cLeaf ℝ _ q44 _ _ (@Eq.refl Bool true)) q120 (@Cash.Proof.azl ℝ q8 Cash.Proof.z))
                        (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q156 :)
                      exact Classical.byContradiction q157)
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 := (rexp i)⁻¹
                      let q3 := q2 * A.b - OfScientific.ofScientific 15 true 1
                      let q4 := |q3|
                      have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q6 := rexp (-2 * i)
                      let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      have q10 := fun (q7 : 0 < (rexp i)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)
                        (@Cash.Proof.normAtom ℝ _ q2)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q7
                      let q12 := Cash.Proof.pre (rexp i) 1 Cash.Proof.eps
                      have q13 := @Cash.Proof.cLeaf ℝ q8 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (rexp i)) q13
                      let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                      have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q14 (@Cash.Proof.azl ℝ q8 q15)
                      have q18 := fun (q11 : rexp i ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 q11
                      have q19 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 (rexp i)))
                      have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                      have q22 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)
                      have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (rexp i)) q21 q22
                      have q24 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23 (exp_pos i)
                      have q25 := @Cash.Proof.cLeaf ℝ q8 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q27 := fun (q20 : Cash.Proof.Holds Cash.Proof.Kind.ge q15) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q20 q24 q25)
                      have q28 := Or.resolve_right (Or.imp q10 q18 (And.left q19)) q27
                      have q29 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                      have q30 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q8 10)
                      have q31 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                      have q32 := Cash.Proof.mLeaf _ _ _ (⟨15, 0, 0⟩) (⟨1, 0, 9⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                      have q33 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 15) (Cash.Proof.invConst _ _ _ q30 q31) q32
                      have q34 := Eq.trans (@Cash.Rules.div_rule ℝ q8 (Nat.cast 15) (10 ^ 1)) q33
                      have q35 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 1⟩) (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsL ℝ q8 q12) rfl
                      have q36 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q8 15 1) q34) (@Cash.Proof.normAtom ℝ q8 (rexp i)) q35
                      have q37 := @Cash.Proof.cLeaf ℝ q8 q12 (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
                      let q38 := Cash.Proof.pre A.b 1 Cash.Proof.eps
                      let q39 := Cash.Proof.leaf ⟨0, 3, 1⟩ q12
                      have q40 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q38) q39
                      have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 A.b) (Cash.Proof.normNeg _ _ _ q36 q37) q40
                      have q42 := @Cash.Proof.cLeaf ℝ q8 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q43 := @Cash.Proof.cLeaf ℝ q8 q12 (⟨0, 3, 1⟩) (⟨3, 0, 1⟩) rfl
                      have q44 := Cash.Proof.both _ _ _ _ _ _ _ q42 q43 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                      let q45 := A.b - OfScientific.ofScientific 15 true 1 * rexp i
                      let q46 := |q45|
                      let q47 := Cash.Proof.pre q46 1 Cash.Proof.eps
                      let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ q47
                      have q49 := @Cash.Proof.ajs ℝ q8 q48 (Cash.Proof.leaf ⟨3, 0, 1⟩ q12)
                      have q50 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q38) (Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 1⟩ q12) q48)
                      have q51 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q46) (Cash.Proof.normNeg _ _ _ q41 q44) (Cash.Proof.right1 _ _ _ _ _ q49 q50)
                      have q52 := @And.right (0 ≤ |q45|) (q45 ≤ |q45| ∧ -q45 ≤ |q45| ∧ (|q45| = q45 ∨ |q45| = -q45)) (@Cash.Rules.abs_rule ℝ q8 q45)
                      have q53 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q51 (And.left q52)
                      let q54 := Cash.Proof.pre q2 1 Cash.Proof.eps
                      have q55 := Cash.Proof.preR (rexp i) _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q54)
                      have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) (⟨3, 0, 1⟩) q55 rfl
                      have q57 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q47 q47 1 (@Cash.Proof.epsL ℝ q8 q47)
                      have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 (@Eq.refl Bool true)
                      let q59 := Cash.Proof.pre (rexp i) 1 q54
                      let q60 := Cash.Proof.leaf ⟨3, 0, 1⟩ q59
                      let q61 := Cash.Proof.pre q2 1 q47
                      let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ q61
                      have q63 := Cash.Proof.mulR _ _ _ _ _ _ q56 q58 (@Cash.Proof.ajs ℝ q8 q60 q62)
                      have q64 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q38)
                      have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q64 rfl
                      let q66 := Cash.Proof.pre q2 1 q38
                      let q67 := Cash.Proof.leaf ⟨0, 1, 0⟩ q66
                      have q68 := @Cash.Proof.aj ℝ q8 q67 (Cash.Proof.node q62 q60)
                      have q69 := Cash.Proof.hmul _ _ _ _ _ q28 q53 (Cash.Proof.mulR _ _ _ _ _ _ q65 q63 q68)
                      let q70 := Cash.Proof.pre q6 1 Cash.Proof.eps
                      have q71 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q70)
                      have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 (@Eq.refl Bool true)
                      have q73 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) (@Cash.Proof.normAtom ℝ q8 q6) q72
                      let q74 := Cash.Proof.pre q2 1 q70
                      have q75 := @Cash.Proof.cLeaf ℝ q8 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q76 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q4) (Cash.Proof.normNeg _ _ _ q73 q75) (@Cash.Proof.ajs ℝ _ _ _)
                      have q78 := @Cash.Proof.cLeaf ℝ q8 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q79 := @Cash.Proof.normNeg ℝ _ q46 q48 (Cash.Proof.leaf ⟨0, 1, 0⟩ q47) (@Cash.Proof.normAtom ℝ q8 q46) q78
                      have q80 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q70) (Cash.Proof.leaf ⟨0, 1, 0⟩ q47)
                      have q81 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) q79 q80
                      have q82 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q81 hb
                      have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q57 rfl
                      let q84 := Cash.Proof.leaf ⟨1, 0, 0⟩ q74
                      let q85 := Cash.Proof.leaf ⟨0, 1, 0⟩ q61
                      have q86 := Cash.Proof.mulR _ _ _ _ _ _ q72 q83 (@Cash.Proof.aj ℝ q8 q84 q85)
                      let q88 := |q3|
                      have q89 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
                      have q90 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q8 15 1) q34) q89
                      have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
                      let q92 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
                      have q93 := @Cash.Proof.normMul ℝ _ q2 A.b (Cash.Proof.leaf ⟨1, 0, 0⟩ q54) (Cash.Proof.leaf ⟨1, 0, 0⟩ q38) q92 (@Cash.Proof.normAtom ℝ q8 q2) (@Cash.Proof.normAtom ℝ q8 A.b) q91
                      have q94 := @Cash.Proof.ajs ℝ q8 q92 (Cash.Proof.leaf ⟨0, 3, 1⟩ Cash.Proof.eps)
                      let q95 := Cash.Proof.pre q4 1 Cash.Proof.eps
                      have q96 := @Cash.Proof.cLeaf ℝ q8 q95 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q97 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q4) q96
                      let q98 := Cash.Proof.leaf ⟨0, 1, 0⟩ q95
                      have q99 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 3, 1⟩ Cash.Proof.eps) (Cash.Proof.node q92 q98)
                      have q100 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q92 q98) q99
                      have q101 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q93 q90 q94) q97 q100
                      have q103 := fun (q87 : q88 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q101 q87
                      have q105 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 3, 1⟩) (⟨3, 0, 1⟩) rfl
                      have q106 := @Cash.Proof.cLeaf ℝ q8 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q107 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 3, 1⟩ Cash.Proof.eps) q92 (Cash.Proof.leaf ⟨3, 0, 1⟩ Cash.Proof.eps) q67 Cash.Proof.z Cash.Proof.z Cash.Proof.z q105 q106 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                      have q108 := @Cash.Proof.normNeg ℝ _ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 3, 1⟩ Cash.Proof.eps) q92) (Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 1⟩ Cash.Proof.eps) q67) (Cash.Proof.normSub _ _ _ _ _ q93 q90 q94) q107
                      let q109 := Cash.Proof.node q67 q98
                      have q110 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨3, 0, 1⟩ Cash.Proof.eps) q109
                      have q111 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q67 q98) q110
                      have q113 := fun (q104 : q88 = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q108 q97 q111) q104
                      have q114 := And.right (And.right (@Cash.Rules.abs_rule ℝ q8 q3))
                      have q116 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 2⟩) (⟨0, 2, 2⟩) (@Cash.Proof.epsR ℝ q8 q74) (@Eq.refl Bool true)
                      have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 2⟩) (⟨2, 0, 2⟩) (@Cash.Proof.epsR ℝ q8 q95) (@Eq.refl Bool true)
                      have q118 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 2, 2⟩ q74) (Cash.Proof.leaf ⟨2, 0, 2⟩ q95)
                      have q120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 2⟩) (⟨2, 0, 2⟩) (@Cash.Proof.epsR ℝ q8 q74) rfl
                      have q121 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 2⟩) (⟨0, 2, 2⟩) (@Cash.Proof.epsR ℝ q8 q61) (@Eq.refl Bool true)
                      have q122 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨2, 0, 2⟩ q74) (Cash.Proof.leaf ⟨0, 2, 2⟩ q61)
                      have q123 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q28 q82 q86) (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 2⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q120 q121 q122)
                      have q124 := @Cash.Proof.cLeaf ℝ q8 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q125 := Cash.Proof.both _ _ _ _ _ _ _ q124 q37 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                      have q126 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q41 q44) q125
                      have q127 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q38) (Cash.Proof.node q39 q48)
                      have q128 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q48 q39) q127
                      have q129 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q46) q126 q128
                      have q130 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q129 (And.left (And.right q52))
                      have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3, 1⟩) (⟨0, 3, 1⟩) q55 rfl
                      let q132 := Cash.Proof.leaf ⟨0, 3, 1⟩ q59
                      have q133 := Cash.Proof.mulR _ _ _ _ _ _ q131 q58 (@Cash.Proof.ajs ℝ q8 q132 q62)
                      have q134 := @Cash.Proof.aj ℝ q8 q92 (Cash.Proof.node q62 q132)
                      have q135 := Cash.Proof.hmul _ _ _ _ _ q28 q130 (Cash.Proof.mulR _ _ _ _ _ _ q91 q133 q134)
                      have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 2⟩) (⟨2, 0, 2⟩) (@Cash.Proof.epsR ℝ q8 q66) (@Eq.refl Bool true)
                      have q137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 2⟩) (⟨2, 0, 2⟩) (@Cash.Proof.epsR ℝ q8 q61) rfl
                      have q138 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 1⟩) (⟨2, 0, 2⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q59) (@Eq.refl Bool true)
                      let q139 := Cash.Proof.leaf ⟨2, 0, 2⟩ q61
                      let q140 := Cash.Proof.leaf ⟨0, 1, 0⟩ q59
                      have q141 := Cash.Proof.mulL _ _ _ _ _ _ q137 q138 (@Cash.Proof.aj ℝ q8 q139 q140)
                      let q142 := Cash.Proof.leaf ⟨2, 0, 2⟩ q66
                      have q143 := @Cash.Proof.aj ℝ q8 q142 (Cash.Proof.node q139 q140)
                      have q144 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q135 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 2⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q136 q141 q143)
                      have q147 := fun (q145 : rexp i = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q16 q145
                      have q149 := Cash.Proof.preL (rexp i) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q54)
                      have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q149 rfl
                      have q151 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (rexp i)) (@Cash.Proof.normAtom ℝ q8 (rexp i)) (@Cash.Proof.normAtom ℝ q8 q2)
                      have q152 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (rexp i)) q151 q150
                      have q153 := @Cash.Proof.cLeaf ℝ q8 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q154 := @Cash.Proof.normNeg ℝ _ (rexp i * (rexp i)⁻¹) (Cash.Proof.leaf ⟨1, 0, 0⟩ q59) q140 q152 q153
                      have q155 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q140
                      have q156 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) q154 q155
                      have q158 := fun (q148 : rexp i * (rexp i)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q156 q148
                      have q161 := fun (q159 : Cash.Proof.Holds Cash.Proof.Kind.eq q15) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q159 q24 q25)
                      have q162 := Or.resolve_left (Or.imp q147 q158 (And.right (And.right q19))) q161
                      have q163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                      have q164 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q59) rfl
                      have q165 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q59)
                      have q166 := Cash.Proof.heqMul _ _ _ q162 (Cash.Proof.mulL _ _ _ _ _ _ q163 q164 q165)
                      have q167 := @Cash.Proof.cLeaf ℝ q8 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q168 := @Cash.Proof.left1 ℝ _ q139 q140 (Cash.Proof.leaf ⟨1, 0, 0⟩ q59) Cash.Proof.z q139 q167 (@Cash.Proof.azr ℝ q8 q139)
                      have q169 := Cash.Proof.left1 _ _ _ _ _ q168 (@Cash.Proof.aj ℝ q8 q142 q139)
                      have q170 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q142 q139)
                      have q171 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q144 q166 (Cash.Proof.right1 _ _ _ _ _ q169 q170)
                      have q172 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q123 q171 (@Cash.Proof.both ℝ _ _ _ _ _ _ q142 _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.right1 ℝ _ q142 q139 _ _ q142
                        (@Cash.Proof.cLeaf ℝ _ q61 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q142)) (@Cash.Proof.aj ℝ _ _ q142))
                      have q174 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                      have q175 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 2⟩) (⟨3, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q66) rfl
                      have q176 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 2⟩) (⟨3, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q95) rfl
                      let q177 := Cash.Proof.leaf ⟨1, 0, 0⟩ q95
                      have q178 := Cash.Proof.mulL _ _ _ _ _ _ q175 q176 (@Cash.Proof.aj ℝ q8 q92 q177)
                      have q179 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 3, 1⟩ Cash.Proof.eps) (Cash.Proof.node q92 q177)
                      have q184 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                      have q185 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) (@Cash.Proof.epsR ℝ q8 q59) rfl
                      have q186 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨3, 0, 1⟩ Cash.Proof.eps) q132
                      have q187 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q140 (Cash.Proof.leaf ⟨3, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨3, 0, 1⟩ Cash.Proof.eps) q132 (Cash.Proof.node (Cash.Proof.leaf
                        ⟨3, 0, 1⟩ Cash.Proof.eps) q132) q184 q185 q186
                      let q188 := Cash.Proof.node q92 q132
                      have q189 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q92 q132) (@Cash.Proof.aj ℝ q8 q188 q98)
                      have q190 := Cash.Proof.both _ _ _ _ _ _ _ q105 q189 (@Cash.Proof.azl ℝ q8 (Cash.Proof.node q188 q98))
                      let q192 := Cash.Proof.node q85 q132
                      have q193 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q85 q132) (@Cash.Proof.aj ℝ q8 q92 q192)
                      let q194 := Cash.Proof.node q92 q192
                      have q195 := Cash.Proof.right0 _ _ _ _ _ q193 (@Cash.Proof.aj ℝ q8 q194 q98)
                      have q196 := @Cash.Proof.aj ℝ q8 q84 (Cash.Proof.node q194 q98)
                      have q200 := fun (q1 : ¬q4 ≤ q2 * q6) => have q77 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q76 (@Cash.Proof.negLE ℝ _ q4 _ q1) :); have q119 := (Cash.Proof.hmul _ _ _ _ _ q77 (@Cash.Proof.hpos ℝ q8
                        (⟨2, 0, 2⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q116 q117 q118) :); have q173 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q119 q172 (@Cash.Proof.both ℝ _ _ _ _ q142 _ _ _
                        (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q74 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.ajs ℝ _ _ q142) (@Cash.Proof.aj ℝ _ _ _)) :);
                        have q180 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q173 (@Cash.Proof.hpos ℝ q8 (⟨3, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q174 q178 q179) :); have q182 := (fun (q115 : Cash.Proof.Holds Cash.Proof.Kind.eq
                        (Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 1⟩ Cash.Proof.eps) q109)) => have q181 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q115 q180 (@Cash.Proof.both ℝ _ _ q109 _ _ _ _ _ q89
                        (@Cash.Proof.both ℝ _ q67 q98 q92 q177 _ _ _ (@Cash.Proof.cLeaf ℝ _ q66 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q95 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z))
                        (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q181 :) :); have q183 := (Or.resolve_right (Or.imp q103 q113 (And.right q114)) q182 :); have q191 := (Cash.Proof.hadd _ _ _ _ _ q183
                        (Cash.Proof.heqMul _ _ _ q162 q187) q190 :); have q197 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ (Cash.Proof.hmul _ _ _ _ _ q28 q82 q86) q191 (Cash.Proof.left1 _ _ _ _ _ q195 q196) :);
                        have q198 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q77 q197 (@Cash.Proof.both ℝ _ _ q177 q84 _ _ q194 q194 (@Cash.Proof.cLeaf ℝ _ q74 _ _ (@Eq.refl Bool true)) (@Cash.Proof.right1 ℝ _ q194 q98 q177 _ q194 q96
                        (@Cash.Proof.azr ℝ _ q194)) (@Cash.Proof.azl ℝ _ q194)) :); have q199 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q69 q198 (@Cash.Proof.both ℝ _ q67 _ q92 q192 _ _ _ (@Cash.Proof.cLeaf ℝ _ q66 _ _
                        (@Eq.refl Bool true)) (@Cash.Proof.both ℝ _ q62 q60 q85 q132 _ _ _ (@Cash.Proof.cLeaf ℝ _ q61 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q59 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z))
                        (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q199 :)
                      exact Classical.byContradiction q200))

lemma short_exp {i : ℝ} (h : 2 ≤ i) : exp (-3*i) ≤ 1/7 := by
  rw [neg_mul,exp_neg]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let q3 := rexp (3 * i)
   let q4 := q3⁻¹
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 5)
   let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) (⟨7, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q8 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨7, 0, 0⟩) rfl) q7
   have q9 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 2) q9
   let q11 := Cash.Proof.pre i 1 Cash.Proof.eps
   have q12 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
   have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 i) q10 q12
   have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 h
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨3, 0, 0⟩) (⟨0, 6, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q11) rfl
   let q17 := Cash.Proof.leaf ⟨3, 0, 0⟩ q11
   have q18 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 6, 0⟩ Cash.Proof.eps) q17
   have q19 := Cash.Proof.hmul _ _ _ _ _ q14 (@Cash.Proof.hpos ℝ q6 (⟨3, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q15 q16 q18)
   have q20 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨7, 0, 0⟩) (⟨0, 6, 0⟩) (⟨1, 0, 0⟩) rfl
   have q21 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q17
   have q22 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q8 q19 (Cash.Proof.right0 _ _ _ _ _ q20 q21)
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q11) rfl
   have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 3) (@Cash.Proof.normAtom ℝ q6 i) q23
   have q25 := @Cash.Proof.ajs ℝ q6 q17 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q26 := Cash.Proof.normAdd _ _ _ _ _ q24 (@Cash.Proof.normOne ℝ q6) q25
   have q27 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := @Cash.Proof.cLeaf ℝ q6 q11 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
   have q29 := Cash.Proof.both _ _ _ _ _ _ _ q27 q28 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (Cash.Proof.normNeg _ _ _ q26 q29) (@Cash.Proof.ajs ℝ _ _ _)
   have q31 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q30 (add_one_le_exp (3 * i))
   have q32 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q22 q31 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q29 (@Cash.Proof.azl ℝ _ _))
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 6⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q34 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 7) q33
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 6⟩) (⟨1, 0, 6⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q36 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) q34 q35
   have q37 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 6⟩) (⟨0, 1, 6⟩) rfl
   have q38 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 1 7) q36) q37
   have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q38 (@Cash.Proof.ajs ℝ _ _ _)
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 6⟩) (⟨7, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   let q42 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) (⟨7, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q42) (@Eq.refl Bool true)
   have q44 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨7, 0, 0⟩ q42)
   let q46 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q46) rfl
   have q48 := @Cash.Proof.preL ℝ _ q3 Cash.Proof.eps q42 q42 1 (@Cash.Proof.epsL ℝ q6 q42)
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) (⟨7, 0, 0⟩) q48 (@Eq.refl Bool true)
   let q50 := Cash.Proof.leaf ⟨0, 1, 0⟩ q46
   let q51 := Cash.Proof.pre q3 1 q42
   have q52 := @Cash.Proof.ajs ℝ q6 q50 (Cash.Proof.leaf ⟨7, 0, 0⟩ q51)
   have q55 := @Cash.Proof.cLeaf ℝ q6 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q56 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q55
   have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q56 (@Cash.Proof.azl ℝ q6 q50)
   have q59 := fun (q54 : q3 = 0) => @Cash.Proof.certify ℝ _ Cash.Proof.Kind.eq q3 0 q50 q57 q54
   have q61 := @Cash.Proof.cLeaf ℝ q6 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
   have q63 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ q6 q4)
   have q64 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q63 q62
   have q65 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q51)
   have q66 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (Cash.Proof.normNeg _ _ _ q64 q61) q65
   have q68 := fun (q60 : q3 * q3⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q66 q60
   have q69 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q3))
   have q72 := fun (q70 : Cash.Proof.Holds Cash.Proof.Kind.eq q50) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q50 _ _ q70 q32 (@Cash.Proof.cLeaf ℝ _ q46 _ _ (@Eq.refl Bool true)))
   have q73 := Or.resolve_left (Or.imp q59 q68 (And.right (And.right q69))) q72
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨7, 0, 0⟩) (⟨0, 7, 0⟩) (@Cash.Proof.epsR ℝ q6 q51) (@Eq.refl Bool true)
   let q75 := Cash.Proof.leaf ⟨0, 7, 0⟩ q51
   have q76 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps) q75
   have q77 := Cash.Proof.heqMul _ _ _ q73 (Cash.Proof.mulL _ _ _ _ _ _ q7 q74 q76)
   have q78 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨7, 0, 0⟩) (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) rfl
   have q79 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨6, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 3, 0⟩ q11)
   let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
   have q81 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨6, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 3, 0⟩ q11)) (Cash.Proof.node q75 q80)
   have q82 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q78 q79) (@Cash.Proof.aj ℝ q6 q75 q80) q81
   have q83 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q19 (Cash.Proof.hadd _ _ _ _ _ q77 q31 q82) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ q17 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
     (@Eq.refl Bool true)) q28 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ _))
   have q85 := fun (q1 : ¬q4 ≤ 1 / 7) => have q40 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q39 (Cash.Proof.negLE _ _ _ q1) :); have q45 := (Cash.Proof.hmul _ _ _ _ _ q40 (@Cash.Proof.hpos ℝ q6 (⟨7, 0, 0⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q41 q43 q44) :); have q53 := (Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q32 q45 (Cash.Proof.mulR _ _ _ _ _ _ q47 q49 q52) :);
     have q84 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q53 q83 (@Cash.Proof.both ℝ _ _ q50 q75 q80 _ _ _ (@Cash.Proof.cLeaf ℝ _ q51 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q46 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q84 :)
   exact Classical.byContradiction q85)

set_option maxHeartbeats 4000000 in
lemma Close.shelf {i : ℝ} (h : Close A i) (hi : 2 ≤ i) (hd : 10 ≤ D) :
    Shelf D A := by
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                      let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      have q4 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre D 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 D) q4
                      have q6 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps))
                      have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 10) q5 q6
                      have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                      have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 10) q9
                      have q11 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                      have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 D) q10 q11
                      have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 hd
                      have q14 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre D 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q15 := Cash.Proof.both _ _ _ _ _ _ _ q9 q14 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q17 := fun (q1 : ¬10 ≤ D) => have q8 := (@Cash.Proof.certify _ q3 Cash.Proof.Kind.gt _ _ _ q7 (Cash.Proof.negLE _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q8 q13 q15) :)
                      exact Classical.byContradiction q17)
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                      have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 10) q3
                      let q5 := Cash.Proof.pre D 1 Cash.Proof.eps
                      have q6 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                      have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q4 q6
                      have q8 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q7 hd
                      have q9 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                      have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (@Cash.Proof.epsR ℝ q2 q5) rfl
                      have q11 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 9⟩ q5)
                      have q12 := Cash.Proof.hmul _ _ _ _ _ q8 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 9⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q9 q10 q11)
                      have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 6⟩) (⟨6, 0, 6⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                      have q14 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨6, 0, 6⟩) rfl) q13
                      let q15 := Cash.Proof.pre A.a 1 Cash.Proof.eps
                      have q16 := @Cash.Proof.cLeaf ℝ q2 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 A.a) q16
                      let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D⁻¹ 1 Cash.Proof.eps)
                      let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
                      have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (D⁻¹)) q17 (@Cash.Proof.aj ℝ q2 q18 q19)
                      have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 5)
                      have q24 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 6⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                      have q25 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q2 7) q24
                      have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 6⟩) (⟨1, 0, 6⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                      have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q25 q26
                      have q28 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                      let q29 := Cash.Proof.pre (rexp (-3 * i)) 1 Cash.Proof.eps
                      have q30 := @Cash.Proof.cLeaf ℝ q2 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp (-3 * i))) q30
                      have q32 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 6⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q29)
                      have q33 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 1 7) q27) q31 q32
                      have q34 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q33 (short_exp hi)
                      have q35 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q36 := Cash.Proof.both _ _ _ _ _ _ _ q35 q16 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                      have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 A.a) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                        (@Cash.Proof.ajs ℝ _ _ _)) q36
                      have q38 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q39 := @Cash.Proof.cLeaf ℝ q2 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q40 := Cash.Proof.both _ _ _ _ _ _ _ q38 q39 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                      have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|A.a - 1|)) (Cash.Proof.normNeg _ _ _ q37 q40) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                      have q42 := And.right (And.right (@Cash.Rules.abs_rule ℝ q2 (A.a - 1)))
                      have q43 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q41 (And.left q42)
                      let q44 := Cash.Proof.pre |A.a - 1| 1 Cash.Proof.eps
                      have q45 := @Cash.Proof.cLeaf ℝ q2 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q46 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (|A.a - 1|)) q45
                      let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
                      let q48 := Cash.Proof.leaf ⟨0, 1, 0⟩ q44
                      have q49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp (-3 * i))) q46 (@Cash.Proof.ajs ℝ q2 q47 q48)
                      have q50 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q49 (And.left h)
                      let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
                      have q52 := @Cash.Proof.right0 ℝ _ q48 q47 (Cash.Proof.leaf ⟨1, 0, 0⟩ q44) Cash.Proof.z q47 q45 (@Cash.Proof.azl ℝ q2 q47)
                      have q53 := Cash.Proof.left1 _ _ _ _ _ q52 (@Cash.Proof.aj ℝ q2 q51 q47)
                      have q54 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q51 q47)
                      have q55 := Cash.Proof.hadd _ _ _ _ _ q43 q50 (Cash.Proof.left1 _ _ _ _ _ q53 q54)
                      have q56 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 6⟩) (⟨0, 1, 0⟩) (⟨0, 6, 6⟩) rfl
                      have q57 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 6, 6⟩ Cash.Proof.eps) q51
                      have q58 := @Cash.Proof.cLeaf ℝ q2 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q59 := @Cash.Proof.right1 ℝ _ q51 q47 (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) Cash.Proof.z q51 q58 (@Cash.Proof.azr ℝ q2 q51)
                      have q60 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q34 q55 (Cash.Proof.both _ _ _ _ _ _ _ q56 q59 q57)
                      have q62 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre D⁻¹ 1 Cash.Proof.eps)
                      have q63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q62 rfl
                      have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (Cash.Proof.preL D _ _ _ 1 q62) rfl
                      have q65 := Cash.Proof.mulL _ _ _ _ _ _ q63 q64 (@Cash.Proof.aj ℝ _ _ _)
                      have q68 := @Cash.Proof.cLeaf ℝ q2 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q69 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q68
                      have q70 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                      have q71 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q69 q70
                      have q73 := fun (q67 : D = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q71 q67
                      let q75 := Cash.Proof.pre D 1 (Cash.Proof.pre D⁻¹ 1 Cash.Proof.eps)
                      have q76 := @Cash.Proof.cLeaf ℝ q2 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q77 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ D _ _ q18 _ (@Cash.Proof.normAtom ℝ q2 D) (@Cash.Proof.invOther ℝ _ D D _ q18 (@Cash.Proof.normAtom ℝ q2 D) (@Cash.Proof.normAtom ℝ q2 D)
                        (@Cash.Proof.normAtom ℝ q2 (D⁻¹))) (@Cash.Proof.mLeaf ℝ _ q5 _ _ _ _ _ (Cash.Proof.preL D _ _ _ 1 q62) rfl)) q76
                      have q78 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q75)
                      have q79 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q77 q78
                      have q81 := fun (q74 : D * D⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q79 q74
                      have q82 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 D))
                      have q84 := @Cash.Proof.cLeaf ℝ q2 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                      have q86 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨10, 0, 0⟩) rfl) q85
                      have q87 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                      have q88 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q86 q8 (Cash.Proof.right0 _ _ _ _ _ q3 q87)
                      have q90 := fun (q83 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)) => have q89 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q83 q88 q84 :); (Cash.Proof.hfalse q89 :)
                      have q91 := Or.resolve_left (Or.imp q73 q81 (And.right (And.right q82))) q90
                      have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                      have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q2 q75) rfl
                      have q94 := Cash.Proof.mulL _ _ _ _ _ _ q92 q93 (@Cash.Proof.aj ℝ _ _ _)
                      have q95 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q91 q94) q50 (@Cash.Proof.aj ℝ _ _ _)
                      have q96 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨53, 0, 69⟩) (⟨1, 0, 9⟩) (⟨6, 0, 6⟩) rfl
                      have q97 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨6, 0, 6⟩ Cash.Proof.eps) q18
                      let q98 := Cash.Proof.node (Cash.Proof.leaf ⟨6, 0, 6⟩ Cash.Proof.eps) q18
                      let q99 := Cash.Proof.leaf ⟨0, 1, 9⟩ q75
                      have q100 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q96 q97) (@Cash.Proof.aj ℝ q2 q98 q99)
                      let q101 := Cash.Proof.node q48 q47
                      have q102 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q98 q99) (Cash.Proof.node q19 q101)
                      have q103 := Cash.Proof.both _ _ _ _ _ _ _ q100 (@Cash.Proof.aj ℝ q2 q19 q101) q102
                      have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨53, 0, 69⟩) (⟨53, 0, 69⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                      have q105 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨53, 0, 69⟩) rfl) q104
                      have q108 := Cash.Proof.hadd _ _ _ _ _ q34 q43 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q56 (@Cash.Proof.right1 ℝ _ q51 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ q51 _)) (@Cash.Proof.aj ℝ _ _ _))
                      have q109 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨6, 0, 6⟩) (⟨0, 6, 6⟩) rfl
                      have q110 := Cash.Proof.left0 _ _ _ _ _ q109 (@Cash.Proof.azl ℝ q2 q18)
                      have q111 := @Cash.Proof.left0 ℝ _ q98 q99 (Cash.Proof.leaf ⟨0, 6, 6⟩ Cash.Proof.eps) q18 (Cash.Proof.node q18 q99) q110 (@Cash.Proof.aj ℝ q2 q18 q99)
                      have q112 := @Cash.Proof.cLeaf ℝ q2 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q113 := Cash.Proof.both _ _ _ _ _ _ _ q112 q30 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                      have q114 := Cash.Proof.both _ _ _ _ _ _ _ q39 q113 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                      have q115 := Cash.Proof.both _ _ _ _ _ _ _ q111 q114 (@Cash.Proof.azr ℝ q2 (Cash.Proof.node q18 q99))
                      have q118 := fun (q1 : ¬D⁻¹ ≤ A.a) => have q21 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20 (Cash.Proof.negLE _ _ _ q1) :); have q22 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q14 q21
                        (@Cash.Proof.right0 ℝ _ q18 q19 _ _ _ (@Cash.Proof.aj ℝ _ _ q18) (@Cash.Proof.aj ℝ _ _ q19)) :); have q61 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q22 q60
                        (@Cash.Proof.both ℝ _ _ q19 _ q51 q18 _ q18 (@Cash.Proof.left0 ℝ _ _ q18 _ _ q18 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ q18)) q39 (@Cash.Proof.azr ℝ _ q18)) :);
                        have q66 := (Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q12 q61 q65 :); have q106 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q105 q21 (@Cash.Proof.right0 ℝ _ q18 q19 _ _ _
                        (@Cash.Proof.aj ℝ _ _ q18) (@Cash.Proof.aj ℝ _ _ q19)) :); have q107 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q106 q95 q103 :);
                        have q116 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q107 q108 q115 :); have q117 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q66 q116 (@Cash.Proof.both ℝ _ _ _ q18 q99 _ _ _
                        (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q75 _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q117 :)
                      exact Classical.byContradiction q118)
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                      let q4 := rexp (-3 * i)
                      let q5 := A.b - OfScientific.ofScientific 15 true 1
                      let q6 := Cash.Proof.pre |q5| 1 Cash.Proof.eps
                      have q7 := @Cash.Proof.cLeaf ℝ q2 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (|q5|)) q7
                      let q9 := Cash.Proof.pre q4 1 Cash.Proof.eps
                      let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                      have q11 := @Cash.Proof.aj ℝ q2 q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                      have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q4) q8 q11
                      have q13 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q12 (And.right h)
                      have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨117, 0, 13⟩) (⟨117, 0, 13⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                      have q15 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨117, 0, 13⟩) rfl) q14
                      have q16 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre D 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q16
                      let q18 := Cash.Proof.pre A.b 1 Cash.Proof.eps
                      have q19 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps))
                      have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 A.b) q17 q19
                      have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 5)
                      have q24 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 6⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                      have q25 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q2 7) q24
                      have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 6⟩) (⟨1, 0, 6⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                      have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q25 q26
                      have q28 := @Cash.Proof.cLeaf ℝ q2 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q29 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                      have q30 := @Cash.Proof.normNeg ℝ _ q4 q10 q29 (@Cash.Proof.normAtom ℝ q2 q4) q28
                      have q31 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 6⟩ Cash.Proof.eps) q29
                      have q32 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 1 7) q27) q30 q31
                      have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 (short_exp hi)
                      have q34 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                      have q35 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 10) q34
                      let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps)
                      have q37 := @Cash.Proof.ajs ℝ q2 q36 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                      have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q35 q37
                      have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q38 hd
                      have q40 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                      have q41 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q2 10)
                      have q42 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                      have q43 := Cash.Proof.mLeaf _ _ _ (⟨15, 0, 0⟩) (⟨1, 0, 9⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                      have q44 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 15) (Cash.Proof.invConst _ _ _ q41 q42) q43
                      have q45 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (Nat.cast 15) (10 ^ 1)) q44
                      have q46 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
                      have q47 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q2 15 1) q45) q46
                      have q48 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) (Cash.Proof.leaf ⟨0, 3, 1⟩ Cash.Proof.eps)
                      have q49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 A.b) q47 q48
                      have q50 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 3, 1⟩) (⟨3, 0, 1⟩) rfl
                      have q51 := @Cash.Proof.cLeaf ℝ q2 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q52 := Cash.Proof.both _ _ _ _ _ _ _ q50 q51 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                      have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|q5|)) (Cash.Proof.normNeg _ _ _ q49 q52) (@Cash.Proof.ajs ℝ _ _ _)
                      let q54 := |q5|
                      have q55 := @And.right (0 ≤ q54) (q5 ≤ q54 ∧ -q5 ≤ q54 ∧ (q54 = q5 ∨ q54 = -q5)) (@Cash.Rules.abs_rule ℝ q2 q5)
                      have q56 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q53 (And.left q55)
                      have q57 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨0, 10, 0⟩) (⟨3, 0, 1⟩) (⟨0, 17, 1⟩) rfl
                      let q58 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
                      have q59 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 17, 1⟩ Cash.Proof.eps) q58
                      let q60 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                      have q61 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 17, 1⟩ Cash.Proof.eps) q58) (Cash.Proof.node q36 q60)
                      have q62 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q57 q59) (@Cash.Proof.aj ℝ q2 q36 q60) q61
                      have q63 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 6⟩) (⟨0, 17, 1⟩) (⟨0, 117, 13⟩) rfl
                      have q64 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 117, 13⟩ Cash.Proof.eps) q58
                      let q65 := Cash.Proof.node q29 q60
                      have q66 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q29 q60) (@Cash.Proof.aj ℝ q2 q36 q65)
                      have q67 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 117, 13⟩ Cash.Proof.eps) q58) (Cash.Proof.node q36 q65)
                      have q68 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q63 q64) q66 q67
                      have q69 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q33 (Cash.Proof.hadd _ _ _ _ _ q39 q56 q62) q68
                      have q72 := fun (q1 : ¬A.b ≤ D) => have q21 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20 (Cash.Proof.negLE _ _ _ q1) :); have q22 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q15 q21
                        (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have q70 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q22 q69 (@Cash.Proof.both ℝ _ _ _ _ _ _ q65 q65
                        (@Cash.Proof.both ℝ _ _ _ _ q58 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q51 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.right0 ℝ _ q36 q65 _ _ q65 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ q65))
                        (@Cash.Proof.azl ℝ _ q65)) :); have q71 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q70 (@Cash.Proof.both ℝ _ q10 _ q29 q60 _ _ _ q28 (@Cash.Proof.cLeaf ℝ _ q6 _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :);
                        (Cash.Proof.hfalse q71 :)
                      exact Classical.byContradiction q72)
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                      let q4 := rexp (-3 * i)
                      let q5 := Cash.Proof.pre |A.a - 1| 1 Cash.Proof.eps
                      have q6 := @Cash.Proof.cLeaf ℝ q2 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (|A.a - 1|)) q6
                      let q8 := Cash.Proof.pre q4 1 Cash.Proof.eps
                      let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                      have q10 := @Cash.Proof.aj ℝ q2 q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                      have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q4) q7 q10
                      have q12 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q11 (And.left h)
                      have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 34⟩) (⟨4, 0, 34⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                      have q14 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨4, 0, 34⟩) rfl) q13
                      have q15 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                      have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 10) q15
                      let q17 := Cash.Proof.pre D 1 Cash.Proof.eps
                      have q18 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                      have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q16 q18
                      have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 hd
                      have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                      have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (@Cash.Proof.epsR ℝ q2 q17) rfl
                      have q23 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 9⟩ q17)
                      have q24 := Cash.Proof.hmul _ _ _ _ _ q20 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 9⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q21 q22 q23)
                      have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 13⟩) (⟨3, 0, 13⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                      have q26 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨3, 0, 13⟩) rfl) q25
                      let q27 := A.b - OfScientific.ofScientific 15 true 1
                      let q28 := Cash.Proof.pre |q27| 1 Cash.Proof.eps
                      have q29 := @Cash.Proof.cLeaf ℝ q2 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (|q27|)) q29
                      let q31 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
                      have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q4) q30 (@Cash.Proof.aj ℝ q2 q9 q31)
                      have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 (And.right h)
                      let q34 := Cash.Proof.pre A.a 1 Cash.Proof.eps
                      have q35 := @Cash.Proof.cLeaf ℝ q2 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q36 := Cash.Proof.pre A.b 1 Cash.Proof.eps
                      have q37 := @Cash.Proof.cLeaf ℝ q2 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q38 := Cash.Proof.both _ _ _ _ _ _ _ q35 q37 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                      have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                        (@Cash.Proof.ajs ℝ _ _ _)) q38
                      have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (D⁻¹)) q39 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                      have q44 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                      have q45 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q2 10)
                      have q46 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                      have q47 := Cash.Proof.mLeaf _ _ _ (⟨15, 0, 0⟩) (⟨1, 0, 9⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                      have q48 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 15) (Cash.Proof.invConst _ _ _ q45 q46) q47
                      have q49 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (Nat.cast 15) (10 ^ 1)) q48
                      have q50 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
                      have q51 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q2 15 1) q49) q50
                      let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
                      have q53 := @Cash.Proof.ajs ℝ q2 q52 (Cash.Proof.leaf ⟨0, 3, 1⟩ Cash.Proof.eps)
                      have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 A.b) q51 q53
                      have q55 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 3, 1⟩) (⟨3, 0, 1⟩) rfl
                      have q56 := Cash.Proof.both _ _ _ _ _ _ _ q55 q37 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                      have q57 := @Cash.Proof.cLeaf ℝ q2 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q58 := Cash.Proof.both _ _ _ _ _ _ _ q50 q57 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                      have q59 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q54 q56) q58
                      have q60 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|q27|)) q59 (@Cash.Proof.right1 ℝ _ _ q52 _ _ _ (@Cash.Proof.aj ℝ _ _ q52) (@Cash.Proof.aj ℝ _ _ _))
                      let q61 := |q27|
                      have q62 := @And.right (0 ≤ q61) (q27 ≤ q61 ∧ -q27 ≤ q61 ∧ (q61 = q27 ∨ q61 = -q27)) (@Cash.Rules.abs_rule ℝ q2 q27)
                      have q63 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q60 (And.left (And.right q62))
                      have q64 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 5)
                      have q65 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 6⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                      have q66 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q2 7) q65
                      have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 6⟩) (⟨1, 0, 6⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                      have q68 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q66 q67
                      have q69 := @Cash.Proof.cLeaf ℝ q2 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q70 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                      have q71 := @Cash.Proof.normNeg ℝ _ q4 q9 q70 (@Cash.Proof.normAtom ℝ q2 q4) q69
                      have q72 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 6⟩ Cash.Proof.eps) q70
                      have q73 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 1 7) q68) q71 q72
                      have q74 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q73 (short_exp hi)
                      have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 6⟩) (⟨2, 0, 0⟩) (⟨2, 0, 6⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                      have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q8) (@Eq.refl Bool true)
                      let q77 := Cash.Proof.leaf ⟨0, 2, 0⟩ q8
                      have q78 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨2, 0, 6⟩ Cash.Proof.eps) q77
                      have q79 := Cash.Proof.hmul _ _ _ _ _ q74 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q75 q76 q78)
                      have q80 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q81 := @Cash.Proof.cLeaf ℝ q2 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q82 := Cash.Proof.both _ _ _ _ _ _ _ q80 q81 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                      have q83 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q84 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q83
                      let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
                      have q86 := @Cash.Proof.ajs ℝ q2 q85 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                      have q87 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 A.a) q84 q86
                      have q88 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|A.a - 1|)) (Cash.Proof.normNeg _ _ _ q87 q82) (@Cash.Proof.ajs ℝ _ _ _)
                      have q89 := And.left (And.right (@Cash.Rules.abs_rule ℝ q2 (A.a - 1)))
                      have q90 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q88 q89
                      have q91 := Cash.Proof.hadd _ _ _ _ _ q12 q90 (@Cash.Proof.both ℝ _ q9 _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q9 _ _ (@Cash.Proof.aj ℝ _ q9 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.cLeaf ℝ _ q5 _ _
                        (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))
                      have q92 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 6⟩) (⟨1, 0, 0⟩) (⟨9, 0, 6⟩) rfl
                      have q93 := @Cash.Proof.aLeaf ℝ q2 q8 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q94 := Cash.Proof.leaf ⟨0, 1, 0⟩ q34
                      let q95 := Cash.Proof.node q70 q94
                      have q96 := @Cash.Proof.right0 ℝ _ q9 q94 q77 q70 q95 q93 (@Cash.Proof.aj ℝ q2 q70 q94)
                      have q97 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨9, 0, 6⟩ Cash.Proof.eps) q95
                      have q98 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q79 q91 (Cash.Proof.both _ _ _ _ _ _ _ q92 q96 q97)
                      have q99 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨0, 3, 1⟩) (⟨9, 0, 6⟩) (⟨0, 3, 13⟩) rfl
                      have q100 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 3, 13⟩ Cash.Proof.eps) q95
                      let q101 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 3, 13⟩ Cash.Proof.eps) q95
                      have q102 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨9, 0, 6⟩ Cash.Proof.eps) q95 (Cash.Proof.leaf ⟨0, 3, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 3, 13⟩ Cash.Proof.eps) q101 q99 q100
                      let q103 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
                      have q104 := @Cash.Proof.aj ℝ q2 q101 (Cash.Proof.node q103 q52)
                      have q105 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q63 q98 (Cash.Proof.left0 _ _ _ _ _ q102 q104)
                      let q106 := Cash.Proof.pre D⁻¹ 1 Cash.Proof.eps
                      let q107 := Cash.Proof.leaf ⟨1, 0, 0⟩ q106
                      have q108 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨3, 0, 13⟩) (⟨0, 3, 13⟩) rfl
                      have q109 := Cash.Proof.both _ _ _ _ _ _ _ q69 q81 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                      have q110 := Cash.Proof.both _ _ _ _ _ _ _ q108 q109 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                      have q111 := @Cash.Proof.cLeaf ℝ q2 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q112 := Cash.Proof.left0 _ _ _ _ _ q57 (@Cash.Proof.azl ℝ q2 q107)
                      let q113 := Cash.Proof.leaf ⟨0, 1, 0⟩ q36
                      have q114 := @Cash.Proof.both ℝ _ q31 (Cash.Proof.node q113 q107) q103 q52 Cash.Proof.z q107 q107 q111 q112 (@Cash.Proof.azl ℝ q2 q107)
                      have q115 := Cash.Proof.both _ _ _ _ _ _ _ q110 q114 (@Cash.Proof.azl ℝ q2 q107)
                      have q117 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 q106) rfl
                      have q118 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q106)
                      have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) q118 rfl
                      have q120 := Cash.Proof.mulL _ _ _ _ _ _ q117 q119 (@Cash.Proof.ajs ℝ _ _ _)
                      have q122 := @Cash.Proof.cLeaf ℝ q2 q106 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q123 := Cash.Proof.right1 _ _ _ _ _ q122 (@Cash.Proof.azr ℝ q2 q113)
                      let q124 := Cash.Proof.pre D 1 q106
                      let q125 := Cash.Proof.leaf ⟨1, 0, 9⟩ q124
                      have q126 := Cash.Proof.left1 _ _ _ _ _ q123 (@Cash.Proof.aj ℝ q2 q125 q113)
                      let q127 := Cash.Proof.node q125 q113
                      have q128 := Cash.Proof.right1 _ _ _ _ _ q126 (@Cash.Proof.aj ℝ q2 q85 q127)
                      have q132 := @Cash.Proof.cLeaf ℝ q2 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q133 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q132
                      have q134 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
                      have q135 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q133 q134
                      have q137 := fun (q131 : D = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q135 q131
                      have q139 := @Cash.Proof.cLeaf ℝ q2 q124 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q140 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q2 D) (@Cash.Proof.normAtom ℝ q2 D) (@Cash.Proof.normAtom ℝ q2 (D⁻¹))
                      have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q118 rfl
                      have q142 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q140 q141
                      have q143 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q124)
                      have q144 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q142 q139) q143
                      have q146 := fun (q138 : D * D⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q144 q138
                      have q147 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 D))
                      have q149 := @Cash.Proof.cLeaf ℝ q2 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                      have q151 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨10, 0, 0⟩) rfl) q150
                      have q152 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17)
                      have q153 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q151 q20 (Cash.Proof.right0 _ _ _ _ _ q15 q152)
                      have q155 := fun (q148 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)) => have q154 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q148 q153 q149 :); (Cash.Proof.hfalse q154 :)
                      have q156 := Or.resolve_left (Or.imp q137 q146 (And.right (And.right q147))) q155
                      have q157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                      have q158 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q2 q124) rfl
                      have q159 := Cash.Proof.mulL _ _ _ _ _ _ q157 q158 (@Cash.Proof.aj ℝ _ _ _)
                      have q160 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 9⟩) (⟨0, 3, 1⟩) (⟨0, 7, 4⟩) rfl
                      let q161 := Cash.Proof.leaf ⟨0, 1, 9⟩ q124
                      let q162 := Cash.Proof.node q161 q103
                      have q163 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q161 q103) (@Cash.Proof.aj ℝ q2 q162 q52)
                      have q164 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 7, 4⟩ Cash.Proof.eps) (Cash.Proof.node q162 q52)
                      have q165 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q156 q159) q63 (Cash.Proof.both _ _ _ _ _ _ _ q160 q163 q164)
                      have q166 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q79 q90 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ q77 _ q94 _ _ _ q92 (@Cash.Proof.aj ℝ _ q77 q94) (@Cash.Proof.aj ℝ _ _ _))
                        (@Cash.Proof.aj ℝ _ _ _))
                      have q167 := @Cash.Proof.aLeaf ℝ q2 q8 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q168 := @Cash.Proof.right0 ℝ _ q77 q94 q9 q70 q95 q167 (@Cash.Proof.aj ℝ q2 q70 q94)
                      have q169 := @Cash.Proof.right1 ℝ _ (Cash.Proof.leaf ⟨9, 0, 6⟩ Cash.Proof.eps) (Cash.Proof.node q77 q94) q9 q95 (Cash.Proof.node (Cash.Proof.leaf ⟨9, 0, 6⟩ Cash.Proof.eps) q95) q168 q97
                      let q170 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                      have q171 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨9, 0, 6⟩ Cash.Proof.eps) q95) (Cash.Proof.node q31 q170)
                      have q172 := Cash.Proof.both _ _ _ _ _ _ _ q169 (@Cash.Proof.aj ℝ q2 q31 q170) q171
                      have q173 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q33 q166 q172
                      have q174 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨0, 7, 4⟩) (⟨9, 0, 6⟩) (⟨0, 4, 34⟩) rfl
                      have q175 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 4, 34⟩ Cash.Proof.eps) q95
                      let q176 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 34⟩ Cash.Proof.eps) q95
                      have q177 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨9, 0, 6⟩ Cash.Proof.eps) q95 (Cash.Proof.leaf ⟨0, 7, 4⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 4, 34⟩ Cash.Proof.eps) q176 q174 q175
                      have q178 := @Cash.Proof.left1 ℝ _ q161 q103 q31 Cash.Proof.z q161 q29 (@Cash.Proof.azr ℝ q2 q161)
                      let q179 := Cash.Proof.node q52 q170
                      have q180 := Cash.Proof.both _ _ _ _ _ _ _ q178 (@Cash.Proof.aj ℝ q2 q52 q170) (@Cash.Proof.aj ℝ q2 q161 q179)
                      let q181 := Cash.Proof.node q161 q179
                      have q182 := Cash.Proof.both _ _ _ _ _ _ _ q177 q180 (@Cash.Proof.aj ℝ q2 q176 q181)
                      have q183 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q165 q173 q182
                      have q184 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨4, 0, 34⟩) (⟨0, 4, 34⟩) rfl
                      have q185 := @Cash.Proof.right1 ℝ _ q70 q94 q85 Cash.Proof.z q70 q81 (@Cash.Proof.azr ℝ q2 q70)
                      have q186 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨4, 0, 34⟩ Cash.Proof.eps) q85 (Cash.Proof.leaf ⟨0, 4, 34⟩ Cash.Proof.eps) q95 Cash.Proof.z q70 q70 q184 q185 (@Cash.Proof.azl ℝ q2 q70)
                      have q187 := @Cash.Proof.cLeaf ℝ q2 q124 (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) rfl
                      have q188 := @Cash.Proof.right0 ℝ _ q52 q170 q113 Cash.Proof.z q170 q57 (@Cash.Proof.azl ℝ q2 q170)
                      have q189 := @Cash.Proof.both ℝ _ q125 q113 q161 q179 Cash.Proof.z q170 q170 q187 q188 (@Cash.Proof.azl ℝ q2 q170)
                      have q190 := @Cash.Proof.both ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 34⟩ Cash.Proof.eps) q85) q127 q176 q181 q70 q170 (Cash.Proof.node q70 q170) q186 q189 (@Cash.Proof.aj ℝ q2 q70 q170)
                      have q193 := fun (q1 : ¬D⁻¹ ≤ A.b - A.a) => have q41 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q40 (Cash.Proof.negLE _ _ _ q1) :); have q42 := (Cash.Proof.hadd _ _ _ _ _ q33 q41
                        (@Cash.Proof.both ℝ _ q9 q31 _ _ _ _ _ (@Cash.Proof.aj ℝ _ q9 _) (@Cash.Proof.aj ℝ _ q31 _) (@Cash.Proof.aj ℝ _ _ _)) :); have q43 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q26 q42
                        (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have q116 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q43 q105 q115 :);
                        have q121 := (Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q24 q116 q120 :); have q129 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q121 q41 q128 :);
                        have q130 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q14 q129 (@Cash.Proof.right0 ℝ _ q85 q127 _ _ _ (@Cash.Proof.aj ℝ _ _ q85) (@Cash.Proof.aj ℝ _ _ q127)) :);
                        have q191 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q130 q183 q190 :); have q192 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q12 q191 (@Cash.Proof.both ℝ _ q9 _ q70 q170 _ _ _ q69
                        (@Cash.Proof.cLeaf ℝ _ q5 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q192 :)
                      exact Classical.byContradiction q193)
                   | (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                      let q5 := rexp (-3 * i)
                      let q6 := A.b - OfScientific.ofScientific 15 true 1
                      let q7 := Cash.Proof.pre |q6| 1 Cash.Proof.eps
                      have q8 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (|q6|)) q8
                      let q10 := Cash.Proof.pre q5 1 Cash.Proof.eps
                      let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                      have q12 := @Cash.Proof.aj ℝ q3 q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                      have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q5) q9 q12
                      have q14 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q13 (And.right h)
                      have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 13⟩) (⟨1, 0, 13⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q16 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 13⟩) rfl) q15
                      have q17 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q18 := Cash.Proof.pre A.a 1 Cash.Proof.eps
                      have q19 := @Cash.Proof.cLeaf ℝ q3 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q20 := Cash.Proof.both _ _ _ _ _ _ _ q17 q19 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                        (@Cash.Proof.ajs ℝ _ _ _)) q20
                      have q22 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q23 := @Cash.Proof.cLeaf ℝ q3 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (|A.a - 1|)) (Cash.Proof.normNeg _ _ _ q21 q24) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                      have q26 := And.right (And.right (@Cash.Rules.abs_rule ℝ q3 (A.a - 1)))
                      have q27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 (And.left q26)
                      have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q18) rfl
                      have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      let q30 := Cash.Proof.pre |A.a - 1| 1 Cash.Proof.eps
                      have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q30) rfl
                      have q32 := Cash.Proof.mulL _ _ _ _ _ _ q29 q31 (@Cash.Proof.aj ℝ _ _ _)
                      let q33 := Cash.Proof.leaf ⟨2, 0, 0⟩ q30
                      have q34 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q33) (Cash.Proof.leaf ⟨2, 0, 0⟩ q18)
                      have q35 := Cash.Proof.hmul _ _ _ _ _ q27 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q32 q28 q34)
                      have q36 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 13⟩) (⟨0, 2, 0⟩) (⟨0, 27, 13⟩) rfl
                      have q37 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 27, 13⟩ Cash.Proof.eps) q33
                      let q38 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 27, 13⟩ Cash.Proof.eps) q33
                      have q39 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q33 (Cash.Proof.leaf ⟨1, 0, 13⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 27, 13⟩ Cash.Proof.eps) q38 q36 q37
                      have q40 := @Cash.Proof.aj ℝ q3 q38 (Cash.Proof.leaf ⟨2, 0, 0⟩ q18)
                      have q41 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q16 q35 (Cash.Proof.right0 _ _ _ _ _ q39 q40)
                      have q42 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q18) rfl
                      have q43 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 A.a) q42
                      have q44 := @Cash.Proof.cLeaf ℝ q3 q18 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                      let q45 := Cash.Proof.pre A.b 1 Cash.Proof.eps
                      let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
                      have q47 := @Cash.Proof.aj ℝ q3 q46 (Cash.Proof.leaf ⟨0, 2, 0⟩ q18)
                      have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 A.b) (Cash.Proof.normNeg _ _ _ q43 q44) q47
                      have q51 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 5)
                      have q52 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 6⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q53 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 7) q52
                      have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 6⟩) (⟨1, 0, 6⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q55 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q53 q54
                      have q56 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q57 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                      have q58 := @Cash.Proof.normNeg ℝ _ q5 q11 q57 (@Cash.Proof.normAtom ℝ q3 q5) q56
                      have q59 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 6⟩ Cash.Proof.eps) q57
                      have q60 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 7) q55) q58 q59
                      have q61 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q60 (short_exp hi)
                      have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 6⟩) (⟨3, 0, 0⟩) (⟨3, 0, 6⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsR ℝ q3 q10) (@Eq.refl Bool true)
                      have q64 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨3, 0, 6⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 3, 0⟩ q10)
                      have q65 := Cash.Proof.hmul _ _ _ _ _ q61 (@Cash.Proof.hpos ℝ q3 (⟨3, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q62 q63 q64)
                      have q66 := @Cash.Proof.cLeaf ℝ q3 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q67 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (|A.a - 1|)) q66
                      have q68 := @Cash.Proof.ajs ℝ q3 q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q30)
                      have q69 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q5) q67 q68
                      have q70 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q69 (And.left h)
                      have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q3 q30) rfl
                      have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q10) rfl
                      let q73 := Cash.Proof.leaf ⟨0, 2, 0⟩ q30
                      have q74 := @Cash.Proof.aj ℝ q3 q73 (Cash.Proof.leaf ⟨2, 0, 0⟩ q10)
                      have q75 := Cash.Proof.hmul _ _ _ _ _ q70 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q71 q72 q74)
                      have q76 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                      have q77 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q3 10)
                      have q78 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q79 := Cash.Proof.mLeaf _ _ _ (⟨15, 0, 0⟩) (⟨1, 0, 9⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q80 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 15) (Cash.Proof.invConst _ _ _ q77 q78) q79
                      have q81 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (Nat.cast 15) (10 ^ 1)) q80
                      have q82 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
                      have q83 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q3 15 1) q81) q82
                      have q84 := @Cash.Proof.ajs ℝ q3 q46 (Cash.Proof.leaf ⟨0, 3, 1⟩ Cash.Proof.eps)
                      have q85 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 A.b) q83 q84
                      have q86 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 3, 1⟩) (⟨3, 0, 1⟩) rfl
                      have q87 := @Cash.Proof.cLeaf ℝ q3 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q88 := Cash.Proof.both _ _ _ _ _ _ _ q86 q87 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q89 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (|q6|)) (Cash.Proof.normNeg _ _ _ q85 q88) (@Cash.Proof.ajs ℝ _ _ _)
                      let q90 := |q6|
                      have q91 := @And.right (0 ≤ q90) (q6 ≤ q90 ∧ -q6 ≤ q90 ∧ (q90 = q6 ∨ q90 = -q6)) (@Cash.Rules.abs_rule ℝ q3 q6)
                      have q92 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q89 (And.left q91)
                      have q93 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q75 q92 (@Cash.Proof.both ℝ _ q73 _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ q73 _ _ (@Cash.Proof.ajs ℝ _ q73 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)
                        (@Cash.Proof.aj ℝ _ _ _))
                      have q94 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨3, 0, 6⟩) (⟨3, 0, 1⟩) (⟨27, 0, 13⟩) rfl
                      have q95 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨27, 0, 13⟩ Cash.Proof.eps) q73
                      let q96 := Cash.Proof.node (Cash.Proof.leaf ⟨27, 0, 13⟩ Cash.Proof.eps) q73
                      have q97 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨3, 0, 1⟩ Cash.Proof.eps) q73 (Cash.Proof.leaf ⟨3, 0, 6⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨27, 0, 13⟩ Cash.Proof.eps) q96 q94 q95
                      let q98 := Cash.Proof.leaf ⟨0, 1, 0⟩ q45
                      have q99 := Cash.Proof.right0 _ _ _ _ _ q97 (@Cash.Proof.aj ℝ q3 q96 q98)
                      have q100 := @Cash.Proof.aLeaf ℝ q3 q10 (⟨0, 3, 0⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q101 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                      have q102 := Cash.Proof.right0 _ _ _ _ _ q100 (@Cash.Proof.aj ℝ q3 q57 q101)
                      let q103 := Cash.Proof.node q57 q101
                      have q104 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q96 q98) q103
                      have q105 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q65 q93 (Cash.Proof.both _ _ _ _ _ _ _ q99 q102 q104)
                      have q106 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 27, 13⟩) (⟨27, 0, 13⟩) rfl
                      have q107 := @Cash.Proof.cLeaf ℝ q3 q30 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                      have q108 := Cash.Proof.both _ _ _ _ _ _ _ q106 q107 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q109 := @Cash.Proof.both ℝ _ q38 q46 q96 q98 Cash.Proof.z Cash.Proof.z Cash.Proof.z q108 q87 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q110 := @Cash.Proof.right0 ℝ _ (Cash.Proof.node q96 q98) q103 (Cash.Proof.node q38 q46) Cash.Proof.z q103 q109 (@Cash.Proof.azl ℝ q3 q103)
                      have q113 := fun (q1 : ¬A.b ≤ 2 * A.a) => have q49 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q48 (Cash.Proof.negLE _ _ _ q1) :); have q50 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q41 q49
                        (@Cash.Proof.both ℝ _ q38 _ q46 _ _ _ _ (@Cash.Proof.aj ℝ _ q38 q46) q44 (@Cash.Proof.azr ℝ _ _)) :); have q111 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q50 q105 q110 :);
                        have q112 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q14 q111 (@Cash.Proof.both ℝ _ q11 _ q57 q101 _ _ _ q56 (@Cash.Proof.cLeaf ℝ _ q7 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :);
                        (Cash.Proof.hfalse q112 :)
                      exact Classical.byContradiction q113))

open DirSeries

def cut (j : ℝ) : Cut :=
  ⟨(through (2*j)).image Prod.fst, (through (2*j)).image Prod.snd⟩

def Cut.rect (c : Cut) : Finset PP := c.ps ×ˢ c.js

lemma cut_yes {q : PP} {j : ℝ} (h : q.y ≤ 2*j) : q ∈ (cut j).rect :=
  Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (mem_through.mpr h),
    Finset.mem_image_of_mem _ (mem_through.mpr h)⟩

lemma cut_log {j : ℝ} {p} (h : p ∈ (cut j).ps) : log p.val ≤ 2*j := by
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
  change PP at q
  change PNT.logp q.p ≤ _
  (set_option backward.isDefEq.respectTransparency false in
   have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have qq4 := @Cash.Proof.certify _ qq3 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (PNT.logp_pos (PP.p q))
   have qq5 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have qq6 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ qq3) (@Cash.Proof.normOne ℝ qq3) qq5
   have qq7 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq8 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ qq6 qq7
   have qq9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Nat.cast (PP.k q))) qq8 (@Cash.Proof.ajs ℝ _ _ _)
   have qq10 := @Cash.Proof.sendGap ℝ qq3 ℕ (Cash.embeddingNat ℝ) 0 (PP.k q) rfl (PP.k_pos q)
   have qq11 := @Cash.Proof.epsR ℝ qq3 (Cash.Proof.pre (PNT.logp (PP.p q)) 1 Cash.Proof.eps)
   have qq12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq11 rfl
   have qq13 := @Cash.Proof.epsL ℝ qq3 (Cash.Proof.pre (Nat.cast (PP.k q)) 1 Cash.Proof.eps)
   have qq14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (PNT.logp (PP.p q)) _ _ _ 1 qq13) rfl
   have qq15 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (PNT.logp (PP.p q)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (PNT.logp (PP.p q)) 1 (Cash.Proof.pre (Nat.cast (PP.k q)) 1 Cash.Proof.eps)))
   have qq16 := Cash.Proof.hmul _ _ _ _ _ qq4 (Cash.Proof.certify _ _ _ _ qq9 qq10) (Cash.Proof.mulR _ _ _ _ _ _ qq12 qq14 qq15)
   have qq17 := @Cash.Proof.epsL ℝ qq3 (Cash.Proof.pre j 1 Cash.Proof.eps)
   have qq18 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq17 rfl
   have qq19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 2) (@Cash.Proof.normAtom ℝ qq3 j) qq18
   have qq20 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre j 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (PNT.logp (PP.p q))) (Cash.Proof.normNeg _ _ _ qq19 qq20) (@Cash.Proof.aj ℝ _ _ _)
   have qq23 := @Cash.Proof.epsR ℝ qq3 (Cash.Proof.pre (Nat.cast (PP.k q)) 1 Cash.Proof.eps)
   have qq24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (PNT.logp (PP.p q)) _ _ _ 1 qq23) rfl
   have qq25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Nat.cast (PP.k q))) (@Cash.Proof.normAtom ℝ qq3 (PNT.logp (PP.p q))) qq24
   have qq26 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (PNT.logp (PP.p q)) 1 (Cash.Proof.pre (Nat.cast (PP.k q)) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq27 := Cash.Proof.normSub _ _ _ _ _ qq19 (Cash.Proof.normNeg _ _ _ qq25 qq26) (@Cash.Proof.ajs ℝ _ _ _)
   have qq28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq27 (@Iff.mp _ _ (@mem_through _ q) hq)
   have qq31 := fun (qq1 : ¬PNT.logp (PP.p q) ≤ 2 * j) => have qq22 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq21 (Cash.Proof.negLE _ _ _ qq1) :); have qq29 := (Cash.Proof.hadd _ _ _ _ _ qq22 qq28 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :); have qq30 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq16 qq29 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ qq26
     (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse qq30 :)
   exact Classical.byContradiction qq31)

/-- Positive times and their gaps ≥ L. -/
structure Gaps (L : ℝ) (t : Finset ℝ) : Prop where
  pos : ∀ i ∈ t, 0 < i
  gap : ∀ i ∈ insert 0 t, ∀ j ∈ t, i < j → L ≤ j - i

variable {L : ℝ} {t : Finset ℝ} {m : ℝ → ℕ} {i j : ℝ}

lemma Gaps.no (h : Gaps L t) : 0 ∉ t := fun h0 => (h.pos 0 h0).false

lemma Gaps.nn (h : Gaps L t) (hi : i ∈ insert 0 t) : 0 ≤ i :=
  (Finset.mem_insert.mp hi).elim Eq.ge (fun k => (h.pos i k).le)

lemma Gaps.le (h : Gaps L t) (hi : i ∈ t) : L ≤ i := by
  simpa using h.gap 0 (by simp) i hi (h.pos i hi)

lemma Gaps.next (h : Gaps L t) (hi : i ∈ insert 0 t)
    (hj : j ∈ insert 0 t) (lt : i < j) : j ∈ t :=
  (Finset.mem_insert.mp hj).resolve_left ((h.nn hi).trans_lt lt).ne'

lemma Gaps.mono (h : Gaps L t) {l} (le : l ≤ L) : Gaps l t :=
  ⟨h.pos,fun i hi j hj lt => le.trans (h.gap i hi j hj lt)⟩

def amp (m : ℝ → ℕ) (i : ℝ) := m i / exp (i/2)

def energyFee (t : Finset ℝ) (f : ℝ → ℝ) := ∑ i ∈ t, f i ^ 2 * i

def Dyad (i : ℝ) (n : ℕ) :=
  (∃ k : ℕ, n = 2^k) ∧
  exp (0.4*i) ≤ n ∧ (n : ℝ) ≤ 2 * exp (i/2)

structure Stock (M : ℝ) (t : Finset ℝ) (m : ℝ → ℕ) : Prop where
  low : 0 < m 0
  high : ∀ i ∈ t, Dyad i (m i)
  limit : (∑ i ∈ insert 0 t, amp m i) ≤ M

lemma amp_nn (m : ℝ → ℕ) (i) : 0 ≤ amp m i :=
  div_nonneg (Nat.cast_nonneg _) (exp_pos _).le

lemma amp_low (m : ℝ → ℕ) : amp m 0 = m 0 := by simp [amp]

lemma amp_sq (m : ℝ → ℕ) (i) : amp m i ^ 2 = (m i : ℝ)^2 * exp (-i) := by
  rw [amp, div_pow, sq (exp _), ← exp_add, add_halves, exp_neg, div_eq_mul_inv]

lemma Dyad.pos {n} (h : Dyad i n) : 0 < n := by (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                 have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q3
                                                 have q5 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                                 have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNatZero ℝ q2) q4 q5
                                                 have q8 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                   (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (exp_pos (OfScientific.ofScientific 4 true 1 * i))
                                                 have q9 := @Cash.Proof.normAtom ℝ q2 (rexp (OfScientific.ofScientific 4 true 1 * i))
                                                 have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (rexp (OfScientific.ofScientific 4 true 1 * i)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q11 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp
                                                   (OfScientific.ofScientific 4 true 1 * i)) 1 Cash.Proof.eps))
                                                 have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) (Cash.Proof.normNeg _ _ _ q9 q10) q11
                                                 have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (And.left (@And.right _ _ h))
                                                 have q14 := Cash.Proof.hadd _ _ _ _ _ q8 q13 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q10 (@Cash.Proof.azl ℝ _ _))
                                                 have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q17 := fun (q1 : ¬0 < n) => have q7 := (@Cash.Proof.sendCmp ℝ q2 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge n 0 (Cash.Proof.negLT _ _ _ q1) :);
                                                   have q16 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.certify _ _ _ _ q6 q7) q14 q15 :); (Cash.Proof.hfalse q16 :)
                                                 exact Classical.byContradiction q17)


lemma south_nn (n : ℕ) (A : Band) : 0 ≤ south n A :=
  mul_nonneg (Nat.cast_nonneg _) A.mu_pos.le

lemma Shelf.south_amp (h : Shelf D A) (m : ℝ → ℕ) (hi : 0 ≤ i) :
    south (m i) (shift A i) ≤ D * amp m i := by
  rw [south, shift_mu, amp]
  have hle := exp_le_exp.mpr (show i/2 ≤ i by (set_option backward.isDefEq.respectTransparency false in
                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                               let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                               have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                               have q5 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps))
                                               have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 i) q4 q5
                                               have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 hi
                                               have q8 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                               have q9 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q8
                                               have q10 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre i 1 Cash.Proof.eps)
                                               have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q10 rfl
                                               have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 i) q9 q11
                                               have q13 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre i 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 i) q13
                                               have q15 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre i 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                                               have q16 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 i 2) q12) q14 q15
                                               have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) q10 rfl
                                               have q21 := fun (q1 : ¬i / 2 ≤ i) => have q17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (Cash.Proof.negLE _ _ _ q1) :); have q19 := (Cash.Proof.hmul _ _ _ _ _ q17
                                                 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q18 :); have q20 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q19 q13 :); (Cash.Proof.hfalse q20 :)
                                               exact Classical.byContradiction q21))
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (m i)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := rexp (i / 2)
   let q5 := D * (q2 / q4)
   let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q7 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q8 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
   let q12 := Cash.Proof.pre (rexp i)⁻¹ 1 Cash.Proof.eps
   let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   let q14 := q4⁻¹
   let q15 := Cash.Proof.pre q14 1 Cash.Proof.eps
   let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
   let q17 := Cash.Proof.node q13 q16
   let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
   let q20 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) q19
   let q21 := Cash.Proof.pre (Band.mu A) 1 Cash.Proof.eps
   have q22 := @Cash.Proof.cLeaf ℝ q6 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (Band.mu A)) q22
   let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps)
   have q25 := @Cash.Proof.aj ℝ q6 q24 (Cash.Proof.leaf ⟨0, 1, 0⟩ q21)
   have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 D) q23 q25
   have q27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q26 (mu_hi h)
   have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q14) q29 (@Cash.Proof.azr ℝ q6 q19)
   have q32 := fun (q28 : 0 < q14) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q30 q28
   let q34 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q35 := @Cash.Proof.cLeaf ℝ q6 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q35
   let q37 := Cash.Proof.leaf ⟨0, 1, 0⟩ q34
   have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q36 (@Cash.Proof.azl ℝ q6 q37)
   have q40 := fun (q33 : q4 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q38 q33
   have q41 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q4))
   have q43 := @Cash.Proof.cLeaf ℝ q6 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q44 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (exp_pos (i / 2))
   have q46 := fun (q42 : Cash.Proof.Holds Cash.Proof.Kind.ge q37) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q42 q44 q43)
   have q47 := Or.resolve_right (Or.imp q32 q40 (And.left q41)) q46
   have q48 := @Cash.Proof.preL ℝ _ D Cash.Proof.eps q15 q15 1 (@Cash.Proof.epsL ℝ q6 q15)
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 (@Eq.refl Bool true)
   have q50 := Cash.Proof.preR q14 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q21)
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q50 rfl
   let q52 := Cash.Proof.pre D 1 q15
   let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ q52
   let q54 := Cash.Proof.pre q14 1 q21
   let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
   have q56 := Cash.Proof.mulL _ _ _ _ _ _ q49 q51 (@Cash.Proof.ajs ℝ q6 q53 q55)
   have q58 := Cash.Proof.preL q14 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q21)
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q58 rfl
   have q60 := Cash.Proof.preR (Band.mu A) _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q12)
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
   let q62 := Cash.Proof.pre (Band.mu A) 1 q12
   let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ q62
   have q64 := Cash.Proof.mulL _ _ _ _ _ _ q61 q59 (@Cash.Proof.aj ℝ q6 q63 q55)
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q62) (@Eq.refl Bool true)
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q54) (@Eq.refl Bool true)
   let q67 := Cash.Proof.leaf ⟨0, 1, 0⟩ q62
   have q68 := @Cash.Proof.aj ℝ q6 q67 (Cash.Proof.leaf ⟨1, 0, 0⟩ q54)
   have q71 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q62 q62 1 (@Cash.Proof.epsL ℝ q6 q62)
   have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q71 (@Eq.refl Bool true)
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ D q7 q15 _ 1 (@Cash.Proof.preL ℝ _ q2 _ q15 q15 1 (@Cash.Proof.epsL ℝ q6 q15))) rfl
   let q74 := Cash.Proof.pre q2 1 q62
   let q75 := Cash.Proof.pre q2 1 q15
   let q76 := Cash.Proof.pre D 1 q75
   let q77 := Cash.Proof.leaf ⟨1, 0, 0⟩ q76
   have q78 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q74) q77
   have q80 := Cash.Proof.preL (Band.mu A) _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q12)
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q80 rfl
   have q82 := @Cash.Proof.normMul ℝ _ (Band.mu A) ((rexp i)⁻¹) (Cash.Proof.leaf ⟨1, 0, 0⟩ q21) q13 q63 (@Cash.Proof.normAtom ℝ q6 (Band.mu A)) (@Cash.Proof.normAtom ℝ q6 ((rexp i)⁻¹)) q81
   have q83 := Eq.trans (@Cash.Rules.div_rule ℝ q6 (Band.mu A) (rexp i)) q82
   have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 rfl
   have q85 := @Cash.Proof.normMul ℝ _ q2 (Band.mu A / rexp i) q10 q63 (Cash.Proof.leaf ⟨1, 0, 0⟩ q74) (@Cash.Proof.normAtom ℝ q6 q2) q83 q84
   have q86 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q15)
   have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 (@Eq.refl Bool true)
   let q88 := Cash.Proof.leaf ⟨1, 0, 0⟩ q75
   have q89 := @Cash.Proof.normMul ℝ _ q2 q14 q10 q19 q88 (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ q6 q14) q87
   have q90 := @Cash.Proof.preL ℝ _ D Cash.Proof.eps q75 q75 1 (@Cash.Proof.epsL ℝ q6 q75)
   have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q90 (@Eq.refl Bool true)
   have q92 := @Cash.Proof.normMul ℝ _ D (q2 / q4) q24 q88 q77 (@Cash.Proof.normAtom ℝ q6 D) (Eq.trans (@Cash.Rules.div_rule ℝ q6 q2 q4) q89) q91
   have q93 := @Cash.Proof.cLeaf ℝ q6 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q94 := @Cash.Proof.normNeg ℝ _ q5 q77 (Cash.Proof.leaf ⟨0, 1, 0⟩ q76) q92 q93
   have q95 := Cash.Proof.normSub _ _ _ _ _ q85 q94 (@Cash.Proof.aj ℝ _ _ _)
   have q101 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 ((rexp i)⁻¹)) q29 (@Cash.Proof.azr ℝ q6 q13)
   have q103 := fun (q100 : 0 < (rexp i)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q101 q100
   let q105 := Cash.Proof.pre (rexp i) 1 Cash.Proof.eps
   have q106 := @Cash.Proof.cLeaf ℝ q6 q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q107 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (rexp i)) q106
   let q108 := Cash.Proof.leaf ⟨0, 1, 0⟩ q105
   have q109 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q107 (@Cash.Proof.azl ℝ q6 q108)
   have q111 := fun (q104 : rexp i ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q109 q104
   have q112 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 (rexp i)))
   have q114 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q4 _ q37 _ (@Cash.Proof.normAtom ℝ q6 (rexp i)) q36 (@Cash.Proof.ajs ℝ _ _ q37)) hle
   have q115 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q105)
   have q116 := Cash.Proof.hadd _ _ _ _ _ q44 q114 (Cash.Proof.right0 _ _ _ _ _ q35 q115)
   have q117 := @Cash.Proof.cLeaf ℝ q6 q105 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q119 := fun (q113 : Cash.Proof.Holds Cash.Proof.Kind.ge q108) => have q118 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q113 q116 q117 :); (Cash.Proof.hfalse q118 :)
   have q120 := Or.resolve_right (Or.imp q103 q111 (And.left q112)) q119
   have q121 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q12)
   have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q121 rfl
   have q123 := Cash.Proof.preL (rexp i) _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q12)
   have q124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q123 rfl
   let q125 := Cash.Proof.pre q4 1 q12
   let q126 := Cash.Proof.pre (rexp i) 1 q12
   have q127 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q125) (Cash.Proof.leaf ⟨1, 0, 0⟩ q126)
   have q128 := Cash.Proof.hmul _ _ _ _ _ q114 q120 (Cash.Proof.mulL _ _ _ _ _ _ q122 q124 q127)
   have q131 := fun (q129 : rexp i = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q109 q129
   have q133 := @Cash.Proof.cLeaf ℝ q6 q126 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q134 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (rexp i)) (@Cash.Proof.normAtom ℝ q6 ((rexp i)⁻¹)) q124
   have q135 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q126)
   have q136 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (Cash.Proof.normNeg _ _ _ q134 q133) q135
   have q138 := fun (q132 : rexp i * (rexp i)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q136 q132
   have q141 := fun (q139 : Cash.Proof.Holds Cash.Proof.Kind.eq q108) => have q140 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q139 q116 q117 :); (Cash.Proof.hfalse q140 :)
   have q142 := Or.resolve_left (Or.imp q131 q138 (And.right (And.right q112))) q141
   have q145 := fun (q143 : q4 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q38 q143
   have q147 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q15)
   have q148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q147 rfl
   have q149 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ q6 q14) q148
   let q150 := Cash.Proof.pre q4 1 q15
   have q151 := @Cash.Proof.cLeaf ℝ q6 q150 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q152 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (Cash.Proof.normNeg _ _ _ q149 q151) (@Cash.Proof.aj ℝ _ _ _)
   have q154 := fun (q146 : q4 * q14 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q152 q146
   have q157 := fun (q155 : Cash.Proof.Holds Cash.Proof.Kind.eq q37) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q37 _ _ q155 q44 q43)
   have q158 := Or.resolve_left (Or.imp q145 q154 (And.right (And.right q41))) q157
   have q159 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q160 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q150) (@Eq.refl Bool true)
   have q161 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q150)
   have q162 := Cash.Proof.heqMul _ _ _ q158 (Cash.Proof.mulL _ _ _ _ _ _ q159 q160 q161)
   have q163 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q12)
   have q164 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q163 rfl
   have q165 := @Cash.Proof.preR ℝ _ q4 q15 Cash.Proof.eps q15 1 (@Cash.Proof.epsR ℝ q6 q15)
   have q166 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q165 (@Eq.refl Bool true)
   have q167 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q125) (Cash.Proof.leaf ⟨0, 1, 0⟩ q150)
   have q172 := fun (q99 : Cash.Proof.Holds Cash.Proof.Kind.gt q17) => have q168 := (Cash.Proof.hmul _ _ _ _ _ q99 q44 (Cash.Proof.mulL _ _ _ _ _ _ q164 q166 q167) :); have q169 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q162 q168
     (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q151 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q170 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q142 q169 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) :); have q171 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q128 q170 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q133
     (@Cash.Proof.cLeaf ℝ _ q125 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q171 :)
   have q176 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q177 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 10) q176
   have q178 := @Cash.Proof.ajs ℝ q6 q24 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
   have q179 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 D) q177 q178
   have q180 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q179 (large h)
   have q181 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q182 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre D 1 Cash.Proof.eps)
   have q183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) q182 rfl
   have q184 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 9⟩ (Cash.Proof.pre D 1 Cash.Proof.eps))
   have q185 := Cash.Proof.hmul _ _ _ _ _ q180 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 9⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q181 q183 q184)
   have q186 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q12) rfl
   have q187 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 q15) rfl
   have q188 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) q19 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q13 q16 q17 q186 q187 (@Cash.Proof.aj ℝ q6 q13 q16)
   have q189 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q12)
   have q190 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (⟨0, 1, 9⟩) q189 rfl
   have q191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) q48 rfl
   let q192 := Cash.Proof.pre D 1 q12
   let q193 := Cash.Proof.leaf ⟨0, 1, 9⟩ q192
   let q194 := Cash.Proof.leaf ⟨1, 0, 9⟩ q52
   have q195 := Cash.Proof.mulR _ _ _ _ _ _ q190 q191 (@Cash.Proof.aj ℝ q6 q193 q194)
   have q196 := @Cash.Proof.ajs ℝ q6 q17 (Cash.Proof.node q193 q194)
   have q198 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9⟩) (⟨10, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q192) rfl
   have q199 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q52) (@Eq.refl Bool true)
   let q200 := Cash.Proof.leaf ⟨0, 1, 0⟩ q192
   have q201 := Cash.Proof.mulL _ _ _ _ _ _ q198 q199 (@Cash.Proof.aj ℝ q6 q200 q53)
   have q202 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q12) rfl
   have q203 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q6 q15) rfl
   let q204 := Cash.Proof.leaf ⟨10, 0, 0⟩ q12
   let q205 := Cash.Proof.leaf ⟨0, 10, 0⟩ q15
   have q206 := Cash.Proof.mulL _ _ _ _ _ _ q202 q203 (@Cash.Proof.aj ℝ q6 q204 q205)
   let q207 := Cash.Proof.node q200 q53
   have q208 := @Cash.Proof.aj ℝ q6 q207 (Cash.Proof.node q204 q205)
   have q210 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q6 q12) rfl
   have q211 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q15) rfl
   let q212 := Cash.Proof.leaf ⟨10, 0, 0⟩ q15
   have q213 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 10, 0⟩ q12) q212
   have q215 := @Cash.Proof.cLeaf ℝ q6 q12 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q216 := @Cash.Proof.cLeaf ℝ q6 q15 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
   have q217 := @Cash.Proof.both ℝ _ q204 q205 (Cash.Proof.leaf ⟨0, 10, 0⟩ q12) q212 Cash.Proof.z Cash.Proof.z Cash.Proof.z q215 q216 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q218 := Cash.Proof.left1 _ _ _ _ _ q217 (@Cash.Proof.azr ℝ q6 q207)
   have q220 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q189 rfl
   have q221 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q80 rfl
   let q222 := Cash.Proof.leaf ⟨1, 0, 0⟩ q192
   have q223 := Cash.Proof.mulL _ _ _ _ _ _ q220 q221 (@Cash.Proof.ajs ℝ q6 q222 q67)
   have q224 := @Cash.Proof.cLeaf ℝ q6 q192 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q225 := @Cash.Proof.right1 ℝ _ q67 q222 q200 Cash.Proof.z q67 q224 (@Cash.Proof.azr ℝ q6 q67)
   have q226 := @Cash.Proof.left0 ℝ _ q200 q53 (Cash.Proof.node q67 q222) q67 (Cash.Proof.node q67 q53) q225 (@Cash.Proof.aj ℝ q6 q67 q53)
   have q234 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q29 (@Cash.Proof.azr ℝ q6 q10)
   have q235 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q234 (@Cash.Rules.natNonneg ℝ q6 (m i))
   have q236 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (@Cash.Proof.epsR ℝ q6 q74) (@Eq.refl Bool true)
   have q237 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q6 q76) (@Eq.refl Bool true)
   have q238 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 9⟩ q74) (Cash.Proof.leaf ⟨0, 1, 9⟩ q76)
   have q240 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q6 q74) rfl
   have q242 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 q75) rfl
   have q243 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) q90 rfl
   let q244 := Cash.Proof.leaf ⟨0, 1, 0⟩ q75
   let q245 := Cash.Proof.leaf ⟨1, 0, 9⟩ q76
   have q246 := Cash.Proof.mulL _ _ _ _ _ _ q242 q243 (@Cash.Proof.ajs ℝ q6 q244 q245)
   have q247 := Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q185 (Cash.Proof.hmul _ _ _ _ _ q235 q47 q87) q246
   let q248 := Cash.Proof.leaf ⟨0, 1, 9⟩ q74
   have q249 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q248 q245) q244
   have q250 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q248 q245) q249
   have q253 := @Cash.Proof.cLeaf ℝ q6 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q257 := fun (q1 : ¬q2 * (Band.mu A / rexp i) ≤ q5) => have q96 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q95 (@Cash.Proof.negLE ℝ _ _ q5 q1) :); have q232 := (fun (q9 : Cash.Proof.Holds Cash.Proof.Kind.gt q10) =>
     have q174 := (fun (q11 : Cash.Proof.Holds Cash.Proof.Kind.ge q17) => have q98 := (fun (q18 : Cash.Proof.Holds Cash.Proof.Kind.ge q20) => have q57 := (Cash.Proof.heq _ _ q11 q18 (@Cash.Proof.both ℝ _ q13 q16 _ q19 _ _ _
     (@Cash.Proof.cLeaf ℝ _ q12 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q15 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); have q69 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q57 q64)
     (Cash.Proof.mulL _ _ _ _ _ _ q65 q66 q68) :); have q70 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q27 q47 q56) q69 (@Cash.Proof.right1 ℝ _ q67 _ _ q53 _ (@Cash.Proof.left0 ℝ _ q55 q53 _ _ q53
     (@Cash.Proof.cLeaf ℝ _ q54 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q53)) (@Cash.Proof.aj ℝ _ q67 q53)) :); have q79 := (Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ q9 q70 (Cash.Proof.mulR _ _ _ _ _ _ q72 q73 q78) :);
     have q97 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q79 q96 (@Cash.Proof.both ℝ _ _ q77 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q74 _ _ (@Eq.refl Bool true)) q93 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q97 :) :);
     (Or.elim (@Cash.Proof.branchWeak ℝ _ _ q17 (@Cash.Proof.both ℝ _ _ _ q13 q16 _ _ _ (@Cash.Proof.cLeaf ℝ _ q12 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q15 _ _ rfl) (@Cash.Proof.azl ℝ _ _))) q98 q172 :) :); have q230 := (fun
     (q175 : Cash.Proof.Holds Cash.Proof.Kind.gt q20) => have q197 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q185 q175 (Cash.Proof.mulL _ _ _ _ _ _ q188 q195 q196) :); have q209 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q197
     (@Cash.Proof.hpos ℝ q6 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q201 q206 q208) :); have q214 := (Cash.Proof.hmul _ _ _ _ _ q175 (@Cash.Proof.hpos ℝ q6 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q210 q211 q213) :);
     have q219 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q209 q214 q218 :); have q227 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q219 (Cash.Proof.hmul _ _ _ _ _ q27 q120 q223) q226 :);
     have q228 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q9 q227 (Cash.Proof.mulR _ _ _ _ _ _ q72 q73 q78) :); have q229 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q228 q96 (@Cash.Proof.both ℝ _ _ q77 _ _ _ _ _
     (@Cash.Proof.cLeaf ℝ _ q74 _ _ (@Eq.refl Bool true)) q93 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q229 :) :); (Or.elim (@Cash.Proof.branchWeak ℝ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))) q174 q230 :) :); have q239 := (Cash.Proof.hmul _ _ _ _ _ q96 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 9⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q236 q237 q238) :); have q255 := (fun (q233 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)) => have q241 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q235 q233 q8) q84 :);
     have q251 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q241 q240) q247 q250 :); have q252 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q239 q251 (@Cash.Proof.right0 ℝ _ _ q244 _ _ q244
     (@Cash.Proof.both ℝ _ _ _ q248 q245 _ _ _ (@Cash.Proof.cLeaf ℝ _ q74 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q76 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ q244)) :);
     have q254 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q235 q47 q87) q252 q253 :); (Cash.Proof.hfalse q254 :) :); (Or.elim (Cash.Proof.branchStrong _ _ q8) q232 q255 :)
   exact Classical.byContradiction q257)

lemma Shelf.south_sq (h : Shelf D A) (m : ℝ → ℕ) (i : ℝ) :
    south (m i) (shift A i) ≤ D * amp m i ^ 2 := by
  rw [south, shift_mu, amp_sq, exp_neg]
  rcases Nat.eq_zero_or_pos (m i) with e|e
  · rw [e]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q3 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp i)) (@Cash.Proof.normAtom ℝ q2 (rexp i)) (@Cash.Proof.normAtom ℝ q2 ((rexp i)⁻¹))
     have q4 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (Band.mu A) 1 Cash.Proof.eps)
     have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR ((rexp i)⁻¹) _ _ _ 1 q4) rfl
     have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Band.mu A)) q3 q5
     have q7 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (Band.mu A) (rexp i)) q6
     have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNatZero ℝ q2) q7 (@Cash.Proof.mzl ℝ _ _)
     have q9 := @Cash.Proof.mzr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps))
     have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 D) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.powDouble ℝ _ _ 1 _ _ (@Cash.Proof.normPowOne ℝ _ _ _ (@Cash.Proof.normNatZero ℝ q2)) (@Cash.Proof.mzl ℝ _ _))
       (@Cash.Proof.normAtom ℝ q2 ((rexp i)⁻¹)) (@Cash.Proof.mzl ℝ _ _)) q9
     have q11 := Cash.Proof.normNeg _ _ _ q10 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q12 := Cash.Proof.normSub _ _ _ _ _ q8 q11 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q15 := fun (q1 : ¬Nat.cast 0 * (Band.mu A / rexp i) ≤ D * (Nat.cast 0 ^ 2 * (rexp i)⁻¹)) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q14 := (Cash.Proof.hadd _ _ _ _ _ q13
       (@Cash.Proof.hz ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z) :); (Cash.Proof.hfalse q14 :)
     exact Classical.byContradiction q15)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (m i)
   let q3 := D * (q2 ^ 2 * (rexp i)⁻¹)
   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q5 := Cash.Proof.pre (Band.mu A) 1 Cash.Proof.eps
   have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Band.mu A)) q6
   let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps)
   have q9 := @Cash.Proof.aj ℝ q4 q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 D) q7 q9
   have q11 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ q10 (mu_hi h)
   have q12 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q13 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q4) (@Cash.Proof.normOne ℝ q4) q12
   have q14 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q13 q14
   have q16 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q15 q16
   have q18 := @Cash.Proof.sendGap ℝ q4 ℕ (Cash.embeddingNat ℝ) 0 (m i) rfl e
   have q19 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
   have q20 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q17 q18) (Cash.Proof.right0 _ _ _ _ _ q14 q19)
   have q21 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
   have q23 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q20 q20 q22
   have q26 := fun (q24 : 0 < (rexp i)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)
     (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q24
   let q28 := Cash.Proof.pre (rexp i) 1 Cash.Proof.eps
   have q29 := @Cash.Proof.cLeaf ℝ q4 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp i)) q29
   have q31 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q28)
   have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q30 q31
   have q34 := fun (q27 : rexp i ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 q27
   have q35 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 (rexp i)))
   have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q38 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q28)
   have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp i)) q37 q38
   have q40 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q39 (exp_pos i)
   have q41 := @Cash.Proof.cLeaf ℝ q4 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q43 := fun (q36 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q28)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q36 q40 q41)
   have q44 := Or.resolve_right (Or.imp q26 q34 (And.left q35)) q43
   let q45 := Cash.Proof.pre (rexp i)⁻¹ 1 Cash.Proof.eps
   have q46 := Cash.Proof.preL q2 _ _ _ 2 (@Cash.Proof.epsL ℝ q4 q45)
   have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
   have q48 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q23 q44 q47
   have q49 := Cash.Proof.preR ((rexp i)⁻¹) _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q5)
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q2 _ _ _ 2 q49) (@Eq.refl Bool true)
   let q51 := Cash.Proof.pre q2 2 q45
   have q52 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q51)
   have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 (@Eq.refl Bool true)
   let q54 := Cash.Proof.pre D 1 q51
   let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ q54
   let q56 := Cash.Proof.pre (rexp i)⁻¹ 1 q5
   let q57 := Cash.Proof.pre q2 2 q56
   have q58 := @Cash.Proof.aj ℝ q4 q55 (Cash.Proof.leaf ⟨0, 1, 0⟩ q57)
   have q59 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q11 q48 (Cash.Proof.mulL _ _ _ _ _ _ q53 q50 q58)
   have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q61 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨10, 0, 0⟩) rfl) q60
   have q62 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q63 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 10) q62
   have q64 := @Cash.Proof.ajs ℝ q4 q8 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
   have q65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 D) q63 q64
   have q66 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q65 (large h)
   have q67 := Cash.Proof.right0 _ _ _ _ _ q62 (@Cash.Proof.azl ℝ q4 q8)
   have q68 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q61 q66 q67
   have q69 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q68 q48 q53
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q54) (@Eq.refl Bool true)
   have q71 := Cash.Proof.preB q2 _ _ _ 2 1 (@Cash.Proof.epsR ℝ q4 q45)
   have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL D _ _ _ 1 q71) (@Eq.refl Bool true)
   let q73 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
   let q74 := Cash.Proof.pre D 1 (Cash.Proof.pre q2 3 q45)
   have q75 := @Cash.Proof.ajs ℝ q4 q73 (Cash.Proof.leaf ⟨1, 0, 0⟩ q74)
   have q76 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q69 (Cash.Proof.certify _ _ _ _ q17 q18) (Cash.Proof.mulR _ _ _ _ _ _ q70 q72 q75)
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
   have q78 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp i)) (@Cash.Proof.normAtom ℝ q4 (rexp i)) (@Cash.Proof.normAtom ℝ q4 ((rexp i)⁻¹))
   have q79 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Band.mu A)) q78 q77
   have q80 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (Band.mu A) (rexp i)) q79
   have q81 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q56 q56 1 (@Cash.Proof.epsL ℝ q4 q56)
   have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 (@Eq.refl Bool true)
   have q83 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q80 q82
   have q84 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 D) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.powDouble ℝ _ q2 1 _ _ (@Cash.Proof.normPowOne ℝ _ q2 _ (@Cash.Proof.normAtom ℝ q4 q2)) q22)
     (@Cash.Proof.normAtom ℝ q4 ((rexp i)⁻¹)) q47) q53
   have q85 := @Cash.Proof.cLeaf ℝ q4 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q86 := Cash.Proof.normSub _ _ _ _ _ q83 (@Cash.Proof.normNeg ℝ _ q3 q55 q73 q84 q85) (@Cash.Proof.aj ℝ _ _ q73)
   have q88 := Cash.Proof.preB q2 _ _ _ 1 2 (@Cash.Proof.epsL ℝ q4 q45)
   have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR D _ _ _ 1 q88) (@Eq.refl Bool true)
   have q90 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 q56)
   have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q90 (@Eq.refl Bool true)
   let q92 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
   let q93 := Cash.Proof.leaf ⟨0, 1, 0⟩ q74
   have q94 := Cash.Proof.mulR _ _ _ _ _ _ q91 q89 (@Cash.Proof.ajs ℝ q4 q92 q93)
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q54) (@Eq.refl Bool true)
   let q96 := Cash.Proof.pre q2 1 q56
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q96) (@Eq.refl Bool true)
   let q98 := Cash.Proof.leaf ⟨0, 1, 0⟩ q96
   have q99 := Cash.Proof.mulR _ _ _ _ _ _ q97 q95 (@Cash.Proof.aj ℝ q4 q98 q55)
   have q100 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q93 q98) (Cash.Proof.node q55 q92)
   have q101 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q98 q93) (@Cash.Proof.aj ℝ q4 q55 q92) q100
   have q106 := fun (q1 : ¬q2 * (Band.mu A / rexp i) ≤ q3) => have q87 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q86 (@Cash.Proof.negLE ℝ _ _ q3 q1) :); have q102 := (Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.certify _ _ _ _ q17 q18) q87
     (Cash.Proof.mulL _ _ _ _ _ _ q99 q94 q101) :); have q103 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q87 q102 (@Cash.Proof.both ℝ _ _ q73 _ _ q93 q92 _ (@Cash.Proof.right1 ℝ _ q93 q98 _ _ q93 (@Cash.Proof.cLeaf ℝ _ q96 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q93)) (@Cash.Proof.right0 ℝ _ q55 q92 q73 _ q92 (@Cash.Proof.cLeaf ℝ _ q54 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q92)) (@Cash.Proof.aj ℝ _ q93 q92)) :);
     have q104 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q76 q103 (@Cash.Proof.both ℝ _ _ q73 q93 q92 _ _ _ (@Cash.Proof.cLeaf ℝ _ q74 _ _ (@Eq.refl Bool true)) (@Cash.Proof.aj ℝ _ q73 q92) (@Cash.Proof.azl ℝ _ _)) :);
     have q105 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q59 q104 (@Cash.Proof.both ℝ _ q55 _ q73 q92 _ _ _ q85 (@Cash.Proof.cLeaf ℝ _ q57 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q105 :)
   exact Classical.byContradiction q106)

lemma prior_sub : prior t j ⊆ insert 0 t := Finset.insert_subset_insert _ (Finset.filter_subset ..)

lemma Gaps.prior_lt (h : Gaps L t) (hj : j ∈ t) (hi : i ∈ prior t j) : i < j := by
  rcases Finset.mem_insert.mp hi with e | hi
  · exact e.trans_lt (h.pos j hj)
  exact (Finset.mem_filter.mp hi).2

lemma order_le (stock : Stock M t m) (g : Gaps L t) (hj : j ∈ t) :
    orderTotal m (prior t j) j ≤ M * exp (j/2) := by
  have sub : insert j (prior t j) ⊆ insert 0 t :=
    Finset.insert_subset (Finset.mem_insert_of_mem hj) prior_sub
  have le := (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => amp_nn m i)).trans stock.limit
  refine le_trans ?_ (mul_le_mul_of_nonneg_right le (exp_pos (j/2)).le)
  rw [orderTotal, ← Finset.sum_insert (show j ∉ prior t j from fun h => (g.prior_lt hj h).false),
    Nat.cast_sum]
  (suffices q0 : ∀ (i : ℝ), (i ∈ insert j (prior t j)) → @LE.le ℝ instPreorder.toLE (@Nat.cast ℝ semiring.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast (m i)) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ
     (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (amp m i) (rexp (j / 2))) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Sums.self ℝ instField ℝ (Finset.sum (insert j (prior t j))) (sumSummator (insert j (prior t j))) (fun i => Nat.cast (m i)) True.intro
      exact @Sums.along _ _ _ _ _ LE.le false (sumLe (insert j (prior t j))) _ _ _ _ q1 (@Sums.mul_right ℝ _ ℝ _ _ _ _ _ (@Sums.self ℝ _ ℝ _ _ _ True.intro)) True.intro q0))
  intro i hi
  have : i ≤ j := (Finset.mem_insert.mp hi).elim Eq.le (fun h => (g.prior_lt hj h).le)
  have := exp_le_exp.mpr (show i/2 ≤ j/2 by (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                             have q4 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre i 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 i) q4
                                             have q6 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre j 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps))
                                             have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 j) q5 q6
                                             have q8 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q7 this
                                             have q9 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                             have q10 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q9
                                             have q11 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre i 1 Cash.Proof.eps)
                                             have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q11 rfl
                                             have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 i) q10 q12
                                             have q14 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre j 1 Cash.Proof.eps)
                                             have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q14 rfl
                                             have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 j) q10 q15
                                             have q17 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre j 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                             have q18 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 j 2) q16) q17
                                             have q19 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre i 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre j 1 Cash.Proof.eps))
                                             have q20 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 i 2) q13) q18 q19
                                             have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
                                             have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) q14 rfl
                                             have q24 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre j 1 Cash.Proof.eps))
                                             have q26 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre i 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q27 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre j 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q28 := Cash.Proof.both _ _ _ _ _ _ _ q26 q27 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                             have q30 := fun (q1 : ¬i / 2 ≤ j / 2) => have q21 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20 (Cash.Proof.negLE _ _ _ q1) :); have q25 := (Cash.Proof.hmul _ _ _ _ _ q21
                                               (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q22 q23 q24) :); have q29 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q25 q28 :); (Cash.Proof.hfalse q29 :)
                                             exact Classical.byContradiction q30))
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := rexp (j / 2)
   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q5 : ℝ := Nat.cast (m i)
   let q6 := rexp (i / 2)
   let q7 := q6⁻¹
   let q8 := Cash.Proof.pre q7 1 Cash.Proof.eps
   have q9 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q8)
   have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 (@Eq.refl Bool true)
   have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q5) (@Cash.Proof.normAtom ℝ q4 q7) q10
   let q12 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q13 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q12)
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q5 _ _ _ 1 q13) (@Eq.refl Bool true)
   have q15 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 q5 q6) q11) (@Cash.Proof.normAtom ℝ q4 q3) q14
   have q16 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q5 1 (Cash.Proof.pre q7 1 q12)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q5) (Cash.Proof.normNeg (amp m i * q3) _ _ q15 q16) (@Cash.Proof.ajs ℝ _ _ _)
   have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q20 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q21 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q20)
   have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q5) q19 q21
   have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 (@Cash.Rules.natNonneg ℝ q4 (m i))
   have q26 := fun (q24 : 0 < q7) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q7 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q7) q19 (@Cash.Proof.azr ℝ _ _)) q24
   let q28 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q29 := @Cash.Proof.cLeaf ℝ q4 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q6) q29
   let q31 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
   have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q30 (@Cash.Proof.azl ℝ q4 q31)
   have q34 := fun (q27 : q6 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 q27
   have q35 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 q6))
   have q37 := @Cash.Proof.cLeaf ℝ q4 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q38 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q6) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (exp_pos (i / 2))
   have q40 := fun (q36 : Cash.Proof.Holds Cash.Proof.Kind.ge q31) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q36 q38 q37)
   have q41 := Or.resolve_right (Or.imp q26 q34 (And.left q35)) q40
   have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 q6 _ q31 _ (@Cash.Proof.normAtom ℝ q4 q3) q30 (@Cash.Proof.ajs ℝ _ _ q31)) this
   have q43 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)
   have q44 := Cash.Proof.hadd _ _ _ _ _ q38 q42 (Cash.Proof.right0 _ _ _ _ _ q29 q43)
   have q45 := Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q23 q41 q10) q44 q14
   have q48 := @Cash.Proof.preR ℝ _ q6 q8 Cash.Proof.eps q8 1 (@Cash.Proof.epsR ℝ q4 q8)
   let q49 := Cash.Proof.pre q6 1 q8
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q5 q8 q28 q49 1 q48) (@Eq.refl Bool true)
   have q51 := Cash.Proof.mulR _ _ _ _ _ _ q50 q14 (@Cash.Proof.ajs ℝ _ _ _)
   have q55 := fun (q53 : q6 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q32 q53
   have q57 := @Cash.Proof.cLeaf ℝ q4 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q58 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q8)
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
   have q60 := @Cash.Proof.normMul ℝ _ q6 q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨1, 0, 0⟩ q49) (@Cash.Proof.normAtom ℝ q4 q6) (@Cash.Proof.normAtom ℝ q4 q7) q59
   have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (Cash.Proof.normNeg _ _ _ q60 q57) (@Cash.Proof.aj ℝ _ _ _)
   have q63 := fun (q56 : q6 * q7 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q61 q56
   have q66 := fun (q64 : Cash.Proof.Holds Cash.Proof.Kind.eq q31) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q31 _ _ q64 q38 q37)
   have q67 := Or.resolve_left (Or.imp q55 q63 (And.right (And.right q35))) q66
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q20) rfl
   have q69 := @Cash.Proof.preR ℝ _ q5 q49 Cash.Proof.eps q49 1 (@Cash.Proof.epsR ℝ q4 q49)
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q69 (@Eq.refl Bool true)
   let q71 := Cash.Proof.pre q5 1 q49
   have q72 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) (Cash.Proof.leaf ⟨0, 1, 0⟩ q71)
   have q73 := Cash.Proof.heqMul _ _ _ q67 (Cash.Proof.mulL _ _ _ _ _ _ q68 q70 q72)
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q71) (@Eq.refl Bool true)
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q20) rfl
   have q76 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q71) (Cash.Proof.leaf ⟨0, 1, 0⟩ q20)
   have q77 := Cash.Proof.heqMul _ _ _ q73 (Cash.Proof.mulL _ _ _ _ _ _ q74 q75 q76)
   have q80 := fun (q1 : ¬Nat.cast (m i) ≤ amp m i * q3) => have q18 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q17 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q46 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q18 q45
     (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); have q47 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q46 q41 q10 :);
     have q52 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q47 q42 q51 :); have q78 := (Cash.Proof.hadd _ _ _ _ _ q18 q77 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q20 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q79 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q52 q78 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q16 (@Cash.Proof.cLeaf ℝ _ q71 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q79 :)
   exact Classical.byContradiction q80)

def shifted (b : ℝ → Band) (i : ℝ) := shift (b i) i

structure Shapes (D : ℝ) (t : Finset ℝ) (b : ℝ → Band) : Prop where
  shelf : ∀ i ∈ insert 0 t, Shelf D (b i)
  close : ∀ i ∈ t, Close (b i) i

namespace Shapes

variable {b : ℝ → Band}

lemma ordered (h : Shapes D t b) (g : Gaps (2*D^2) t) :
    Ordered (shifted b) (insert 0 t) where
  ratio i hi := (h.shelf _ hi).shift_ratio i
  sep i hi j hj lt := ((h.shelf _ hi).far (h.shelf _ hj)
    (g.gap i hi j (g.next hi hj lt) lt)).1

lemma large (h : Shapes D t b) : 10 ≤ D := (h.shelf 0 (by simp)).large

lemma span_le (h : Shapes D t b) (g : Gaps L t) (stock : Stock M t m) :
    spanU (shifted b) m t ≤ D * M := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left stock.limit (by (set_option backward.isDefEq.respectTransparency false in
                                                                 let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                 have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                                                 have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 10) q3
                                                                 have q5 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                                                                 have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q4 q5
                                                                 have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 (large h)
                                                                 have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                 have q9 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨10, 0, 0⟩) rfl) q8
                                                                 have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre D 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q10
                                                                 have q12 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps))
                                                                 have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q11 q12
                                                                 have q15 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps))
                                                                 have q17 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                                                 have q18 := Cash.Proof.both _ _ _ _ _ _ _ q17 q10 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                 have q20 := fun (q1 : ¬0 ≤ D) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (Cash.Proof.negLE _ _ _ q1) :);
                                                                   have q16 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q9 q14 q15 :); have q19 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q16 q18 :); (Cash.Proof.hfalse q19 :)
                                                                 exact Classical.byContradiction q20)))
  unfold spanU
  (suffices q0 : ∀ (i : ℝ), (i ∈ insert 0 t) → @LE.le ℝ instPreorder.toLE (south (m i) (shifted b i)) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) D
     (amp m i)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Sums.self ℝ instField ℝ (Finset.sum (insert 0 t)) (sumSummator (insert 0 t)) (fun i => south (m i) (shifted b i)) True.intro
      exact @Sums.along _ _ _ _ _ LE.le false (sumLe (insert 0 t)) _ _ _ _ q1 (@Sums.mul_left ℝ _ ℝ _ _ D _ _ (@Sums.self ℝ _ ℝ _ _ _ True.intro)) True.intro q0))
  exact fun i hi => (h.shelf i hi).south_amp m (g.nn hi)

lemma span_lo (h : Shapes D t b) (stock : Stock M t m) :
    D⁻¹^3 ≤ spanU (shifted b) m t := by
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => south_nn (m i) (shifted b i))
    (Finset.mem_insert_self 0 t))
  rw [shifted,shift_zero]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q3 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q4 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q2) (@Cash.Proof.normOne ℝ q2) q3
   have q5 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q6 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q4 q5
   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast (m 0))) q6 (@Cash.Proof.ajs ℝ _ _ _)
   have q8 := @Cash.Proof.sendGap ℝ q2 ℕ (Cash.embeddingNat ℝ) 0 (m 0) rfl (Stock.low stock)
   have q9 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (Band.mu_pos (b 0))
   have q10 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Band.mu (b 0)) 1 Cash.Proof.eps)
   have q11 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q10 rfl
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast (m 0)) _ _ _ 1 q10) rfl
   have q13 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Band.mu (b 0)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast (m 0)) 1 (Cash.Proof.pre (Band.mu (b 0)) 1 Cash.Proof.eps)))
   have q14 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.certify _ _ _ _ q7 q8) q9 (Cash.Proof.mulL _ _ _ _ _ _ q11 q12 q13)
   have q15 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q2 (D⁻¹))
   have q16 := Cash.Proof.preB (D⁻¹) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
   have q18 := Cash.Proof.preB (D⁻¹) _ _ _ 2 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
   have q20 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q15 q17) (@Cash.Proof.normAtom ℝ q2 (D⁻¹)) q19
   have q21 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre D⁻¹ 3 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Band.mu (b 0))) (Cash.Proof.normNeg _ _ _ q20 q21) (@Cash.Proof.aj ℝ _ _ _)
   have q23 := congrFun' (@congrArg _ (Prop → Prop) _ _ Or (@eq_self ℝ 0)) (0 ∈ t)
   have q24 := Eq.trans (propext (@Finset.mem_insert ℝ decidableEq t 0 0)) (Eq.trans q23 (true_or (0 ∈ t)))
   have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 (Shelf.mu_lo (shelf h _ (of_eq_true q24)))
   have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast (m 0))) (@Cash.Proof.normAtom ℝ q2 (Band.mu (b 0))) q12
   have q27 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast (m 0)) 1 (Cash.Proof.pre (Band.mu (b 0)) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D⁻¹ 3 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (m 0)) 1 (Cash.Proof.pre (Band.mu (b 0)) 1 Cash.Proof.eps)))
   have q29 := Cash.Proof.normSub _ _ _ _ _ q20 (Cash.Proof.normNeg _ _ _ q26 q27) q28
   have q33 := fun (q1 : ¬D⁻¹ ^ 3 ≤ south (m 0) (b 0)) => have q30 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q29 (Cash.Proof.negLE _ _ _ q1) :); have q31 := (Cash.Proof.hadd _ _ _ _ _ q25 q30 (@Cash.Proof.left1 ℝ _ _ _ _ _ _
     (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q32 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q14 q31
     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q27 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q32 :)
   exact Classical.byContradiction q33)

end Shapes

section
variable (K : Type) [Field K] [NumberField K]

private lemma outrun (D M : ℝ) (hd : 10 ≤ D) :
    ∀ᶠ j in atTop, M * exp (j/2) * (2*j) <
      D⁻¹^3 / d K * (exp j * D⁻¹) := by
  have hd' : 0 < D := by (set_option backward.isDefEq.respectTransparency false in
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
                          have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 hd
                          have q15 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps))
                          have q16 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q9 q14 (Cash.Proof.right0 _ _ _ _ _ q10 q15)
                          have q17 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre D 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q19 := fun (q1 : ¬0 < D) => have q7 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (Cash.Proof.negLT _ _ _ q1) :); have q18 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q16 q17 :);
                            (Cash.Proof.hfalse q18 :)
                          exact Classical.byContradiction q19)
  let c := D⁻¹^3 / d K * D⁻¹
  have hc : 0 < c := by (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1 qi2
                         let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                         have q3 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q2 (D⁻¹))
                         have q4 := Cash.Proof.preB (D⁻¹) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                         have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4 rfl
                         have q6 := Cash.Proof.preB (D⁻¹) _ _ _ 2 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                         have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
                         have q8 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q3 q5) (@Cash.Proof.normAtom ℝ q2 (D⁻¹)) q7
                         let q9 := Cash.Proof.pre (d K)⁻¹ 1 Cash.Proof.eps
                         have q10 := Cash.Proof.preL (D⁻¹) _ _ _ 3 (@Cash.Proof.epsL ℝ q2 q9)
                         have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                         have q12 := Cash.Proof.normMul _ _ _ _ _ q8 (@Cash.Proof.normAtom ℝ q2 ((d K)⁻¹)) q11
                         have q13 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (D⁻¹ ^ 3) (d K)) q12
                         have q14 := Cash.Proof.preB (D⁻¹) _ _ _ 3 1 (@Cash.Proof.epsR ℝ q2 q9)
                         have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                         have q16 := Cash.Proof.normMul _ _ _ _ _ q13 (@Cash.Proof.normAtom ℝ q2 (D⁻¹)) q15
                         have q17 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre D⁻¹ 4 q9) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q16 q17) (@Cash.Proof.azl ℝ _ _)
                         have q21 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q2 D) (@Cash.Proof.normAtom ℝ q2 D) (@Cash.Proof.normAtom ℝ q2 (D⁻¹))
                         have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q23 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D⁻¹ 1 Cash.Proof.eps))
                         have q25 := fun (q20 : 0 < D⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q21 q22 q23) q20
                         let q27 := Cash.Proof.pre D 1 Cash.Proof.eps
                         have q28 := @Cash.Proof.cLeaf ℝ q2 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q28
                         have q30 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q27)
                         have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q29 q30
                         have q33 := fun (q26 : D ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q31 q26
                         have q34 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 D))
                         have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q37 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q27)
                         have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q36 q37
                         have q39 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q38 hd'
                         have q40 := @Cash.Proof.cLeaf ℝ q2 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q42 := fun (q35 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q27)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q35 q39 q40)
                         have q43 := Or.resolve_right (Or.imp q25 q33 (And.left q34)) q42
                         have q44 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q43 q43 q5) q43 q7
                         have q47 := fun (q45 : 0 < (d K)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ((d K)⁻¹)) q22 (@Cash.Proof.azr ℝ _ _)) q45
                         let q49 := Cash.Proof.pre (d K) 1 Cash.Proof.eps
                         have q50 := @Cash.Proof.cLeaf ℝ q2 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) q50
                         have q52 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q49)
                         have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q51 q52
                         have q55 := fun (q48 : d K ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q53 q48
                         have q56 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 (d K)))
                         have q58 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q49)
                         have q59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) q36 q58
                         have q60 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q59 (@d_pos _ _ qi2)
                         have q61 := @Cash.Proof.cLeaf ℝ q2 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q63 := fun (q57 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q49)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q57 q60 q61)
                         have q64 := Or.resolve_right (Or.imp q47 q55 (And.left q56)) q63
                         have q65 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q44 q64 q11
                         have q66 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q65 q43 q15
                         have q68 := fun (q1 : ¬0 < c) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 (Cash.Proof.negLT _ _ _ q1) :); have q67 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q19 q66
                           (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) :); (Cash.Proof.hfalse q67 :)
                         exact Classical.byContradiction q68)
  have tend : Tendsto (fun j => c * (exp (j/2) / (j/2))) atTop atTop := by
    have t := (tendsto_exp_div_pow_atTop 1).comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))
    simpa only [Function.comp_def, pow_one, id_eq] using t.const_mul_atTop hc
  filter_upwards [tend.eventually (eventually_gt_atTop (4*M)), eventually_gt_atTop 0]
    with j jh pos
  have : M * (2*j) < c * exp (j/2) := by
    rw [← mul_div_assoc, lt_div_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                          have q4 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                          have q5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q4
                                          let q6 := Cash.Proof.pre j 1 Cash.Proof.eps
                                          have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                          have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 j) q5 q7
                                          have q9 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                          have q10 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 j 2) q8) q9
                                          have q11 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 1⟩ q6)
                                          have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q10 q11
                                          have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                          have q15 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                                          have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 j) q14 q15
                                          have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 pos
                                          have q18 := Cash.Proof.hmul _ _ _ _ _ q17 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q7
                                          have q19 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                          have q21 := fun (q1 : ¬0 < j / 2) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (Cash.Proof.negLT _ _ _ q1) :);
                                            have q20 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q18 q19 :); (Cash.Proof.hfalse q20 :)
                                          exact Classical.byContradiction q21))] at jh
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := rexp (j / 2)
     let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q5 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre j 1 Cash.Proof.eps)
     have q6 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q5 rfl
     have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 j) q6
     have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL M _ _ _ 1 q5) rfl
     have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 M) q7 q8
     have q10 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q4 (D⁻¹))
     have q11 := Cash.Proof.preB (D⁻¹) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
     have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
     have q13 := Cash.Proof.preB (D⁻¹) _ _ _ 2 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
     have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
     have q15 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q10 q12) (@Cash.Proof.normAtom ℝ q4 (D⁻¹)) q14
     have q16 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (d K)⁻¹ 1 Cash.Proof.eps)
     have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (D⁻¹) _ _ _ 3 q16) rfl
     have q18 := Cash.Proof.normMul _ _ _ _ _ q15 (@Cash.Proof.normAtom ℝ q4 ((d K)⁻¹)) q17
     have q19 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (D⁻¹ ^ 3) (d K)) q18
     have q20 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (d K)⁻¹ 1 Cash.Proof.eps)
     have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB (D⁻¹) _ _ _ 3 1 q20) rfl
     have q22 := Cash.Proof.normMul _ _ _ _ _ q19 (@Cash.Proof.normAtom ℝ q4 (D⁻¹)) q21
     have q23 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q3 1 Cash.Proof.eps)
     have q24 := Cash.Proof.preL (D⁻¹) _ _ _ 4 (Cash.Proof.preL ((d K)⁻¹) _ _ _ 1 q23)
     have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 (@Eq.refl Bool true)
     have q26 := Cash.Proof.normMul _ _ _ _ _ q22 (@Cash.Proof.normAtom ℝ q4 q3) q25
     have q27 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre D⁻¹ 4 (Cash.Proof.pre (d K)⁻¹ 1 (Cash.Proof.pre q3 1 Cash.Proof.eps))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q28 := Cash.Proof.normSub _ _ _ _ _ q9 (Cash.Proof.normNeg _ _ _ q26 q27) (@Cash.Proof.ajs ℝ _ _ _)
     have q30 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre M 1 Cash.Proof.eps)
     have q31 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q30 rfl
     have q32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 4) (@Cash.Proof.normAtom ℝ q4 M) q31
     have q33 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q34 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q33
     have q35 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre j 1 Cash.Proof.eps)
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q35 rfl
     have q37 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 j) q34 q36
     have q38 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL M _ _ _ 1 q5) rfl
     have q39 := Cash.Proof.normMul _ _ _ _ _ q32 (Eq.trans (@Cash.Rules.div_rule ℝ q4 j 2) q37) q38
     have q40 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre M 1 (Cash.Proof.pre j 1 Cash.Proof.eps)) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q41 := Cash.Proof.normSub _ _ _ _ _ q26 (Cash.Proof.normNeg _ _ _ q39 q40) (@Cash.Proof.aj ℝ _ _ _)
     have q42 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q41 jh
     have q44 := fun (q1 : ¬M * (2 * j) < c * q3) => have q29 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 (Cash.Proof.negLT _ _ _ q1) :); have q43 := (Cash.Proof.hadd _ _ _ _ _ q29 q42 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
       (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q40 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q43 :)
     exact Classical.byContradiction q44)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := j / 2
   let q4 := rexp q3
   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q6 := Cash.Proof.preB q4 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
   have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (@Cash.Proof.normAtom ℝ q5 q4) q7
   let q9 := Cash.Proof.pre (rexp j) 1 Cash.Proof.eps
   have q10 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp j)) q10
   have q12 := Cash.Proof.normSub _ _ _ _ _ q8 q11 (@Cash.Proof.aj ℝ _ _ _)
   have q13 := @congrArg _ Prop _ _ (fun _a => rexp j = _a) (Eq.symm (exp_add q3 q3))
   have q14 := @FloorSemiring.instCharZero ℝ instRing.toSemiring partialOrder FloorRing.toFloorSemiring
   have q15 := @congrArg _ Prop _ _ (fun _a => rexp j = rexp _a) (@add_halves _ _ (@CharZero.NeZero.two _ _ q14) j)
   have q16 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q12 (Eq.mpr (id q13) (Eq.mpr (id q15) rfl))
   let q17 := Cash.Proof.pre q4 2 Cash.Proof.eps
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q17) rfl
   let q19 := (d K)⁻¹
   have q20 := Cash.Proof.preR q19 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q17)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) (⟨0, 1, 3⟩) (Cash.Proof.preR (D⁻¹) _ _ _ 4 q20) (@Eq.refl Bool true)
   let q22 := Cash.Proof.pre D⁻¹ 4 (Cash.Proof.pre q19 1 q17)
   have q23 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (Cash.Proof.leaf ⟨0, 1, 3⟩ q22)
   have q24 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
   have q25 := Cash.Proof.preR q19 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q9)
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) (Cash.Proof.preR (D⁻¹) _ _ _ 4 q25) (@Eq.refl Bool true)
   let q27 := Cash.Proof.pre D⁻¹ 4 (Cash.Proof.pre q19 1 q9)
   have q28 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) (Cash.Proof.leaf ⟨1, 0, 3⟩ q27)
   have q29 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q18 q21 q23) (Cash.Proof.mulR _ _ _ _ _ _ q24 q26 q28) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q30 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre q4 1 Cash.Proof.eps)
   have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL M _ _ _ 1 q30) rfl
   have q32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 M) (@Cash.Proof.normAtom ℝ q5 q4) q31
   have q33 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre j 1 Cash.Proof.eps)
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q33 rfl
   have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 j) q34
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.preL ℝ _ M _ _ _ 1 (@Cash.Proof.preL ℝ _ q4 _ _ _ 1 q33)) rfl
   have q37 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q5 (D⁻¹))
   have q38 := Cash.Proof.preB (D⁻¹) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
   have q40 := Cash.Proof.preB (D⁻¹) _ _ _ 2 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
   have q42 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q37 q39) (@Cash.Proof.normAtom ℝ q5 (D⁻¹)) q41
   have q43 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre q19 1 Cash.Proof.eps)
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (D⁻¹) _ _ _ 3 q43) rfl
   have q45 := Cash.Proof.normMul _ _ _ _ _ q42 (@Cash.Proof.normAtom ℝ q5 q19) q44
   have q46 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (D⁻¹ ^ 3) (d K)) q45
   have q47 := Cash.Proof.preL q19 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q9)
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB (D⁻¹) _ _ _ 3 1 q47) (@Eq.refl Bool true)
   have q49 := Cash.Proof.preR (D⁻¹) _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q9)
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
   have q51 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp j)) (@Cash.Proof.normAtom ℝ q5 (D⁻¹)) q50
   have q52 := @Cash.Proof.cLeaf ℝ q5 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q53 := @Cash.Proof.normNeg ℝ _ (D⁻¹ ^ 3 / d K * (rexp j * D⁻¹)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q27) (Cash.Proof.leaf ⟨0, 1, 0⟩ q27) (Cash.Proof.normMul _ _ _ _ _ q46 q51 q48) q52
   have q54 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q32 q35 q36) q53 (@Cash.Proof.aj ℝ _ _ _)
   have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q5 q27) (@Eq.refl Bool true)
   let q57 := Cash.Proof.pre M 1 (Cash.Proof.pre q4 1 (Cash.Proof.pre j 1 Cash.Proof.eps))
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q57) (@Eq.refl Bool true)
   have q59 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ q57) (Cash.Proof.leaf ⟨0, 1, 3⟩ q27)
   have q61 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (exp_pos q3)
   have q62 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre q19 1 Cash.Proof.eps)
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB (D⁻¹) _ _ _ 3 1 q62) rfl
   have q64 := Cash.Proof.normMul _ _ _ _ _ q46 (@Cash.Proof.normAtom ℝ q5 (D⁻¹)) q63
   have q65 := Cash.Proof.preL (D⁻¹) _ _ _ 4 (Cash.Proof.preL q19 _ _ _ 1 q30)
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 (@Eq.refl Bool true)
   have q67 := Cash.Proof.normMul _ _ _ _ _ q64 (@Cash.Proof.normAtom ℝ q5 q4) q66
   have q68 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre M 1 (Cash.Proof.pre j 1 Cash.Proof.eps)) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL M _ _ _ 1 q33) rfl
   have q70 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 M) q35 q69
   have q71 := Cash.Proof.normSub _ _ _ _ _ q67 (Cash.Proof.normNeg _ _ _ q70 q68) (@Cash.Proof.aj ℝ _ _ _)
   have q72 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q71 this
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.preR ℝ _ M _ _ _ 1 (@Cash.Proof.preL ℝ _ q4 _ _ _ 1 q33)) rfl
   have q74 := Cash.Proof.preR (D⁻¹) _ _ _ 4 (Cash.Proof.preR q19 _ _ _ 1 q6)
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 (@Eq.refl Bool true)
   have q76 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q22) (Cash.Proof.leaf ⟨0, 2, 0⟩ q57)
   have q77 := Cash.Proof.hmul _ _ _ _ _ q61 q72 (Cash.Proof.mulR _ _ _ _ _ _ q75 q73 q76)
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q57) rfl
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q22) (@Eq.refl Bool true)
   let q80 := Cash.Proof.leaf ⟨0, 1, 1⟩ q57
   let q81 := Cash.Proof.leaf ⟨1, 0, 3⟩ q22
   have q82 := Cash.Proof.mulL _ _ _ _ _ _ q78 q79 (@Cash.Proof.aj ℝ q5 q80 q81)
   have q83 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q77 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 3⟩) rfl) q82
   have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q17) rfl
   have q85 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
   have q86 := Cash.Proof.mulL _ _ _ _ _ _ q84 q85 (@Cash.Proof.aj ℝ _ _ _)
   have q87 := @Cash.Proof.aj ℝ q5 q81 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
   let q88 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
   have q89 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q80 q88) (Cash.Proof.node q81 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9))
   have q90 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q80 q88) q87 q89
   have q91 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q83 (Cash.Proof.heqMul _ _ _ q16 q86) q90
   have q94 := fun (q1 : ¬M * q4 * (2 * j) < D⁻¹ ^ 3 / d K * (rexp j * D⁻¹)) => have q55 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q54 (@Cash.Proof.negLT ℝ _ _ _ q1) :); have q60 := (Cash.Proof.hmul _ _ _ _ _ q55
     (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q58 q56 q59) :); have q92 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q60 q91 (@Cash.Proof.right0 ℝ _ _ _ _ _ _
     (@Cash.Proof.both ℝ _ _ _ q80 q88 _ _ _ (@Cash.Proof.cLeaf ℝ _ q57 _ _ (@Eq.refl Bool true)) (@Cash.Proof.aj ℝ _ _ q88) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q93 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
     (Cash.Proof.heqMul _ _ _ q16 q29) q92 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ q88 _ _ _ (@Cash.Proof.cLeaf ℝ _ q27 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q17 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.both ℝ _ _ _ q81 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q22 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q9 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) :);
     (Cash.Proof.hfalse q93 :)
   exact Classical.byContradiction q94)


lemma gearing (D M : ℝ) (hd : 10 ≤ D) :
    ∃ l : ℝ, ∀ {t m}, Gaps l t → Stock M t m →
      ∀ᶠ w in atTop,
        ∀ b : ℝ → Band, Shapes D t b →
        Ordered (shifted b) (insert 0 t) ∧
        ∀ j ∈ t, Ready K (shifted b) m (prior t j) j (cut j) (rate K (shifted b) m t) w := by
  obtain ⟨l,hl⟩ := eventually_atTop.1 ((outrun K D M hd).and (eventually_ge_atTop (2*D^2)))
  refine ⟨l, ?_⟩
  intro t m g stock
  have wide : ∀ᶠ w in atTop, ∀ j ∈ t, ∃ T ≤ exp w,
      Safe K (radix ((cut j).unram K) (orderTotal m (prior t j) j)) T := by
    rw [eventually_all_finset]
    intro j hj
    obtain ⟨T,hT⟩ := safe_exists (K := K) (radix_pos ((cut j).unram K) (orderTotal m (prior t j) j))
    filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop T)] with w hw
    exact ⟨T,hw,hT⟩
  filter_upwards [wide] with w hw b shape
  have ord := shape.ordered (g.mono (hl l le_rfl).2)
  refine ⟨ord, ?_⟩
  intro j hj
  have hj' : j ∈ insert 0 t := Finset.mem_insert_of_mem hj
  have dpos := d_pos K
  have rlo : D⁻¹^3 / d K ≤ rate K (shifted b) m t :=
    div_le_div_of_nonneg_right (shape.span_lo stock) dpos.le
  refine ⟨ord.subset (Finset.insert_subset hj' prior_sub), fun i => g.prior_lt hj,
    by (set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        let q2 := rate K (shifted b) m t
        let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
        let q4 := Cash.Proof.pre q2 1 Cash.Proof.eps
        have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q5
        have q7 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
        have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q6 q7
        have q11 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q3 D) (@Cash.Proof.normAtom ℝ q3 D) (@Cash.Proof.normAtom ℝ q3 (D⁻¹))
        have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
        have q13 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D⁻¹ 1 Cash.Proof.eps))
        have q15 := fun (q10 : 0 < D⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q11 q12 q13) q10
        let q17 := Cash.Proof.pre D 1 Cash.Proof.eps
        have q18 := @Cash.Proof.cLeaf ℝ q3 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 D) q18
        have q20 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
        have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q19 q20
        have q23 := fun (q16 : D ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 q16
        have q24 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 D))
        have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
        have q27 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨10, 0, 0⟩) rfl) q26
        have q28 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
        have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 10) q28
        have q30 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
        have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 D) q29 q30
        have q32 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q31 hd
        have q33 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17)
        have q34 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q27 q32 (Cash.Proof.right0 _ _ _ _ _ q28 q33)
        have q35 := @Cash.Proof.cLeaf ℝ q3 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q37 := fun (q25 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)) => have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 q34 q35 :); (Cash.Proof.hfalse q36 :)
        have q38 := Or.resolve_right (Or.imp q15 q23 (And.left q24)) q37
        have q39 := Cash.Proof.preB (D⁻¹) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
        have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
        have q41 := Cash.Proof.preB (D⁻¹) _ _ _ 2 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
        have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
        have q43 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q38 q38 q40) q38 q42
        have q46 := fun (q44 : 0 < (d K)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q12 (@Cash.Proof.azr ℝ _ _)) q44
        let q48 := Cash.Proof.pre (d K) 1 Cash.Proof.eps
        have q49 := @Cash.Proof.cLeaf ℝ q3 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (d K)) q49
        have q51 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q48)
        have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q50 q51
        have q54 := fun (q47 : d K ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q52 q47
        have q55 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 (d K)))
        have q57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
        have q58 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q48)
        have q59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (d K)) q57 q58
        have q60 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q59 dpos
        have q61 := @Cash.Proof.cLeaf ℝ q3 q48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q63 := fun (q56 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q48)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q56 q60 q61)
        have q64 := Or.resolve_right (Or.imp q46 q54 (And.left q55)) q63
        have q65 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (d K)⁻¹ 1 Cash.Proof.eps)
        have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (D⁻¹) _ _ _ 3 q65) rfl
        have q67 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q43 q64 q66
        have q68 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q3 (D⁻¹))
        have q69 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q68 q40) (@Cash.Proof.normAtom ℝ q3 (D⁻¹)) q42
        have q70 := Cash.Proof.normMul _ _ _ _ _ q69 (@Cash.Proof.normAtom ℝ q3 ((d K)⁻¹)) q66
        have q71 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (D⁻¹ ^ 3) (d K)) q70
        have q72 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre D⁻¹ 3 (Cash.Proof.pre (d K)⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q73 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) (Cash.Proof.normNeg _ _ _ q71 q72) (@Cash.Proof.ajs ℝ _ _ _)
        have q74 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q73 rlo
        have q75 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q67 q74 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q72 (@Cash.Proof.azl ℝ _ _))
        have q76 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q78 := fun (q1 : ¬0 < q2) => have q9 := (@Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q8 (Cash.Proof.negLT _ _ _ q1) :); have q77 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q75 q76 :); (Cash.Proof.hfalse q77 :)
        exact Classical.byContradiction q78), ?_, hw _ hj⟩
  intro p hp
  rw [shifted, shift_a]
  refine lt_of_le_of_lt ?_ ((hl _ (g.le hj)).1.trans_le ?_)
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 := orderTotal m (prior t j) j
     let q3 : ℝ := Nat.cast q2
     let q4 := log (Nat.cast p.val)
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q6 := rexp (j / 2)
     let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q8 := Cash.Proof.pre j 1 Cash.Proof.eps
     have q9 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q8) rfl
     have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 2) (@Cash.Proof.normAtom ℝ q7 j) q9
     let q11 := Cash.Proof.pre q4 1 Cash.Proof.eps
     have q12 := @Cash.Proof.cLeaf ℝ q7 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q12
     have q14 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
     have q15 := And.left (@Iff.mp _ _ (@Finset.mem_filter _ _ _ _ p) hp)
     have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q10 q13 q14) (cut_log q15)
     have q17 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
     have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q11) rfl
     have q19 := Cash.Proof.mulL _ _ _ _ _ _ q17 q18 (@Cash.Proof.aj ℝ _ _ _)
     have q20 := Cash.Proof.hmul _ _ _ _ _ q16 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q19
     have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
       (@Cash.Rules.natNonneg ℝ q7 q2)
     let q22 := Cash.Proof.pre q3 1 Cash.Proof.eps
     have q23 := Cash.Proof.preL j _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q22)
     have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 (@Eq.refl Bool true)
     have q25 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q11)
     have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q25 rfl
     let q27 := Cash.Proof.pre j 1 q22
     let q28 := Cash.Proof.pre q3 1 q11
     have q29 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q27) (Cash.Proof.leaf ⟨0, 1, 1⟩ q28)
     have q30 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q20 q21 (Cash.Proof.mulL _ _ _ _ _ _ q24 q26 q29)
     have q31 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q11)
     have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
     let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
     have q34 := @Cash.Proof.normMul ℝ _ q3 q4 q33 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (@Cash.Proof.normAtom ℝ q7 q3) (@Cash.Proof.normAtom ℝ q7 q4) q32
     have q35 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre q6 1 Cash.Proof.eps)
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL M _ _ _ 1 q35) rfl
     have q37 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 M) (@Cash.Proof.normAtom ℝ q7 q6) q36
     have q38 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q8)
     have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL M _ _ _ 1 q38) (@Eq.refl Bool true)
     let q40 := Cash.Proof.pre M 1 (Cash.Proof.pre q6 1 q8)
     have q41 := @Cash.Proof.cLeaf ℝ q7 q40 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q42 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q37 q10 q39) q41
     have q43 := Cash.Proof.normSub _ _ _ _ _ q34 q42 (@Cash.Proof.aj ℝ _ _ _)
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q28) (@Eq.refl Bool true)
     have q46 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q40) (@Eq.refl Bool true)
     have q47 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 1⟩ q28) (Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
     have q49 := @Cash.Proof.cLeaf ℝ q7 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q50 := Cash.Proof.leaf ⟨0, 1, 0⟩ q22
     have q51 := @Cash.Proof.normNeg ℝ _ q3 q33 q50 (@Cash.Proof.normAtom ℝ q7 q3) q49
     have q52 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre M 1 (Cash.Proof.pre q6 1 Cash.Proof.eps))) q50
     have q53 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q37 q51 q52) (order_le stock g hj)
     have q54 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q55 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
     have q56 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 j) q54 q55
     have q57 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q56 (Gaps.pos g _ hj)
     have q58 := @Cash.Proof.preR ℝ _ j q22 Cash.Proof.eps q22 1 (@Cash.Proof.epsR ℝ q7 q22)
     have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q58 (@Eq.refl Bool true)
     have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL M _ _ _ 1 q38) rfl
     have q61 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q40) (Cash.Proof.leaf ⟨0, 1, 0⟩ q27)
     have q62 := Cash.Proof.hmul _ _ _ _ _ q53 q57 (Cash.Proof.mulL _ _ _ _ _ _ q60 q59 q61)
     have q65 := fun (q1 : ¬q3 * q4 ≤ M * q6 * (2 * j)) => have q44 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q43 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q48 := (Cash.Proof.hmul _ _ _ _ _ q44 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl)
       (Cash.Proof.mulL _ _ _ _ _ _ q45 q46 q47) :); have q63 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q48 q62 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q40 _ _
       (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q64 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q30 q63 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q28 _ _
       (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q27 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q64 :)
     exact Classical.byContradiction q65)
  · gcongr
    · (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2
       let q2 := rate K (shifted b) m t
       let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
       have q5 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q4 D) (@Cash.Proof.normAtom ℝ q4 D) (@Cash.Proof.normAtom ℝ q4 (D⁻¹))
       have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
       have q7 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D⁻¹ 1 Cash.Proof.eps))
       have q9 := fun (q3 : 0 < D⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q5 q6 q7) q3
       let q11 := Cash.Proof.pre D 1 Cash.Proof.eps
       have q12 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 D) q12
       have q14 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
       have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q13 q14
       have q17 := fun (q10 : D ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 q10
       have q18 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 D))
       have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
       have q21 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨10, 0, 0⟩) rfl) q20
       have q22 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
       have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 10) q22
       have q24 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
       have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 D) q23 q24
       have q26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 hd
       have q27 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
       have q28 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q21 q26 (Cash.Proof.right0 _ _ _ _ _ q22 q27)
       have q29 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q31 := fun (q19 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)) => have q30 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q19 q28 q29 :); (Cash.Proof.hfalse q30 :)
       have q32 := Or.resolve_right (Or.imp q9 q17 (And.left q18)) q31
       have q33 := Cash.Proof.preB (D⁻¹) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
       have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
       have q35 := Cash.Proof.preB (D⁻¹) _ _ _ 2 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
       have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
       have q37 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q32 q32 q34) q32 q36
       have q40 := fun (q38 : 0 < (d K)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q6 (@Cash.Proof.azr ℝ _ _)) q38
       let q42 := Cash.Proof.pre (d K) 1 Cash.Proof.eps
       have q43 := @Cash.Proof.cLeaf ℝ q4 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q44 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (d K)) q43
       have q45 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q42)
       have q46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q44 q45
       have q48 := fun (q41 : d K ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q46 q41
       have q49 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 (d K)))
       have q51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
       have q52 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q42)
       have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (d K)) q51 q52
       have q54 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q53 dpos
       have q55 := @Cash.Proof.cLeaf ℝ q4 q42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q57 := fun (q50 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q42)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q50 q54 q55)
       have q58 := Or.resolve_right (Or.imp q40 q48 (And.left q49)) q57
       have q59 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (d K)⁻¹ 1 Cash.Proof.eps)
       have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (D⁻¹) _ _ _ 3 q59) rfl
       have q61 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q37 q58 q60
       have q62 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q4 (D⁻¹))
       have q63 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q62 q34) (@Cash.Proof.normAtom ℝ q4 (D⁻¹)) q36
       have q64 := Cash.Proof.normMul _ _ _ _ _ q63 (@Cash.Proof.normAtom ℝ q4 ((d K)⁻¹)) q60
       have q65 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (D⁻¹ ^ 3) (d K)) q64
       have q66 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre D⁻¹ 3 (Cash.Proof.pre (d K)⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (Cash.Proof.normNeg _ _ _ q65 q66) (@Cash.Proof.ajs ℝ _ _ _)
       have q68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q67 rlo
       have q69 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q70 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q69
       have q71 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
       have q72 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q70 q71
       have q76 := fun (q1 : ¬0 ≤ q2) => have q73 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q72 (Cash.Proof.negLE _ _ _ q1) :); have q74 := (Cash.Proof.hadd _ _ _ _ _ q68 q73 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q69
         (@Cash.Proof.azr ℝ _ _)) :); have q75 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q61 q74 q66 :); (Cash.Proof.hfalse q75 :)
       exact Classical.byContradiction q76)
    · exact (shape.shelf _ hj').lo

end

end OAI.NumberTheory.RankCircuits.DES
