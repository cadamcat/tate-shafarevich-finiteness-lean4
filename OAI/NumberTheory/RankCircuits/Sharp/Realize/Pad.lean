-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Realize.Fee

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Real

/-- Integer box for padding. -/
abbrev Pad (r : ℝ) := Set.Icc (-⌊r⌋) ⌊r⌋

namespace Pad

variable {r s g : ℝ} {K : Type} [Field K]

def of (z : ℤ) (h : |(z:ℝ)| ≤ r) : Pad r :=
  ⟨z, by constructor <;> (first
                          | (set_option backward.isDefEq.respectTransparency false in
                             let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                             let q3 : ℝ := Cash.Proof.pre |Int.cast z| 1 Cash.Proof.eps
                             have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (|Int.cast z|)) q4
                             have q6 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                             have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 r) q5 q6
                             have q8 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q7 h
                             have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Int.cast z) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Int.cast z)) q9
                             have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Int.cast z) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q12 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Int.cast z) 1 Cash.Proof.eps))
                             have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|Int.cast z|)) (Cash.Proof.normNeg _ _ _ q10 q11) q12
                             have q14 := And.right (@Cash.Rules.abs_rule ℝ q2 (Int.cast z))
                             have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (And.left (And.right q14))
                             have q16 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Int.cast ⌊r⌋)) q16
                             have q18 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q19 := Cash.Proof.both _ _ _ _ _ _ _ q18 q9 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                             have q20 := Cash.Proof.normNeg (Cash.Proof.node (Int.cast z) Cash.Proof.eps) _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Int.cast z)) (@Cash.Proof.normOne ℝ _)
                               (@Cash.Proof.ajs ℝ _ _ _)) q19
                             have q21 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                             have q22 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩
                               (Cash.Proof.pre (Int.cast z) 1 Cash.Proof.eps))
                             have q23 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.castIntNeg ℝ q2 ⌊r⌋) q17) q20 (Cash.Proof.right0 _ _ _ _ _ q21 q22)
                             have q26 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 r) q26
                             have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Int.cast ⌊r⌋)) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q27 (@Cash.Proof.aj ℝ _ _ _)
                             have q29 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q28 (And.right (Cash.Rules.realFloor r))
                             have q30 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))
                             have q31 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q32 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                             have q33 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q34 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                             have q35 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q31 q32) q33 q34
                             have q37 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q38 := Cash.Proof.both _ _ _ _ _ _ _ q37 q26 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                             have q40 := fun (q1 : ¬-⌊r⌋ ≤ z) => have q24 := (@Cash.Proof.sendGap ℝ q2 ℤ (Cash.embeddingInt ℝ) z (-⌊r⌋) rfl (Cash.Proof.negLE _ _ _ q1) :); have q25 := (Cash.Proof.hadd _ _ _ _ _ q15
                               (Cash.Proof.certify _ _ _ _ q23 q24) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) q9 (@Cash.Proof.azr ℝ _ _)) :);
                               have q36 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q25 q29 (Cash.Proof.right0 _ _ _ _ _ q35 q30) :); have q39 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q36 q38 :); (Cash.Proof.hfalse q39 :)
                             exact Classical.byContradiction q40)
                          | (set_option backward.isDefEq.respectTransparency false in
                             let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                             have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |Int.cast z| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (|Int.cast z|)) q3
                             have q5 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |Int.cast z| 1 Cash.Proof.eps))
                             have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 r) q4 q5
                             have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 h
                             have q8 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normAtom ℝ q2 (Int.cast ⌊r⌋)) (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ _ _)
                             have q9 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                             have q12 := Cash.Proof.normNeg (Cash.Proof.node (Int.cast ⌊r⌋) Cash.Proof.eps) _ _ q8 q11
                             have q13 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Int.cast z) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                             have q14 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Int.cast z) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                               (Int.cast ⌊r⌋) 1 Cash.Proof.eps))
                             have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Int.cast z)) q12 (Cash.Proof.right0 _ _ _ _ _ q13 q14)
                             have q17 := And.right (@Cash.Rules.abs_rule ℝ q2 (Int.cast z))
                             have q18 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Int.cast z) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Int.cast z)) q18
                             have q20 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |Int.cast z| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Int.cast z) 1 Cash.Proof.eps))
                             have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|Int.cast z|)) q19 q20
                             have q22 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 (And.left q17)
                             have q23 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 r) q23
                             have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Int.cast ⌊r⌋)) (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ _ _)) q24 (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                               (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                             have q26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 (And.right (Cash.Rules.realFloor r))
                             have q27 := Cash.Proof.hadd _ _ _ _ _ q22 q26 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                             have q28 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |Int.cast z| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))
                             have q29 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q30 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |Int.cast z| 1 Cash.Proof.eps))
                             have q31 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |Int.cast z| 1 Cash.Proof.eps))
                             have q32 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q29 q30) q18 q31
                             have q33 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q34 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))
                             have q35 := Cash.Proof.both _ _ _ _ _ _ _ q32 (Cash.Proof.right0 _ _ _ _ _ q33 q34) q28
                             have q37 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |Int.cast z| 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q38 := Cash.Proof.both _ _ _ _ _ _ _ q37 q23 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                             have q40 := fun (q1 : ¬z ≤ ⌊r⌋) => have q16 := (@Cash.Proof.sendGap ℝ q2 ℤ (Cash.embeddingInt ℝ) ⌊r⌋ z rfl (Cash.Proof.negLE _ _ _ q1) :); have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                               (Cash.Proof.certify _ _ _ _ q15 q16) q27 q35 :); have q39 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q36 q38 :); (Cash.Proof.hfalse q39 :)
                             exact Classical.byContradiction q40))⟩

lemma bound (x : Pad r) : |(x.1:ℝ)| ≤ r := by
  obtain ⟨x,l,u⟩ := x
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := And.intro l u
   let q3 := @Int.cast ℝ _ (@Subtype.val ℤ (fun x => x ∈ Pad r) (⟨x, q2⟩))
   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q6 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre |q3| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (|q3|)) q6
   let q8 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |q3| 1 Cash.Proof.eps)
   have q9 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Int.cast x) 1 Cash.Proof.eps)) q8
   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Int.cast x)) q7 q9
   have q12 := fun (q4 : |q3| = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q10 q4
   have q14 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Int.cast x) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Int.cast x)) q14
   have q16 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Int.cast x) 1 Cash.Proof.eps)) q8
   have q18 := fun (q13 : |q3| = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q15 q7 q16) q13
   have q19 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 q3))
   have q21 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 r) q21
   have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (|q3|)) q22 (@Cash.Proof.aj ℝ _ _ _)
   have q25 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Int.cast ⌊r⌋)) q25
   have q27 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps))
   have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 r) q26 q27
   have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 (And.left (Cash.Rules.realFloor r))
   have q32 := @Cash.Proof.sendCmp ℝ q5 ℤ (Cash.embeddingInt ℝ) Cash.Proof.Kind.ge x ⌊r⌋ u
   have q33 := Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Int.cast ⌊r⌋)) q15 (@Cash.Proof.ajs ℝ _ _ _)) q32
   have q34 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Int.cast x) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q35 := Cash.Proof.both _ _ _ _ _ _ _ q34 q25 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q39 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q40 := Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntNeg ℝ _ _) q26) q39
   have q41 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Int.cast x) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps))
   have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Int.cast x)) q40 q41
   have q43 := @Cash.Proof.sendCmp ℝ q5 ℤ (Cash.embeddingInt ℝ) Cash.Proof.Kind.ge (-⌊r⌋) x l
   have q47 := fun (q1 : ¬|q3| ≤ r) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23 (Cash.Proof.negLE _ _ _ q1) :); have q37 := (fun (q20 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre (Int.cast x) 1 Cash.Proof.eps)) q8)) => have q30 := (Cash.Proof.hadd _ _ _ _ _ q20 q29 (@Cash.Proof.aj ℝ _ _ _) :); have q31 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q24 q30 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@Cash.Proof.right1 ℝ _ _ q8 _ _ _ q6 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q33 q31 q35 :); (Cash.Proof.hfalse q36 :) :); have q46 := (fun (q38 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
     (Int.cast x) 1 Cash.Proof.eps)) q8)) => have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q24 (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q38 q29 (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@Cash.Proof.right1 ℝ _ _ q8 _ _ _ q6 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q45 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.certify _ _ _ _ q42 q43) q44 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q14 q25 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q45 :) :);
     (Or.elim (Or.imp q12 q18 (And.right q19)) q37 q46 :)
   exact Classical.byContradiction q47)

lemma ne (hr : 0 ≤ r) : Nonempty (Pad r) :=
  ⟨of 0 (by simpa)⟩

def read (K : Type) [Field K] (x : Pad r) : K := x.1

lemma inj [CharZero K] : Function.Injective (read (r := r) K) :=
  fun _ _ e => Subtype.ext (Int.cast_injective e)

def sub (x : Pad r) (y : Pad s) : Pad (r+s) :=
  of (x.1 - y.1) (by (set_option backward.isDefEq.respectTransparency false in
                      let q2 := y.val
                      let q3 : ℝ := Int.cast (x.val - q2)
                      let q4 := |q3|
                      let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      let q7 : ℝ := Cash.Proof.pre (Int.cast q2) 1 Cash.Proof.eps
                      have q8 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (Int.cast q2)) q8
                      let q10 : ℝ := Cash.Proof.pre (Int.cast x.val) 1 Cash.Proof.eps
                      let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                      let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                      have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Int.cast x.val)) q9 (@Cash.Proof.aj ℝ q6 q11 q12)
                      have q14 := Eq.trans (@Cash.Rules.castIntSub ℝ q6 x.val q2) q13
                      let q15 := Cash.Proof.pre q4 1 Cash.Proof.eps
                      have q16 := @Cash.Proof.cLeaf ℝ q6 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q16
                      let q18 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
                      let q19 := Cash.Proof.node q18 q11
                      have q20 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q11 q18) (@Cash.Proof.aj ℝ q6 q19 q12)
                      have q22 := fun (q5 : |q3| = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q14 q17 q20) q5
                      have q24 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q25 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q26 := Cash.Proof.both _ _ _ _ _ _ _ q24 q25 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                      let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                      let q28 := Cash.Proof.node q18 q27
                      have q29 := @Cash.Proof.aj ℝ q6 q28 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
                      have q30 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q27 q18) q29
                      have q31 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q14 q26) q17 q30
                      have q33 := fun (q23 : |q3| = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q31 q23
                      have q34 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q3))
                      have q36 := And.right (@Cash.Rules.abs_rule ℝ q6 (Int.cast x.val))
                      have q37 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q27 _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ q11 q27 (@Cash.Proof.normAtom ℝ q6 (Int.cast x.val)) q24)
                        (@Cash.Proof.ajs ℝ _ _ q27)) (And.left q36)
                      have q38 := And.right (@Cash.Rules.abs_rule ℝ q6 (Int.cast q2))
                      have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ q12 _ q9 q25) (@Cash.Proof.ajs ℝ _ _ _)) (And.left (And.right q38))
                      let q40 := Cash.Proof.pre s 1 Cash.Proof.eps
                      have q41 := @Cash.Proof.cLeaf ℝ q6 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q42 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q43 := Cash.Proof.both _ _ _ _ _ _ _ q41 q42 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                      have q44 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ r s _ _ _ (@Cash.Proof.normAtom ℝ _ r) (@Cash.Proof.normAtom ℝ _ s) (@Cash.Proof.ajs ℝ _ _ _)) q43
                      let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
                      have q46 := @Cash.Proof.aj ℝ q6 q45 (Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
                      have q47 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q45 (Cash.Proof.leaf ⟨0, 1, 0⟩ q40)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))
                      have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q44 (Cash.Proof.right0 _ _ _ _ _ q46 q47)
                      have q51 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre |Int.cast q2| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (|Int.cast q2|)) q51
                      have q53 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q40) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |Int.cast q2| 1 Cash.Proof.eps))
                      have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 s) q52 q53
                      have q55 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q54 (@bound s y)
                      let q56 : ℝ := Cash.Proof.pre |Int.cast x.val| 1 Cash.Proof.eps
                      have q57 := @Cash.Proof.cLeaf ℝ q6 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q58 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (|Int.cast x.val|)) q57
                      let q59 := Cash.Proof.leaf ⟨0, 1, 0⟩ q56
                      have q60 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps)) q59
                      have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 r) q58 q60
                      have q62 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q61 (@bound r x)
                      have q63 := Cash.Proof.hadd _ _ _ _ _ q55 q62 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ q59 _ _ _ (@Cash.Proof.ajs ℝ _ _ q59) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                      have q65 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q66 := @Cash.Proof.right1 ℝ _ q59 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |Int.cast q2| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |Int.cast q2| 1 Cash.Proof.eps)) Cash.Proof.z q59 q51
                        (@Cash.Proof.azr ℝ q6 q59)
                      have q67 := Cash.Proof.both _ _ _ _ _ _ _ q65 q66 (@Cash.Proof.azl ℝ q6 q59)
                      have q68 := Cash.Proof.both _ _ _ _ _ _ _ q8 q67 (@Cash.Proof.azl ℝ q6 q59)
                      have q69 := @Cash.Proof.cLeaf ℝ q6 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q70 := @Cash.Proof.right1 ℝ _ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q40) (Cash.Proof.leaf ⟨0, 1, 0⟩ q40) Cash.Proof.z q11 q69 (@Cash.Proof.azr ℝ q6 q11)
                      have q71 := @Cash.Proof.both ℝ _ q45 (Cash.Proof.leaf ⟨0, 1, 0⟩ q40) q18 (Cash.Proof.node q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q40)) Cash.Proof.z q11 q11 q16 q70 (@Cash.Proof.azl ℝ q6 q11)
                      have q72 := Cash.Proof.both _ _ _ _ _ _ _ q71 q68 (@Cash.Proof.aj ℝ q6 q11 q59)
                      have q77 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (Int.cast x.val)) q24
                      have q78 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q79 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q56) q11
                      have q80 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (|Int.cast x.val|)) (Cash.Proof.normNeg _ _ _ q77 q78) q79
                      have q81 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q80 (And.left (And.right q36))
                      have q82 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q12 _ (@Cash.Proof.normAtom ℝ q6 (|Int.cast q2|)) q9 (@Cash.Proof.ajs ℝ _ _ q12)) (And.left q38)
                      have q85 := @Cash.Proof.right1 ℝ _ q27 (Cash.Proof.leaf ⟨1, 0, 0⟩ q40) (Cash.Proof.leaf ⟨0, 1, 0⟩ q40) Cash.Proof.z q27 q69 (@Cash.Proof.azr ℝ q6 q27)
                      have q86 := @Cash.Proof.both ℝ _ q45 (Cash.Proof.leaf ⟨0, 1, 0⟩ q40) q18 (Cash.Proof.node q27 (Cash.Proof.leaf ⟨1, 0, 0⟩ q40)) Cash.Proof.z q27 q27 q16 q85 (@Cash.Proof.azl ℝ q6 q27)
                      have q87 := Cash.Proof.both _ _ _ _ _ _ _ q25 q67 (@Cash.Proof.azl ℝ q6 q59)
                      have q88 := Cash.Proof.both _ _ _ _ _ _ _ q86 q87 (@Cash.Proof.aj ℝ q6 q27 q59)
                      have q92 := fun (q1 : ¬q4 ≤ r + s) => have q49 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q48 (Cash.Proof.negLE _ _ _ q1) :); have q50 := (Cash.Proof.hadd _ _ _ _ _ q39 q49 (@Cash.Proof.right1 ℝ _ _ _ _ _ _
                        (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q75 := (fun (q35 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q19 q12)) =>
                        have q64 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q35 q63 (@Cash.Proof.both ℝ _ q19 q12 _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q18 q11 _ _ _ (@Cash.Proof.aj ℝ _ q11 _) (@Cash.Proof.aj ℝ _ q18 _))
                        (@Cash.Proof.aj ℝ _ q12 _) (@Cash.Proof.aj ℝ _ _ _)) :); have q73 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q50 q64 q72 :); have q74 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q37 q73
                        (@Cash.Proof.both ℝ _ q27 _ q11 q59 _ _ _ (@Cash.Proof.cLeaf ℝ _ q10 _ _ rfl) q57 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q74 :) :); have q83 := (Cash.Proof.hadd _ _ _ _ _ q82 q49
                        (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q12 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ q12 _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q91 := (fun (q76 : Cash.Proof.Holds Cash.Proof.Kind.eq
                        (Cash.Proof.node q28 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7))) => have q84 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q76 q63 (@Cash.Proof.both ℝ _ q28 _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q18 q27 _ _ _
                        (@Cash.Proof.aj ℝ _ q27 _) (@Cash.Proof.aj ℝ _ q18 _)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have q89 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q83 q84 q88 :);
                        have q90 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q81 q89 (@Cash.Proof.both ℝ _ q11 _ q27 q59 _ _ _ q24 q57 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q90 :) :);
                        (Or.elim (Or.imp q22 q33 (And.right q34)) q75 q91 :)
                      exact Classical.byContradiction q92))

lemma read_sub (x : Pad r) (y : Pad s) :
    read K (sub x y) = read K x - read K y :=
  Int.cast_sub ..

lemma integer {α : Type} (f : α → Pad (exp g)) :
    Integer g (read K ∘ f) :=
  fun a => ⟨_,rfl,bound (f a)⟩

def price (r : ℝ) := log (Nat.card (Pad r))

lemma price_eq (h : 0 ≤ r) : price r = log (2 * (⌊r⌋:ℝ) + 1) := by
  (set_option backward.isDefEq.respectTransparency false in
   let q1 := -⌊r⌋
   have q2 := @Finset.coe_Icc ℤ ConditionallyCompleteLattice.toConditionallyCompletePartialOrder.toPreorder Int.instLocallyFiniteOrder q1 ⌊r⌋
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 : ℝ := 2 * Int.cast ⌊r⌋ + 1
   have q5 := @congrArg _ Prop _ _ (fun _a => log (Nat.cast (Nat.card (Set.Elem _a))) = log q4) (Eq.symm q2)
   have q6 := @congrArg _ Prop _ _ (fun _a => log (Nat.cast (Nat.card _a)) = log q4) (@Finset.coe_sort_coe ℤ (Finset.Icc q1 ⌊r⌋))
   have q7 := @congrArg _ Prop _ _ (fun _a => log (Nat.cast _a) = log q4) (@Nat.card_eq_finsetCard ℤ (Finset.Icc q1 ⌊r⌋))
   let q9 : ℝ := Nat.cast (Finset.card (Finset.Icc q1 ⌊r⌋))
   let q11 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q12 := @Cash.Proof.epsL ℝ q11 (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps)
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q12 rfl
   have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q11 2) (@Cash.Proof.normAtom ℝ q11 (Int.cast ⌊r⌋)) q13
   have q15 := @Cash.Proof.ajs ℝ q11 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q16 := Cash.Proof.normAdd _ _ _ _ _ q14 (@Cash.Proof.normOne ℝ q11) q15
   have q17 := @Cash.Proof.cLeaf ℝ q11 (Cash.Proof.pre q9 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 q9) q17
   have q19 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q9 1 Cash.Proof.eps))
   have q21 := fun (q10 : Cash.Proof.cmp Cash.Proof.Kind.gt q9 q4) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q16 q18 q19) q10
   have q23 := @Cash.Proof.cLeaf ℝ q11 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q24 := @Cash.Proof.cLeaf ℝ q11 (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q25 := Cash.Proof.both _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q26 := @Cash.Proof.ajs ℝ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps)))
   have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q9) (Cash.Proof.normNeg _ _ _ q16 q25) q26
   have q28 := fun (q22 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q9) => Cash.Proof.certify _ _ _ _ q27 q22
   let q30 := ⌊r⌋ + 1
   have q31 := Eq.trans (@Cash.Rules.castIntAdd ℝ q11 ⌊r⌋ 1) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 (Int.cast ⌊r⌋)) (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntNum ℝ _ 1) (@Cash.Proof.normNat ℝ _ 1))
     (@Cash.Proof.ajs ℝ _ _ _))
   have q32 := @Cash.Proof.cLeaf ℝ q11 (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q33 := Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntNeg ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 (Int.cast ⌊r⌋)) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))) q32
   have q34 := @Cash.Proof.aLeaf ℝ q11 (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q35 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps))
   have q36 := Cash.Proof.normSub _ _ _ _ _ q31 q33 (Cash.Proof.left1 _ _ _ _ _ q34 q35)
   have q37 := Eq.trans (@Cash.Rules.castIntSub ℝ q11 q30 q1) q36
   have q38 := Cash.Proof.normSub _ _ _ _ _ q37 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Eq.trans ℝ _ q9 _ (@Cash.Rules.castIntNat ℝ _ _) (@Cash.Proof.normAtom ℝ q11 q9)) q17) q19
   have q40 := Eq.trans (@Cash.Rules.castIntNum ℝ q11 0) (@Cash.Proof.normNatZero ℝ q11)
   have q41 := Cash.Proof.normNeg _ _ _ q40 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 (Int.cast ⌊r⌋)) q41 (@Cash.Proof.azr ℝ _ _)
   have q43 := @Int.floor_nonneg ℝ instRing linearOrder instFloorRing r
   have q44 := @Cash.Proof.sendCmp ℝ q11 ℤ (Cash.embeddingInt ℝ) Cash.Proof.Kind.ge 0 ⌊r⌋ (Iff.mpr q43 h)
   have q45 := Eq.trans (@Cash.Rules.castIntAdd ℝ q11 ⌊r⌋ 1) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 (Int.cast ⌊r⌋)) (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntNum ℝ _ 1) (@Cash.Proof.normNat ℝ _ 1))
     (@Cash.Proof.ajs ℝ _ _ _))
   have q46 := @Cash.Proof.aLeaf ℝ q11 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q47 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps))
   have q48 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ q45 (@Cash.Proof.normOne ℝ q11) (Cash.Proof.left0 _ _ _ _ _ q46 q47)
   have q49 := @Cash.Proof.cLeaf ℝ q11 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q50 := @Cash.Proof.cLeaf ℝ q11 (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q51 := Cash.Proof.both _ _ _ _ _ _ _ q49 q50 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q52 := Cash.Proof.normNeg (Cash.Proof.node (Int.cast q30) Cash.Proof.eps) _ _ q48 q51
   have q53 := Eq.trans (@Cash.Rules.castIntNeg ℝ q11 ⌊r⌋) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 (Int.cast ⌊r⌋)) q50)
   have q54 := @Cash.Proof.aLeaf ℝ q11 (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q55 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps))
   have q56 := Cash.Proof.normSub _ _ _ _ _ q53 q52 (Cash.Proof.right1 _ _ _ _ _ q54 q55)
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q11 Cash.Proof.eps) rfl
   have q59 := @Cash.Proof.epsR ℝ q11 (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps)
   have q60 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) q59 rfl
   have q61 := Cash.Proof.mulL _ _ _ _ _ _ q58 q60 (@Cash.Proof.aj ℝ _ _ _)
   have q65 := fun (q39 : ¬q1 ≤ q30) => have q57 := (@Cash.Proof.sendGap ℝ q11 ℤ (Cash.embeddingInt ℝ) q30 q1 rfl (Cash.Proof.negLE _ _ _ q39) :); have q62 := (Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.certify _ _ _ _ q56 q57)
     (@Cash.Proof.hpos ℝ q11 (⟨1, 0, 1⟩) rfl) q61 :); have q63 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hpos ℝ q11 (⟨1, 0, 0⟩) rfl) q62 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q23 (@Cash.Proof.azl ℝ _ _)) :);
     have q64 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.certify _ _ _ _ q42 q44) q63 q50 :); (Cash.Proof.hfalse q64 :)
   have q66 := Int.card_Icc_of_le _ _ (Classical.byContradiction q65)
   have q67 := @Cash.Proof.sendCmp ℝ q11 ℤ (Cash.embeddingInt ℝ) Cash.Proof.Kind.eq (Nat.cast (Finset.card (Finset.Icc q1 ⌊r⌋))) (q30 - q1) q66
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q11 Cash.Proof.eps) rfl
   have q69 := @Cash.Proof.epsR ℝ q11 (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps)
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q69 rfl
   have q71 := Cash.Proof.mulL _ _ _ _ _ _ q68 q70 (@Cash.Proof.aj ℝ _ _ _)
   have q72 := @Cash.Proof.epsR ℝ q11 (Cash.Proof.pre q9 1 Cash.Proof.eps)
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q72 (@Eq.refl Bool true)
   have q74 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 1 Cash.Proof.eps))
   have q75 := Cash.Proof.heqMul _ _ _ (Cash.Proof.certify _ _ _ _ q38 q67) (Cash.Proof.mulL _ _ _ _ _ _ q71 q73 q74)
   have q77 := fun (q29 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 1, 0⟩ (Cash.Proof.pre q9 1 Cash.Proof.eps)))) => have q76 := (Cash.Proof.hadd _ _ _ _ _ q29 q75 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q25 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q11 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q76 :)
   have q80 := fun (q8 : ¬q9 = q4) => have q78 := (Or.resolve_left (Or.imp q21 q28 (Cash.Proof.neCases _ _ _ q8)) q77 :); have q79 := (Cash.Proof.hadd _ _ _ _ _ q78 (Cash.Proof.certify _ _ _ _ q38 q67) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q11 Cash.Proof.z)) q17 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q79 :)
   have q81 := @Eq.rec _ _ (fun x e_x => log q9 = log x) rfl _ (Classical.byContradiction q80)
   have q82 := Eq.mpr (id q5) (Eq.mpr (id q6) (Eq.mpr (id q7) q81))
   exact @id (price r = log q4) (id q82))

lemma nonneg (h : 0 ≤ r) : 0 ≤ price r := by
  have := Int.floor_nonneg.mpr h
  rw [price_eq h]; exact log_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                         have q4 := Eq.trans (@Cash.Rules.castIntNum ℝ q3 0) (@Cash.Proof.normNatZero ℝ q3)
                                         have q5 := Cash.Proof.normNeg _ _ _ q4 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                         have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Int.cast ⌊r⌋)) q5 (@Cash.Proof.azr ℝ _ _)
                                         have q7 := @Cash.Proof.sendCmp ℝ q3 ℤ (Cash.embeddingInt ℝ) Cash.Proof.Kind.ge 0 ⌊r⌋ this
                                         have q8 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps)
                                         have q9 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q8 rfl
                                         have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 (Int.cast ⌊r⌋)) q9
                                         have q11 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                         have q12 := Cash.Proof.normAdd _ _ _ _ _ q10 (@Cash.Proof.normOne ℝ q3) q11
                                         have q13 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q14 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                         have q15 := Cash.Proof.both _ _ _ _ _ _ _ q13 q14 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                         have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q12 q15) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q13 (@Cash.Proof.azl ℝ _ _))
                                         have q18 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps)
                                         have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) q18 rfl
                                         have q21 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Int.cast ⌊r⌋) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q23 := fun (q1 : @Not (@LE.le ℝ _ 1 (2 * Int.cast ⌊r⌋ + 1))) => have q17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                           have q20 := (Cash.Proof.hmul _ _ _ _ _ q17 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q19 :); have q22 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.certify _ _ _ _ q6 q7) q20 q21 :);
                                           (Cash.Proof.hfalse q22 :)
                                         exact Classical.byContradiction q23))

lemma upper (h : 1 ≤ g) : price (exp g) ≤ g + 2 := by
  rw [price_eq (exp_pos _).le]
  have e : 2 * (⌊exp g⌋:ℝ) + 1 ≤ 3 * exp g := by (set_option backward.isDefEq.respectTransparency false in
                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                  have q8 := fun (q1 : ¬2 * Int.cast ⌊rexp g⌋ + 1 ≤ 3 * rexp g) => have q4 : ((Int.cast ⌊rexp g⌋) : ℝ) ≤ (rexp g) := ((And.left (Cash.Rules.realFloor (rexp g))) :);
                                                    have q5 : ((g + 1) : ℝ) ≤ (rexp g) := ((add_one_le_exp g) :); have q6 : ((3 * rexp g) : ℝ) < (2 * Int.cast ⌊rexp g⌋ + 1) := ((not_le.mp q1) :);
                                                    (lt_irrefl _ (by linear_combination q4 + (1 / 2) * q5 + (1 / 2) * q6 + (1 / 2) * h : (0 : ℝ) < 0) :)
                                                  exact Classical.byContradiction q8)
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : ℝ := Int.cast ⌊rexp g⌋
   let q4 := log (2 * q3 + 1)
   let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q7 := Cash.Proof.pre q4 1 Cash.Proof.eps
   let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
   let q9 := Cash.Proof.pre (rexp g) 1 Cash.Proof.eps
   let q10 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ q9)) 1 Cash.Proof.eps
   let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   have q12 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ q9)
   let q13 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q13) rfl
   have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.normAtom ℝ q6 q3) q14
   have q16 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ q13) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q17 := Cash.Proof.normAdd _ _ _ _ _ q15 (@Cash.Proof.normOne ℝ q6) q16
   have q18 := Cash.L.linkGiven _ _ _ q17 (@Cash.Proof.normAtom ℝ q6 q4)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q9) rfl
   have q20 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨3, 0, 0⟩) rfl) q19 (@Cash.L.topD ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9))
   have q22 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl)
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
   let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   have q26 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q27 := Cash.Proof.left0 _ _ _ _ _ q26 (@Cash.Proof.azl ℝ q6 q25)
   have q30 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q30
   have q32 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
   have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q31 q32
   have q36 := @Cash.L.topD ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   let q39 := Cash.Proof.pre g 1 Cash.Proof.eps
   let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
   have q41 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q42 := Cash.Proof.left0 _ _ _ _ _ q41 (@Cash.Proof.azl ℝ q6 q40)
   have q44 := Cash.Proof.left0 _ _ _ _ _ q26 (@Cash.Proof.azl ℝ q6 q40)
   have q45 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q46 := @Cash.Proof.cLeaf ℝ q6 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q47 := Cash.Proof.both _ _ _ _ _ _ _ q45 q46 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q48 := @Cash.Proof.cLeaf ℝ q6 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q49 := Cash.Proof.both _ _ _ _ _ _ _ q26 q48 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q50 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ g _ q40 _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ q6) q45) (@Cash.Proof.ajs ℝ _ q40 _)) h
   have q51 := Cash.L.negD _ _ 6 q47 (Cash.L.negD _ _ 5 q49 (Cash.L.packD _ _ q50))
   have q53 := fun (q43 : Cash.L.D q40 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q40) (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) q44 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q43 q22 q51
     (@Cash.L.topD ℝ _ _) rfl
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q55 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q54 (Cash.L.negD _ _ 1 q45 q22)
   have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q39) rfl
   have q58 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q40
   have q60 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q61 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q62 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q40) 1 Cash.Proof.eps))
   have q63 := @Cash.L.topD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q40) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q65 := fun (q38 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q39)) 6) => have q59 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q56 q57 q58) q38 :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q40) (Cash.L.linkNeg _ _ _ q60 q41) q42 (Cash.Proof.left1 _ _ _ _ _ q61 q62) _ _ _ _
                                                          (Cash.L.refute _ _ q53) q55 q59 q63 (@Eq.refl Bool true) :)
   have q66 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q56 q57 q58) (Cash.L.refute _ _ q65)
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
   have q68 := Cash.Proof.mulL _ _ _ _ _ _ q56 q67 (@Cash.Proof.aj ℝ _ _ _)
   have q69 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)) q40
   have q70 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ g _ q40 _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.ajs ℝ _ q40 _))
     (@Cash.Proof.both ℝ _ _ q40 _ _ _ _ _ q41 q48 (@Cash.Proof.azl ℝ q6 Cash.Proof.z))) (@Cash.Proof.right0 ℝ _ _ _ q8 _ _ (@Cash.Proof.ajs ℝ _ q8 _) (@Cash.Proof.aj ℝ _ _ _))
   have q72 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q73 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q74 := Cash.Proof.both _ _ _ _ _ _ _ q72 q73 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q75 := Cash.Proof.both _ _ _ _ _ _ _ q74 q46 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q39) rfl
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
   have q79 := Cash.Proof.mulL _ _ _ _ _ _ q77 q78 (@Cash.Proof.aj ℝ _ _ _)
   have q80 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q7)) (Cash.Proof.leaf ⟨1, 0, 1⟩ q39)
   have q83 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q40)
   have q84 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q85 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q86 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q84 q85) q58
   have q87 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q88 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q40)) 1 Cash.Proof.eps))
   have q89 := @Cash.L.topD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q40)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg q8) 1 Cash.Proof.eps)))
   have q99 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q100 := Cash.Proof.both _ _ _ _ _ _ _ q45 q99 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q106 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q107 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
   have q108 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (rexp g)) q106 q107
   have q109 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q108 (And.left (Cash.L.Rules.exp g))
   have q110 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q111 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (rexp g)) q110
   have q112 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ q3 _ q25 _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normOne ℝ q6) (@Cash.Proof.ajs ℝ _ q25 _)) q111 (@Cash.Proof.aj ℝ _ _ _)
   have q113 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q112 (And.right (Cash.Rules.realFloor (rexp g)))
   have q114 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q25)
   have q115 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 (rexp g)) (@Cash.Proof.normAtom ℝ q6 (log (rexp g)))
   have q116 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q117 := @Cash.Proof.azr ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q25)
   have q118 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log (rexp g)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q119 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q25)) 1 Cash.Proof.eps))
   have q120 := @Cash.L.topD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q25)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log
     (rexp g)) 1 Cash.Proof.eps)))
   have q122 := fun (q105 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q25) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q114 q115 (Cash.Proof.left1 _ _ _ _ _ q116 q117)
     (Cash.Proof.left1 _ _ _ _ _ q118 q119) _ 1 1 _ q105 (Cash.L.packD _ _ q109) (Cash.L.packD _ _ q113) q120 (@Eq.refl Bool true)
   have q123 := Cash.L.negD _ _ _ (@Cash.Proof.both ℝ _ _ q25 _ _ _ _ _ q45 q30 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (Cash.L.refute _ _ q122)
   have q125 := fun (q103 : q3 ≤ -1) => have q104 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q3 _ _ _ (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ q6) q45) q31 (@Cash.Proof.aj ℝ _ _ _)) q103 :);
     have q124 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q104) q123 :); (Cash.L.botD _ q124 :)
   have q134 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q9) rfl
   have q135 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 3) (@Cash.Proof.normAtom ℝ q6 (rexp g)) q134
   have q136 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q137 := Cash.Proof.both _ _ _ _ _ _ _ q45 q136 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q138 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨3, 0, 0⟩ q9) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q13))
   have q139 := Cash.Proof.normSub _ _ _ _ _ q135 (Cash.Proof.normNeg _ _ _ q17 q137) q138
   have q140 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q139 e
   have q141 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
   have q142 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q143 := Cash.Proof.both _ _ _ _ _ _ _ q26 q142 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q144 := Cash.Proof.both _ _ _ _ _ _ _ q143 q141 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q145 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
   have q146 := Cash.Proof.both _ _ _ _ _ _ _ q137 q145 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q147 := Cash.L.negD _ _ 6 q146 (Cash.L.negD _ _ 5 q144 (Cash.L.packD _ _ q140))
   have q150 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q151 := Cash.Proof.both _ _ _ _ _ _ _ q73 q150 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q153 := @Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
   have q154 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q155 := Cash.L.log2Upper _ _ q60 (Cash.Proof.left1 _ _ _ _ _ q61 q154)
   have q156 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q157 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q158 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q157 rfl
   have q159 := Cash.Proof.mulL _ _ _ _ _ _ q156 q158 (@Cash.Proof.aj ℝ _ _ _)
   have q160 := Cash.L.posScaleD _ _ _ 1 q153 q159 (Cash.L.packD _ _ q155)
   have q161 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q160
   have q162 := @Cash.Proof.hpos ℝ q6 (⟨390494823550165620359, 0, 6249999999999⟩) rfl
   have q163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨390494823550165620359, 0, 6249999999999⟩) (⟨390494823550165620359, 0, 6249999999999⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q164 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨390494823550165620359, 0, 6249999999999⟩) (⟨0, 5633649377561, 62499⟩) q157 rfl
   have q165 := Cash.Proof.mulL _ _ _ _ _ _ q163 q164 (@Cash.Proof.aj ℝ _ _ _)
   have q166 := @Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
   have q167 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q168 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q169 := Cash.L.log2Lower _ _ q60 (Cash.Proof.left0 _ _ _ _ _ q167 q168)
   have q170 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q171 := Cash.Proof.both _ _ _ _ _ _ _ q167 q170 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q172 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q173 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q157 rfl
   have q174 := Cash.Proof.mulL _ _ _ _ _ _ q172 q173 (@Cash.Proof.aj ℝ _ _ _)
   have q175 := Cash.L.posScaleD _ _ _ 2 q166 q174 (Cash.L.negD _ _ 1 q171 (Cash.L.packD _ _ q169))
   have q176 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q177 := Cash.Proof.both _ _ _ _ _ _ _ q45 q176 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q178 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q177 q175)
   have q179 := @Cash.Proof.hpos ℝ q6 (⟨390494811050165620359, 0, 6249999999999⟩) rfl
   have q180 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨390494811050165620359, 0, 6249999999999⟩) (⟨0, 390494811050165620359, 6249999999999⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q181 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨390494811050165620359, 0, 6249999999999⟩) (⟨11267298557001, 0, 124999⟩) q157 rfl
   have q182 := Cash.Proof.mulL _ _ _ _ _ _ q180 q181 (@Cash.Proof.aj ℝ _ _ _)
   have q183 := @Cash.Proof.cLeaf ℝ q6 q39 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q184 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q185 := Cash.Proof.both _ _ _ _ _ _ _ q45 q184 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q186 := Cash.Proof.both _ _ _ _ _ _ _ q185 q183 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q188 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q39) rfl
   have q189 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
   have q190 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q8
   have q191 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
   have q192 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q54 q189 q190) q188 q191
   have q194 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨0, 390494811050165620359, 6249999999999⟩) (⟨0, 2, 0⟩) (⟨0, 390494823550165620359, 6249999999999⟩) rfl
   have q195 := Cash.Proof.right0 _ _ _ _ _ q194 (@Cash.Proof.aj ℝ _ _ q8)
   have q196 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨11267298557001, 0, 124999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
   have q197 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 390494823550165620359, 6249999999999⟩ Cash.Proof.eps) q8) (Cash.Proof.node (Cash.Proof.leaf ⟨11267298557001, 0, 124999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q39))
   have q199 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨390494823550165620359, 0, 6249999999999⟩) (⟨0, 390494823550165620359, 6249999999999⟩) rfl
   have q200 := Cash.Proof.right0 _ _ _ _ _ q199 (@Cash.Proof.azl ℝ q6 q8)
   have q201 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 5633649377561, 62499⟩) (⟨11267298557001, 0, 124999⟩) (⟨0, 198121, 124999⟩) rfl
   have q202 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 198121, 124999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
   have q203 := @Cash.Proof.aj ℝ q6 q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 198121, 124999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q39))
   have q204 := Cash.Proof.both _ _ _ _ _ _ _ q200 (Cash.Proof.right0 _ _ _ _ _ q201 q202) q203
   have q206 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
   have q207 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q208 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨125000, 0, 0⟩) q207 rfl
   have q209 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q210 := Cash.Proof.mLeaf _ _ _ (⟨198121, 0, 0⟩) (⟨1, 0, 0⟩) (⟨198121, 0, 0⟩) q209 rfl
   have q211 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 125000, 0⟩) (⟨125000, 0, 0⟩) rfl
   have q212 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨198121, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q213 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q206 q60 (@Cash.Proof.hpos ℝ q6 (⟨3, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q208 q210 (Cash.Proof.left0 _ _ _ _ _ q211 q212) (@Eq.refl Bool true)
   have q214 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨198121, 0, 0⟩) (⟨0, 198121, 0⟩) rfl
   have q215 := Cash.Proof.both _ _ _ _ _ _ _ q211 q214 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q216 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q217 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 124999⟩) (⟨1, 0, 0⟩) q216 rfl
   have q218 := Cash.Proof.mLeaf _ _ _ (⟨0, 198121, 0⟩) (⟨1, 0, 124999⟩) (⟨0, 198121, 124999⟩) q157 rfl
   have q219 := Cash.Proof.mulL _ _ _ _ _ _ q217 q218 (@Cash.Proof.aj ℝ _ _ _)
   have q220 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 124999⟩) rfl) q219 (Cash.L.negD _ _ 1 q215 (Cash.L.packD _ _ q213))
   have q221 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q222 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 198121, 124999⟩) (⟨198121, 0, 124999⟩) rfl
   have q223 := Cash.Proof.both _ _ _ _ _ _ _ q221 q222 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q224 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨198121, 0, 124999⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q223 q220)
   have q225 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log (rexp g)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q226 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log (rexp g))) q225
   have q227 := @Cash.Proof.aj ℝ q6 q40 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp g)) 1 Cash.Proof.eps))
   have q228 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 g) q226 q227
   have q229 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q228 (And.right (Cash.L.Rules.exp g))
   let q231 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log
     (rexp g)) 1 Cash.Proof.eps)) q11)
   have q232 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp g)) 1 Cash.Proof.eps))
   have q233 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q234 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
   have q235 := Cash.Proof.both _ _ _ _ _ _ _ q233 (Cash.Proof.left0 _ _ _ _ _ q118 q234) q234
   have q236 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q206 q115 q12 q134 q232 q235
   have q237 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨3, 0, 0⟩) rfl) q19 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q109))
   have q239 := fun (q230 : Cash.L.D q231 3) => Cash.L.orClash _ _ _ _ q236 q237 (@Cash.L.negD ℝ _ q231 _ 3 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q221 (@Cash.Proof.both ℝ _ _ q11 _ _ _ _ _ q225 q150 (@Cash.Proof.azl ℝ q6 Cash.Proof.z))
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q230)
   have q240 := @Cash.L.unpackD ℝ q6 q231 Cash.Proof.Kind.eq (Cash.L.refute _ _ q239)
   have q241 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q40 _ _ _ q40 q118 (@Cash.Proof.azr ℝ _ q40)) (@Cash.Proof.aj ℝ q6 q40 q11)
   have q242 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q40 q11)
   have q243 := Cash.Proof.hadd _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q229)) q240 (Cash.Proof.right1 _ _ _ _ _ q241 q242)
   have q244 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q224 q243 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q233 (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _))
   have q245 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ q11 q11 q222 (@Cash.Proof.right0 ℝ _ q40 q11 _ _ q11 q46 (@Cash.Proof.azl ℝ _ q11)) (@Cash.Proof.azl ℝ _ q11)) (@Cash.Proof.aj ℝ q6 q8 q11)
   have q248 := fun (q1 : ¬q4 ≤ g + 2) => have q71 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q70 (Cash.Proof.negLE _ _ _ q1) :); have q81 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q79 q76 q80) (Cash.L.negD _ _ 1 q75 (Cash.L.packD _ _ q71)) :); have q82 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q68 q57 q69) q81 :);
     have q91 := (fun (q37 : Cash.L.D q8 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q83 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q8) q86 (Cash.Proof.left1 _ _ _ _ _ q87 q88) _ _ _ _ q66 q37 q82 q89 (@Eq.refl Bool true) :);
     have q93 := (fun (q35 : Cash.L.D q25 4) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q18 (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) q16 (@Cash.Proof.azr ℝ q6 q8) _ _ _ _ (@Cash.L.topD ℝ _ _) q36 (@Cash.L.posScaleD ℝ _ q25 _ _ 4
     (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q23 q35) (Cash.L.refute _ _ q91) rfl :); have q95 := (fun (q29 : q3 = 0) => have q34 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q33 q29 :); have q94 := (Cash.L.intersect _ 4 3
     (Cash.L.packD _ _ q34) (Cash.L.negD _ _ _ q30 (Cash.L.refute _ _ q93)) :); (Cash.L.botD _ q94 :) :); have q128 := (fun (q28 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)) 1) =>
     have q102 := (fun (q97 : 1 ≤ q3) => have q98 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ q25 _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ q6) q45)
     (@Cash.Proof.ajs ℝ _ q25 _)) q97 :); have q101 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q98) (Cash.L.negD _ _ _ q100 q28) :); (Cash.L.botD _ q101 :) :); have q126 := (fun (q96 : 1 ≤ q3 ∨ q3 ≤ -1) => Or.elim q96 q102 q125 :);
     (Or.elim (Cash.L.Rules.intGap (⌊rexp g⌋)) q95 q126 :) :); have q130 := (fun (q24 : Cash.L.D q25 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q25) (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) q27
     (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q24 q22 (Cash.L.negD _ _ _ q100 (Cash.L.refute _ _ q128)) (@Cash.L.topD ℝ _ _) rfl :); have q131 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q23 (Cash.L.refute _ _ q130) :);
     have q133 := (fun (q21 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q13)) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q18 (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) q16
     (@Cash.Proof.azr ℝ q6 q8) _ 1 _ _ q21 q22 q131 (@Cash.L.topD ℝ q6 q8) rfl :); have q149 := (fun (q5 : Cash.L.D (Cash.Proof.node q8 q11) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q12 q18 (@Cash.Proof.left0 ℝ _ _ _ _ _ _
     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q13 _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.left0 ℝ _ _ _ q8 _ _ (@Cash.Proof.cLeaf ℝ _ q7 _ _ rfl)
     (@Cash.Proof.azl ℝ _ _)) _ _ 5 2 q20 (Cash.L.refute _ _ q133) q147 (@Cash.L.negD ℝ _ _ _ 1 (@Cash.Proof.both ℝ _ q8 q11 _ _ _ _ _ q73 (@Cash.Proof.cLeaf ℝ _ q10 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q5) rfl :);
     have q152 := (@Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q151 (Cash.L.refute _ _ q149)) :); have q187 := (@Cash.L.unpackD ℝ q6
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q7)) (Cash.Proof.leaf ⟨0, 1, 1⟩ q39)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q186 q81) :);
     have q193 := (Cash.Proof.hmul _ _ _ _ _ q187 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q192 :); have q198 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q178 q179 q182) q193
     (Cash.Proof.both _ _ _ _ _ _ _ q195 q196 q197) :); have q205 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q161 q162 q165) q198 q204 :);
     have q246 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q205 q244 q245 :); have q247 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q152 q246 (@Cash.Proof.both ℝ _ _ _ q8 q11 _ _ _ q84 (@Cash.Proof.cLeaf ℝ _ q10 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q247 :)
   exact Classical.byContradiction q248)

lemma grow (hr : 1 ≤ r) (hs : 1 ≤ s) :
    price (r+s) ≤ price s + 4*r/s := by
  rw [price_eq (by (set_option backward.isDefEq.respectTransparency false in
                    have q4 := fun (q1 : ¬0 ≤ r + s) => have q2 : ((r + s) : ℝ) < 0 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination hr + q2 + hs : (0 : ℝ) < 0) :)
                    exact Classical.byContradiction q4)), price_eq (by (set_option backward.isDefEq.respectTransparency false in
                                                                        have q4 := fun (q1 : ¬0 ≤ s) => have q2 : (s : ℝ) < 0 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination hs + q2 : (0 : ℝ) < 0) :)
                                                                        exact Classical.byContradiction q4)), ← sub_le_iff_le_add',
      ← log_div (by (set_option backward.isDefEq.respectTransparency false in
                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     have q7 := fun (q1 : @Not (@Ne ℝ (2 * Int.cast ⌊r + s⌋ + 1) 0)) => have q3 : ((r + s) : ℝ) < (Int.cast ⌊r + s⌋ + 1) := ((And.right (Cash.Rules.realFloor (r + s))) :);
                       have q4 : ((2 * Int.cast ⌊r + s⌋ + 1) : ℝ) = 0 := ((Classical.byContradiction q1) :); have q5 : ((2 * Int.cast ⌊r + s⌋ + 1) : ℝ) = 0 := ((Classical.byContradiction q1) :);
                       (lt_irrefl _ (by linear_combination q3 + hr + hs + (1 / 2) * q5 : (0 : ℝ) < 0) :)
                     exact Classical.byContradiction q7)) (by (set_option backward.isDefEq.respectTransparency false in
                                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                               have q7 := fun (q1 : @Not (@Ne ℝ (2 * Int.cast ⌊s⌋ + 1) 0)) => have q3 : (s : ℝ) < (Int.cast ⌊s⌋ + 1) := ((And.right (Cash.Rules.realFloor s)) :);
                                                                 have q4 : ((2 * Int.cast ⌊s⌋ + 1) : ℝ) = 0 := ((Classical.byContradiction q1) :); have q5 : ((2 * Int.cast ⌊s⌋ + 1) : ℝ) = 0 := ((Classical.byContradiction q1) :);
                                                                 (lt_irrefl _ (by linear_combination q3 + hs + (1 / 2) * q5 : (0 : ℝ) < 0) :)
                                                               exact Classical.byContradiction q7))]
  refine (log_le_sub_one_of_pos (by (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     let q3 : ℝ := Int.cast ⌊r + s⌋
                                     let q4 : ℝ := 2 * Int.cast ⌊s⌋ + 1
                                     let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                     have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                     have q7 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q6
                                     have q8 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normOne ℝ q5) (@Cash.Proof.ajs ℝ _ _ _)
                                     let q9 := Cash.Proof.pre s 1 Cash.Proof.eps
                                     have q10 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     let q11 := Cash.Proof.pre r 1 Cash.Proof.eps
                                     have q12 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q13 := Cash.Proof.both _ _ _ _ _ _ _ q10 q12 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                     have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ r s _ _ _ (@Cash.Proof.normAtom ℝ _ r) (@Cash.Proof.normAtom ℝ _ s) (@Cash.Proof.ajs ℝ _ _ _)) q13
                                     let q15 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                     let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
                                     let q17 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
                                     have q18 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q16 q17)
                                     have q19 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q16 q17) q18
                                     have q20 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q8 q14 q19) (And.right (Cash.Rules.realFloor (r + s)))
                                     have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                     have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q15) rfl
                                     have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
                                     have q24 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
                                     let q25 := Cash.Proof.leaf ⟨0, 2, 0⟩ q9
                                     have q26 := @Cash.Proof.aj ℝ q5 q25 (Cash.Proof.leaf ⟨0, 2, 0⟩ q11)
                                     let q27 := Cash.Proof.leaf ⟨2, 0, 0⟩ q15
                                     have q28 := @Cash.Proof.aj ℝ q5 q27 (Cash.Proof.node q25 (Cash.Proof.leaf ⟨0, 2, 0⟩ q11))
                                     have q29 := Cash.Proof.mulL _ _ _ _ _ _ q22 (Cash.Proof.mulL _ _ _ _ _ _ q23 q24 q26) q28
                                     have q30 := Cash.Proof.mulL _ _ _ _ _ _ q21 q29 (@Cash.Proof.aj ℝ _ _ _)
                                     have q31 := Cash.Proof.hmul _ _ _ _ _ q20 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q30
                                     have q32 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q32
                                     have q34 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                     have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 s) q33 q34
                                     have q36 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q35 hs
                                     have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                     have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
                                     have q39 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q9)
                                     have q40 := Cash.Proof.hmul _ _ _ _ _ q36 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q37 q38 q39)
                                     have q41 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ r _ _ _ _ (@Cash.Proof.normAtom ℝ _ r) q33 (@Cash.Proof.ajs ℝ _ _ _)) hr
                                     have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
                                     have q43 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q11)
                                     have q44 := Cash.Proof.hmul _ _ _ _ _ q41 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q37 q42 q43)
                                     have q45 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) rfl
                                     have q46 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ q9) (Cash.Proof.leaf ⟨2, 0, 0⟩ q11)
                                     have q47 := Cash.Proof.both _ _ _ _ _ _ _ q45 q46 (@Cash.Proof.aj ℝ _ _ _)
                                     have q48 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q40 q44 q47
                                     have q49 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) rfl
                                     have q50 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q27
                                     have q51 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q52 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q53 := Cash.Proof.both _ _ _ _ _ _ _ q51 q52 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                     have q54 := @Cash.Proof.left1 ℝ _ q27 (Cash.Proof.node q25 (Cash.Proof.leaf ⟨0, 2, 0⟩ q11)) (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q9) (Cash.Proof.leaf ⟨2, 0, 0⟩ q11)) Cash.Proof.z q27 q53
                                       (@Cash.Proof.azr ℝ q5 q27)
                                     have q55 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q31 q48 (Cash.Proof.both _ _ _ _ _ _ _ q49 q54 q50)
                                     have q56 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨3, 0, 0⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q57 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q27
                                     have q58 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q27 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
                                       ⟨1, 0, 0⟩ Cash.Proof.eps) q27) q56 q57
                                     have q59 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q7 q55 q58
                                     let q61 := q4⁻¹
                                     have q63 := fun (q60 : 0 < q61) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q61 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q61) (@Cash.Proof.normNeg ℝ _ _ _ _
                                       (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q60
                                     let q65 : ℝ := Cash.Proof.pre (Int.cast ⌊s⌋) 1 Cash.Proof.eps
                                     have q66 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q65) rfl
                                     have q67 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 (Int.cast ⌊s⌋)) q66
                                     let q68 := Cash.Proof.leaf ⟨2, 0, 0⟩ q65
                                     have q69 := @Cash.Proof.ajs ℝ q5 q68 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                     have q70 := Cash.Proof.normAdd _ _ _ _ _ q67 (@Cash.Proof.normOne ℝ q5) q69
                                     have q71 := @Cash.Proof.cLeaf ℝ q5 q65 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                     have q72 := Cash.Proof.both _ _ _ _ _ _ _ q32 q71 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                     have q73 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (Cash.Proof.normNeg _ _ _ q70 q72) (@Cash.Proof.azl ℝ _ _)
                                     have q75 := fun (q64 : q4 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q73 q64
                                     have q76 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q4))
                                     have q78 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ s _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Int.cast ⌊s⌋)) (@Cash.Proof.normOne ℝ q5)
                                       (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normNeg ℝ _ s _ _ (@Cash.Proof.normAtom ℝ q5 s) q10) (@Cash.Proof.aj ℝ _ _ _)) (And.right (Cash.Rules.realFloor s))
                                     have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q65) rfl
                                     have q80 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q68
                                     have q81 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q68) q25
                                     have q82 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q21 q79 q80) q23 q81
                                     have q83 := Cash.Proof.hmul _ _ _ _ _ q78 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q82
                                     have q84 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                     have q85 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) q68
                                     have q86 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q68 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
                                       ⟨3, 0, 0⟩ Cash.Proof.eps) q68) q84 q85
                                     have q87 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) q68) q25
                                     have q88 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) q83 (Cash.Proof.right0 _ _ _ _ _ q86 q87)
                                     have q89 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q88 q40 (@Cash.Proof.both ℝ _ _ q25 _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ q68 _ _ _ q56 (@Cash.Proof.aj ℝ _ _ q68)) q51
                                       (@Cash.Proof.azr ℝ _ _))
                                     have q91 := fun (q77 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 : Cash.Proof.Q } Cash.Proof.eps)
                                       (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 : Cash.Proof.Q } q65))) => have q90 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q77 q89 (@Cash.Proof.both ℝ _ _ _ _ q68 _ _ _
                                       (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q65 _ _ rfl) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q90 :)
                                     have q92 := Or.resolve_right (Or.imp q63 q75 (And.left q76)) q91
                                     let q93 := Cash.Proof.pre q61 1 Cash.Proof.eps
                                     have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q93) (@Eq.refl Bool true)
                                     have q95 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q93)
                                     have q96 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q95 (@Eq.refl Bool true)
                                     let q97 := Cash.Proof.pre q3 1 q93
                                     have q98 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q93) (Cash.Proof.leaf ⟨2, 0, 0⟩ q97)
                                     have q99 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q59 q92 (Cash.Proof.mulL _ _ _ _ _ _ q94 q96 q98)
                                     have q100 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q15) rfl
                                     have q101 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 q3) q100
                                     have q102 := @Cash.Proof.ajs ℝ q5 q27 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                     have q103 := @Cash.Proof.normAdd ℝ _ (2 * q3) 1 q27 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q27) q101 (@Cash.Proof.normOne ℝ q5) q102
                                     have q104 := Cash.Proof.normMul _ _ _ _ _ q103 (@Cash.Proof.normAtom ℝ q5 q61) (Cash.Proof.mulL _ _ _ _ _ _ q94 q96 q98)
                                     have q105 := @Cash.Proof.cLeaf ℝ q5 q93 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q106 := @Cash.Proof.cLeaf ℝ q5 q97 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                     have q107 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q93) (Cash.Proof.leaf ⟨2, 0, 0⟩ q97) (Cash.Proof.leaf ⟨0, 1, 0⟩ q93) (Cash.Proof.leaf
                                       ⟨0, 2, 0⟩ q97) Cash.Proof.z Cash.Proof.z Cash.Proof.z q105 q106 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                     have q108 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ q4) q104) q107
                                     have q109 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q108 (@Cash.Proof.azl ℝ _ _)
                                     have q112 := fun (q1 : ¬0 < (2 * q3 + 1) / q4) => have q110 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q109 (@Cash.Proof.negLT ℝ _ _ _ q1) :);
                                       have q111 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q99 q110 q107 :); (Cash.Proof.hfalse q111 :)
                                     exact Classical.byContradiction q112))).trans ?_
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : ℝ := Int.cast ⌊r + s⌋
   let q4 : ℝ := Int.cast ⌊s⌋
   let q5 := 2 * q4 + 1
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q8 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q7) q8
   let q10 := Cash.Proof.pre s 1 Cash.Proof.eps
   let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   have q12 := @Cash.Proof.ajs ℝ q7 q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 s) q9 q12
   have q14 := @Cash.Proof.certify _ q7 Cash.Proof.Kind.ge _ _ _ q13 hs
   have q15 := @Cash.Proof.cLeaf ℝ q7 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 s) q15
   have q17 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) (@Cash.Proof.normOne ℝ q7) (@Cash.Proof.ajs ℝ _ _ _)
   let q18 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   have q19 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q18
   let q20 := Cash.Proof.pre q4 1 Cash.Proof.eps
   let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
   have q22 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q18) q21
   have q23 := Cash.Proof.normSub _ _ _ _ _ q17 q16 (Cash.Proof.left0 _ _ _ _ _ q19 q22)
   have q24 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23 (And.right (Cash.Rules.realFloor s))
   have q25 := Cash.Proof.hadd _ _ _ _ _ q14 q24 (@Cash.Proof.right0 ℝ _ _ q21 _ _ q21 (@Cash.Proof.both ℝ _ _ q11 _ q18 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q15 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ q21))
   let q26 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q26) rfl
   have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 2) (@Cash.Proof.normAtom ℝ q7 q3) q27
   let q29 := Cash.Proof.leaf ⟨2, 0, 0⟩ q26
   have q30 := @Cash.Proof.ajs ℝ q7 q29 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q31 := Cash.Proof.normAdd _ _ _ _ _ q28 (@Cash.Proof.normOne ℝ q7) q30
   let q32 := q5⁻¹
   let q33 := Cash.Proof.pre q32 1 Cash.Proof.eps
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q33) (@Eq.refl Bool true)
   have q35 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q33)
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q35 (@Eq.refl Bool true)
   let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
   let q38 := Cash.Proof.pre q3 1 q33
   let q39 := Cash.Proof.leaf ⟨2, 0, 0⟩ q38
   have q40 := Cash.Proof.mulL _ _ _ _ _ _ q34 q36 (@Cash.Proof.aj ℝ q7 q37 q39)
   have q41 := Cash.Proof.normMul _ _ _ _ _ q31 (@Cash.Proof.normAtom ℝ _ _) q40
   have q42 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ q5) q41) q9 (@Cash.Proof.left0 ℝ _ q37 q39 _ _ _ (@Cash.Proof.ajs ℝ _ q37 _) (@Cash.Proof.aj ℝ _ _ q39))
   let q43 := Cash.Proof.pre r 1 Cash.Proof.eps
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q43) rfl
   have q45 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 4) (@Cash.Proof.normAtom ℝ q7 r) q44
   let q46 := Cash.Proof.pre s⁻¹ 1 Cash.Proof.eps
   have q47 := Cash.Proof.preL r _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q46)
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q47 rfl
   have q49 := Cash.Proof.normMul _ _ _ _ _ q45 (@Cash.Proof.normAtom ℝ q7 (s⁻¹)) q48
   have q50 := Eq.trans (@Cash.Rules.div_rule ℝ q7 (4 * r) s) q49
   have q51 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre r 1 q46) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q52 := Cash.Proof.normSub _ _ _ _ _ q42 (Cash.Proof.normNeg _ _ _ q50 q51) (@Cash.Proof.left1 ℝ _ _ q39 _ _ _ (@Cash.Proof.aj ℝ _ q39 _) (@Cash.Proof.aj ℝ _ _ _))
   let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
   have q55 := Cash.Proof.right0 _ _ _ _ _ q8 (@Cash.Proof.azl ℝ q7 q54)
   have q56 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ r _ q54 _ _ (@Cash.Proof.normAtom ℝ q7 r) q9 (@Cash.Proof.ajs ℝ _ q54 _)) hr
   have q57 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl) q56 q55
   have q59 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q60 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q46)
   have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (s⁻¹)) q59 q60
   have q63 := fun (q58 : 0 < s⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q61 q58
   have q65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q16 (@Cash.Proof.azl ℝ q7 q18)
   have q67 := fun (q64 : s ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q65 q64
   have q68 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 s))
   have q70 := @Cash.Proof.cLeaf ℝ q7 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q72 := fun (q69 : Cash.Proof.Holds Cash.Proof.Kind.ge q18) => have q71 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q69 (@Cash.Proof.hadd ℝ _ _ _ _ _ q11 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl) q14
     (@Cash.Proof.right0 ℝ _ _ q11 _ _ q11 q8 (@Cash.Proof.azl ℝ _ q11))) q70 :); (Cash.Proof.hfalse q71 :)
   have q73 := Or.resolve_right (Or.imp q63 q67 (And.left q68)) q72
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
   have q75 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q57 q73 q74
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 (Cash.Proof.pre r 1 q46)) rfl
   have q77 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q75 (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) q76
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q20) rfl
   have q80 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q33)
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q80 (@Eq.refl Bool true)
   let q82 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
   let q83 := Cash.Proof.pre q4 1 q33
   let q84 := Cash.Proof.leaf ⟨1, 0, 0⟩ q83
   have q85 := Cash.Proof.mulR _ _ _ _ _ _ q79 q81 (@Cash.Proof.ajs ℝ q7 q82 q84)
   have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preR q3 _ _ _ 1 q80) (@Eq.refl Bool true)
   let q87 := Cash.Proof.pre q3 1 q83
   let q88 := Cash.Proof.leaf ⟨2, 0, 0⟩ q87
   have q89 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.node q84 q82) q88
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q20) rfl
   have q93 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 2) (@Cash.Proof.normAtom ℝ q7 q4) q92
   let q94 := Cash.Proof.leaf ⟨2, 0, 0⟩ q20
   have q95 := @Cash.Proof.ajs ℝ q7 q94 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q96 := Cash.Proof.normAdd _ _ _ _ _ q93 (@Cash.Proof.normOne ℝ q7) q95
   have q97 := @Cash.Proof.cLeaf ℝ q7 q20 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q98 := Cash.Proof.both _ _ _ _ _ _ _ q8 q97 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q99 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) (Cash.Proof.normNeg _ _ _ q96 q98) (@Cash.Proof.azl ℝ _ _)
   have q101 := fun (q91 : q5 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q99 q91
   have q103 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q80 rfl
   have q104 := @Cash.Proof.aj ℝ q7 q37 (Cash.Proof.leaf ⟨2, 0, 0⟩ q83)
   have q105 := Cash.Proof.normMul _ _ _ _ _ q96 (@Cash.Proof.normAtom ℝ q7 q32) (Cash.Proof.mulL _ _ _ _ _ _ q34 q103 q104)
   have q106 := @Cash.Proof.cLeaf ℝ q7 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q107 := @Cash.Proof.cLeaf ℝ q7 q83 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   let q108 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
   have q109 := @Cash.Proof.both ℝ _ q37 (Cash.Proof.leaf ⟨2, 0, 0⟩ q83) q108 (Cash.Proof.leaf ⟨0, 2, 0⟩ q83) Cash.Proof.z Cash.Proof.z Cash.Proof.z q106 q107 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q110 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) (Cash.Proof.normNeg _ _ _ q105 q109) (@Cash.Proof.right0 ℝ _ q108 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q108) (@Cash.Proof.aj ℝ _ _ _))
   have q112 := fun (q102 : q5 * q32 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q110 q102
   have q113 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 q5))
   have q115 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q10) rfl
   let q117 := Cash.Proof.leaf ⟨2, 0, 0⟩ q10
   have q118 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q117
   have q119 := Cash.Proof.hmul _ _ _ _ _ q14 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q115 q116 q118)
   have q120 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   have q121 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q117
   have q122 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl) q119 (Cash.Proof.right0 _ _ _ _ _ q120 q121)
   have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q20) rfl
   have q124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q125 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q10) rfl
   have q126 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q10)
   have q127 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q10)) q94
   have q128 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q124 q125 q126) q123 q127
   have q129 := Cash.Proof.hmul _ _ _ _ _ q24 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q128
   have q130 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   have q131 := @Cash.Proof.cLeaf ℝ q7 q10 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q132 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q133 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q94
   have q134 := @Cash.Proof.right0 ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q10)) q94 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q117) (Cash.Proof.leaf
     ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q94) (Cash.Proof.both _ _ _ _ _ _ _ q130 q131 q132) q133
   have q135 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q122 q129 q134
   have q137 := fun (q114 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 : Cash.Proof.Q } Cash.Proof.eps)
     (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 : Cash.Proof.Q } q20))) => have q136 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q114 q135 (@Cash.Proof.both ℝ _ _ _ _ q94 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
     (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q20 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q136 :)
   have q138 := Or.resolve_left (Or.imp q101 q112 (And.right (And.right q113))) q137
   have q139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q26) rfl
   have q140 := @Cash.Proof.preR ℝ _ q3 q33 Cash.Proof.eps q33 1 (@Cash.Proof.epsR ℝ q7 q33)
   have q141 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q140 (@Eq.refl Bool true)
   let q142 := Cash.Proof.leaf ⟨0, 2, 0⟩ q38
   have q143 := Cash.Proof.mulL _ _ _ _ _ _ q139 q141 (@Cash.Proof.ajs ℝ q7 q29 q142)
   have q144 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q145 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q33) rfl
   have q146 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q108
   have q147 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q108 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q108 (Cash.Proof.node (Cash.Proof.leaf
     ⟨1, 0, 0⟩ Cash.Proof.eps) q108) q144 q145 q146
   have q148 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q108) (Cash.Proof.node q142 q29)
   have q149 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q83) (@Eq.refl Bool true)
   have q150 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q83)
   have q151 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) q150 (@Eq.refl Bool true)
   have q152 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨0, 2, 0⟩ q83) (Cash.Proof.leaf ⟨0, 4, 0⟩ q87)
   have q153 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q147 q143 q148) (Cash.Proof.mulR _ _ _ _ _ _ q149 q151 q152) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ q108 _ _ _ (@Cash.Proof.aj ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ q108)) (@Cash.Proof.left0 ℝ _ q142 q29 _ _ _ (@Cash.Proof.aj ℝ _ q142 _) (@Cash.Proof.aj ℝ _ _ q29)) (@Cash.Proof.aj ℝ _ _ _))
   have q156 := fun (q154 : s = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q65 q154
   let q158 := Cash.Proof.pre s 1 q46
   have q159 := @Cash.Proof.cLeaf ℝ q7 q158 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q160 := Cash.Proof.preL s _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q46)
   have q161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q160 rfl
   have q162 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 s) (@Cash.Proof.normAtom ℝ q7 (s⁻¹)) q161
   have q163 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) (Cash.Proof.normNeg _ _ _ q162 q159) (@Cash.Proof.aj ℝ _ _ _)
   have q165 := fun (q157 : s * s⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q163 q157
   have q168 := fun (q166 : Cash.Proof.Holds Cash.Proof.Kind.eq q18) => have q167 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q166 (@Cash.Proof.hadd ℝ _ _ _ _ _ q11 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl) q14
     (@Cash.Proof.right0 ℝ _ _ q11 _ _ q11 q8 (@Cash.Proof.azl ℝ _ q11))) q70 :); (Cash.Proof.hfalse q167 :)
   have q169 := Or.resolve_left (Or.imp q156 q165 (And.right (And.right q68))) q168
   have q170 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q171 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q158) rfl
   have q172 := Cash.Proof.mulL _ _ _ _ _ _ q170 q171 (@Cash.Proof.aj ℝ _ _ _)
   have q173 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.preR ℝ _ r q20 q46 _ 1 (@Cash.Proof.preR ℝ _ _ q20 _ q20 1 (@Cash.Proof.epsR ℝ q7 q20))) rfl
   let q174 := Cash.Proof.pre r 1 (Cash.Proof.pre s⁻¹ 1 q20)
   let q175 := Cash.Proof.leaf ⟨0, 4, 0⟩ q174
   have q176 := Cash.Proof.mulR _ _ _ _ _ _ q86 q173 (@Cash.Proof.aj ℝ q7 q88 q175)
   have q177 := Cash.Proof.mulR _ _ _ _ _ _ q85 q176 (@Cash.Proof.ajs ℝ _ _ _)
   have q180 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 3, 0⟩) rfl
   have q181 := @Cash.Proof.aLeaf ℝ q7 q87 (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   let q182 := Cash.Proof.leaf ⟨0, 2, 0⟩ q87
   have q183 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 3, 0⟩ Cash.Proof.eps) q182
   let q184 := Cash.Proof.leaf ⟨4, 0, 0⟩ q158
   let q185 := Cash.Proof.node q184 q108
   have q186 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q108 q184) (@Cash.Proof.aj ℝ q7 q185 q175)
   let q187 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 3, 0⟩ Cash.Proof.eps) q182
   let q188 := Cash.Proof.node q185 q175
   have q189 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q180 q181 q183) q186 (@Cash.Proof.aj ℝ q7 q187 q188)
   have q190 := @Cash.Proof.aLeaf ℝ q7 q83 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q191 := Cash.Proof.leaf ⟨0, 1, 0⟩ q83
   have q192 := Cash.Proof.left1 _ _ _ _ _ q190 (@Cash.Proof.aj ℝ q7 q142 q191)
   let q193 := Cash.Proof.node q142 q191
   let q194 := Cash.Proof.node q29 q82
   have q195 := Cash.Proof.both _ _ _ _ _ _ _ q192 (@Cash.Proof.aj ℝ q7 q29 q82) (@Cash.Proof.aj ℝ q7 q193 q194)
   have q196 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q187 q188) (Cash.Proof.node q193 q194)
   have q198 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q158) rfl
   have q199 := Cash.Proof.mulL _ _ _ _ _ _ q144 q198 (@Cash.Proof.aj ℝ _ _ _)
   have q200 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q7 q43) rfl
   have q201 := Cash.Proof.preR r _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q158)
   have q202 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q201 rfl
   let q203 := Cash.Proof.pre r 1 q158
   let q204 := Cash.Proof.leaf ⟨1, 0, 0⟩ q203
   have q205 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q43) q204
   have q206 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q158)) (Cash.Proof.node q204 (Cash.Proof.leaf ⟨0, 1, 0⟩ q43))
   have q207 := Cash.Proof.mulR _ _ _ _ _ _ q199 (Cash.Proof.mulL _ _ _ _ _ _ q200 q202 q205) q206
   have q208 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q209 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q7 q158) rfl
   have q210 := Cash.Proof.mulL _ _ _ _ _ _ q208 q209 (@Cash.Proof.aj ℝ _ _ _)
   have q211 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q203) (@Eq.refl Bool true)
   have q212 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q7 q43) rfl
   let q213 := Cash.Proof.leaf ⟨4, 0, 0⟩ q203
   let q214 := Cash.Proof.leaf ⟨0, 4, 0⟩ q43
   have q215 := Cash.Proof.mulL _ _ _ _ _ _ q211 q212 (@Cash.Proof.aj ℝ q7 q213 q214)
   let q216 := Cash.Proof.leaf ⟨0, 4, 0⟩ q158
   have q217 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q216) (Cash.Proof.node q213 q214)
   have q218 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q169 q207) (Cash.Proof.mulL _ _ _ _ _ _ q210 q215 q217)
   have q219 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q220 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q37
   have q221 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q10) rfl
   have q222 := Cash.Proof.preL s _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q33)
   have q223 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q222 rfl
   let q224 := Cash.Proof.pre s 1 q33
   let q225 := Cash.Proof.leaf ⟨0, 1, 0⟩ q224
   have q226 := Cash.Proof.mulR _ _ _ _ _ _ q221 q223 (@Cash.Proof.ajs ℝ q7 q11 q225)
   have q227 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q225
   let q228 := Cash.Proof.node q37 q11
   have q229 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q225) q228
   have q230 := Cash.Proof.both _ _ _ _ _ _ _ q227 (@Cash.Proof.aj ℝ q7 q37 q11) q229
   have q231 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q219 q34 q220) q226 q230
   have q232 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q38) (@Eq.refl Bool true)
   have q233 := Cash.Proof.preL s _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q38)
   have q234 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q233 rfl
   let q235 := Cash.Proof.pre s 1 q38
   let q236 := Cash.Proof.leaf ⟨0, 2, 0⟩ q235
   have q237 := Cash.Proof.mulL _ _ _ _ _ _ q232 q234 (@Cash.Proof.aj ℝ q7 q39 q236)
   have q238 := Cash.Proof.mulR _ _ _ _ _ _ q231 q237 (@Cash.Proof.aj ℝ _ _ _)
   have q239 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q88
   let q240 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q88
   have q241 := Cash.Proof.left0 _ _ _ _ _ q239 (@Cash.Proof.aj ℝ q7 q240 q225)
   let q242 := Cash.Proof.node q240 q225
   have q243 := Cash.Proof.left0 _ _ _ _ _ q241 (@Cash.Proof.aj ℝ q7 q242 q228)
   let q244 := Cash.Proof.node q39 q84
   let q245 := Cash.Proof.node q82 q236
   have q246 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q39 q84) (@Cash.Proof.ajs ℝ q7 q236 q82) (@Cash.Proof.aj ℝ q7 q244 q245)
   have q247 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q242 q228) (Cash.Proof.node q244 q245)
   have q248 := Cash.Proof.mulL _ _ _ _ _ _ q238 (Cash.Proof.mulR _ _ _ _ _ _ q85 q86 q89) (Cash.Proof.both _ _ _ _ _ _ _ q243 q246 q247)
   have q250 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) rfl
   have q251 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) q88
   let q252 := Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) q88
   have q253 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q88 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) q252 q250 q251
   have q254 := Cash.Proof.right0 _ _ _ _ _ q253 (@Cash.Proof.aj ℝ q7 q252 q225)
   let q255 := Cash.Proof.node q216 q37
   have q256 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q216 q37) (@Cash.Proof.aj ℝ q7 q255 q11)
   let q257 := Cash.Proof.node q252 q225
   let q258 := Cash.Proof.node q255 q11
   have q259 := Cash.Proof.both _ _ _ _ _ _ _ q254 q256 (@Cash.Proof.aj ℝ q7 q257 q258)
   let q260 := Cash.Proof.node q39 q213
   have q261 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q213 q39) (@Cash.Proof.aj ℝ q7 q260 q84)
   let q262 := Cash.Proof.node q214 q82
   have q263 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q214 q82) (@Cash.Proof.aj ℝ q7 q262 q236)
   let q264 := Cash.Proof.node q260 q84
   let q265 := Cash.Proof.node q262 q236
   have q266 := Cash.Proof.both _ _ _ _ _ _ _ q261 q263 (@Cash.Proof.aj ℝ q7 q264 q265)
   have q267 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q257 q258) (Cash.Proof.node q264 q265)
   have q269 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 r) (@Cash.Proof.normAtom ℝ q7 s) (@Cash.Proof.ajs ℝ q7 q54 q11)
   have q270 := @Cash.Proof.cLeaf ℝ q7 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q271 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) q270
   let q272 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
   have q273 := @Cash.Proof.aj ℝ q7 q11 (Cash.Proof.node q54 q272)
   have q274 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q54 q272) q273
   have q275 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q269 q271 q274) (And.left (Cash.Rules.realFloor (r + s)))
   have q276 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q43) rfl
   have q277 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q26) rfl
   have q278 := Cash.Proof.mulL _ _ _ _ _ _ q276 q277 (@Cash.Proof.aj ℝ _ _ _)
   let q279 := Cash.Proof.leaf ⟨0, 2, 0⟩ q26
   have q280 := @Cash.Proof.aj ℝ q7 q117 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q43) q279)
   have q281 := Cash.Proof.hmul _ _ _ _ _ q275 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q116 q278 q280)
   have q282 := Cash.Proof.hmul _ _ _ _ _ q56 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.mulL ℝ _ _ q54 _ _ _ _ q115 q276 (@Cash.Proof.aj ℝ _ _ _))
   have q283 := @Cash.Proof.aLeaf ℝ q7 q43 (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
   let q284 := Cash.Proof.leaf ⟨4, 0, 0⟩ q43
   have q285 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ q43) q279 (Cash.Proof.leaf ⟨2, 0, 0⟩ q43) q284 (Cash.Proof.node q284 q279) q283 (@Cash.Proof.aj ℝ q7 q284 q279)
   have q286 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q117) (Cash.Proof.node q284 q279)
   have q287 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q282 q281 (Cash.Proof.both _ _ _ _ _ _ _ q118 q285 q286)
   have q288 := @Cash.Proof.cLeaf ℝ q7 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q289 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q288
   have q290 := @Cash.Proof.normSub ℝ _ s q4 q11 q82 (Cash.Proof.node q11 q82) (@Cash.Proof.normAtom ℝ q7 s) q289 (@Cash.Proof.aj ℝ q7 q11 q82)
   have q291 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q290 (And.left (Cash.Rules.realFloor s))
   have q292 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q10) rfl
   have q293 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q222 rfl
   let q294 := Cash.Proof.leaf ⟨1, 0, 0⟩ q224
   have q295 := Cash.Proof.mulR _ _ _ _ _ _ q292 q293 (@Cash.Proof.ajs ℝ q7 q18 q294)
   have q296 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q233 rfl
   have q297 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (Cash.Proof.preR r _ _ _ 1 q160) rfl
   let q298 := Cash.Proof.leaf ⟨2, 0, 0⟩ q235
   let q299 := Cash.Proof.leaf ⟨0, 4, 0⟩ q203
   have q300 := Cash.Proof.mulR _ _ _ _ _ _ q296 q297 (@Cash.Proof.ajs ℝ q7 q298 q299)
   have q301 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q294 q18) (Cash.Proof.node q299 q298)
   have q302 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (Cash.Proof.preR q3 _ _ _ 1 q80) rfl
   have q303 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.preR ℝ _ r q20 q46 _ 1 (@Cash.Proof.preR ℝ _ _ q20 _ q20 1 (@Cash.Proof.epsR ℝ q7 q20))) rfl
   let q304 := Cash.Proof.leaf ⟨4, 0, 0⟩ q174
   have q305 := Cash.Proof.mulR _ _ _ _ _ _ q302 q303 (@Cash.Proof.aj ℝ q7 q182 q304)
   have q306 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q20) rfl
   have q307 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q80 rfl
   let q308 := Cash.Proof.node q191 q21
   have q309 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q37 q82 q21 q191 q308 q306 q307 (@Cash.Proof.ajs ℝ q7 q21 q191)
   have q310 := @Cash.Proof.ajs ℝ q7 q308 (Cash.Proof.node q182 q304)
   have q311 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q295 q300 q301) (Cash.Proof.mulR _ _ _ _ _ _ q309 q305 q310) (@Cash.Proof.both ℝ _ _ _ _ q308 _ _ _ (@Cash.Proof.both ℝ _ q294 q18 q182 q304 _ _ _
     (@Cash.Proof.ajs ℝ _ q294 q182) (@Cash.Proof.ajs ℝ _ q18 q304) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.both ℝ _ q299 q298 q191 q21 _ _ _ (@Cash.Proof.aj ℝ _ q299 q191) (@Cash.Proof.ajs ℝ _ q298 q21) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   let q312 := Cash.Proof.node q279 q21
   have q313 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q279 q21) (@Cash.Proof.aj ℝ q7 q284 q312)
   let q314 := Cash.Proof.node q284 q312
   have q315 := Cash.Proof.right0 _ _ _ _ _ q313 (@Cash.Proof.aj ℝ q7 q314 q298)
   let q316 := Cash.Proof.node q299 q191
   let q317 := Cash.Proof.node q314 q298
   have q318 := Cash.Proof.right1 _ _ _ _ _ q315 (@Cash.Proof.aj ℝ q7 q316 q317)
   have q319 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q182
   let q320 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q182
   have q321 := Cash.Proof.right0 _ _ _ _ _ q319 (@Cash.Proof.aj ℝ q7 q320 q294)
   have q322 := @Cash.Proof.aLeaf ℝ q7 q10 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q323 := Cash.Proof.node q304 q11
   have q324 := @Cash.Proof.right1 ℝ _ q304 q18 q117 q11 q323 q322 (@Cash.Proof.aj ℝ q7 q304 q11)
   let q325 := Cash.Proof.node q320 q294
   have q326 := Cash.Proof.both _ _ _ _ _ _ _ q321 q324 (@Cash.Proof.aj ℝ q7 q325 q323)
   have q327 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q325 q323) (Cash.Proof.node q316 q317)
   have q329 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q330 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q182 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q182 q329 (@Cash.Proof.azl ℝ q7 q182)
   have q331 := @Cash.Proof.right0 ℝ _ q320 q294 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q182 (Cash.Proof.node q182 q294) q330 (@Cash.Proof.aj ℝ q7 q182 q294)
   have q332 := @Cash.Proof.aLeaf ℝ q7 q10 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q333 := @Cash.Proof.right1 ℝ _ q304 q11 (Cash.Proof.leaf ⟨0, 2, 0⟩ q10) q18 (Cash.Proof.node q304 q18) q332 (@Cash.Proof.aj ℝ q7 q304 q18)
   have q334 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q182 q294) (Cash.Proof.node q304 q18)
   have q335 := @Cash.Proof.aLeaf ℝ q7 q20 (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
   have q336 := @Cash.Proof.aj ℝ q7 q279 (Cash.Proof.leaf ⟨3, 0, 0⟩ q20)
   let q337 := Cash.Proof.node q279 (Cash.Proof.leaf ⟨3, 0, 0⟩ q20)
   have q338 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q335 q336) (@Cash.Proof.aj ℝ q7 q284 q337)
   let q339 := Cash.Proof.node q284 q337
   have q340 := Cash.Proof.right0 _ _ _ _ _ q338 (@Cash.Proof.aj ℝ q7 q339 q298)
   have q341 := @Cash.Proof.aj ℝ q7 q316 (Cash.Proof.node q339 q298)
   have q342 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q331 q333 q334) (Cash.Proof.right1 _ _ _ _ _ q340 q341) (@Cash.Proof.aj ℝ _ _ _)
   have q344 := @Cash.Proof.cLeaf ℝ q7 q87 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q345 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
   have q346 := @Cash.Proof.left1 ℝ _ (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) q88 q182 Cash.Proof.z (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) q344 q345
   have q347 := @Cash.Proof.cLeaf ℝ q7 q224 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q348 := @Cash.Proof.both ℝ _ q252 q225 q182 q294 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) q346 q347 q345
   let q349 := Cash.Proof.node q255 q304
   have q350 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q255 q304) q15 (@Cash.Proof.azr ℝ q7 q349)
   have q351 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) q349
   have q352 := @Cash.Proof.cLeaf ℝ q7 q203 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q353 := @Cash.Proof.left1 ℝ _ q39 q213 q299 Cash.Proof.z q39 q352 (@Cash.Proof.azr ℝ q7 q39)
   have q354 := @Cash.Proof.cLeaf ℝ q7 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q355 := @Cash.Proof.both ℝ _ q260 q84 q299 q191 q39 Cash.Proof.z q39 q353 q354 (@Cash.Proof.azr ℝ q7 q39)
   have q356 := @Cash.Proof.cLeaf ℝ q7 q235 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q357 := @Cash.Proof.cLeaf ℝ q7 q43 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q358 := @Cash.Proof.aLeaf ℝ q7 q20 (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q359 := Cash.Proof.node q279 q94
   have q360 := @Cash.Proof.right1 ℝ _ q279 (Cash.Proof.leaf ⟨3, 0, 0⟩ q20) q82 q94 q359 q358 (@Cash.Proof.aj ℝ q7 q279 q94)
   have q361 := Cash.Proof.both _ _ _ _ _ _ _ q357 q360 (@Cash.Proof.azl ℝ q7 q359)
   have q362 := Cash.Proof.both _ _ _ _ _ _ _ q361 q356 (@Cash.Proof.azr ℝ q7 q359)
   have q363 := @Cash.Proof.both ℝ _ q264 q265 q316 (Cash.Proof.node q339 q298) q39 q359 (Cash.Proof.node q39 q359) q355 q362 (@Cash.Proof.aj ℝ q7 q39 q359)
   have q364 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q348 q350 q351) q363 (@Cash.Proof.aj ℝ _ _ _)
   have q366 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
   have q367 := Cash.Proof.left0 _ _ _ _ _ q366 (@Cash.Proof.azl ℝ q7 q182)
   have q368 := @Cash.Proof.cLeaf ℝ q7 q158 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q369 := @Cash.Proof.cLeaf ℝ q7 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q370 := @Cash.Proof.both ℝ _ q184 q108 q216 q37 Cash.Proof.z Cash.Proof.z Cash.Proof.z q368 q369 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q371 := @Cash.Proof.cLeaf ℝ q7 q174 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q372 := @Cash.Proof.both ℝ _ q185 q175 q255 q304 Cash.Proof.z Cash.Proof.z Cash.Proof.z q370 q371 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q373 := @Cash.Proof.both ℝ _ q187 q188 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) q349 q182 Cash.Proof.z q182 q367 q372 (@Cash.Proof.azr ℝ q7 q182)
   have q374 := @Cash.Proof.cLeaf ℝ q7 q38 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q375 := @Cash.Proof.left0 ℝ _ q142 q191 q39 Cash.Proof.z q191 q374 (@Cash.Proof.azl ℝ q7 q191)
   have q376 := @Cash.Proof.cLeaf ℝ q7 q26 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q377 := @Cash.Proof.aLeaf ℝ q7 q20 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   have q378 := Cash.Proof.both _ _ _ _ _ _ _ q376 q377 (@Cash.Proof.azl ℝ q7 q21)
   have q379 := @Cash.Proof.both ℝ _ q193 q194 q39 q359 q191 q21 q308 q375 q378 (@Cash.Proof.aj ℝ q7 q191 q21)
   have q380 := @Cash.Proof.both ℝ _ (Cash.Proof.node q187 q188) (Cash.Proof.node q193 q194) (Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) q349) (Cash.Proof.node q39 q359) q182 q308 (Cash.Proof.node q182 q308) q373 q379
     (@Cash.Proof.aj ℝ q7 q182 q308)
   have q383 := fun (q1 : ¬(2 * q3 + 1) / q5 - 1 ≤ 4 * r / s) => have q53 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q52 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q78 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q53 q77
     (@Cash.Proof.left1 ℝ _ _ _ _ q39 _ (@Cash.Proof.left1 ℝ _ q39 _ _ _ q39 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q39)) (@Cash.Proof.aj ℝ _ _ q39)) :);
     have q90 := (Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q25 q78 (Cash.Proof.mulR _ _ _ _ _ _ q85 q86 q89) :); have q178 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q25 q53 q177 :);
     have q179 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q169 q172) q178 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ q88 q175 _ _ _ (@Cash.Proof.aj ℝ _ _ q88) (@Cash.Proof.aj ℝ _ _ q175)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q197 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q138 q153) q179 (Cash.Proof.both _ _ _ _ _ _ _ q189 q195 q196) :);
     have q249 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q24 q78 q248 :); have q268 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q218 q249 (Cash.Proof.both _ _ _ _ _ _ _ q259 q266 q267) :);
     have q328 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q287 (Cash.Proof.hmul _ _ _ _ _ q291 q53 q311) (Cash.Proof.both _ _ _ _ _ _ _ q326 q318 q327) :);
     have q343 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q129 q328 q342 :); have q365 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q268 q343 q364 :);
     have q381 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q197 q365 q380 :); have q382 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q90 q381 (@Cash.Proof.both ℝ _ q88 _ q182 q308 _ _ _ q344
     (@Cash.Proof.both ℝ _ q84 q82 q191 q21 _ _ _ q354 (@Cash.Proof.cLeaf ℝ _ q20 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q382 :)
   exact Classical.byContradiction q383)

open Barrier

lemma compact_cost (hg : 1 ≤ g) :
    fee (-exp (32*g)) * price (exp g) ≤ exp (-g) := by
  refine (mul_le_mul (cheap (exp_pos _)) (upper hg) (nonneg (exp_pos _).le)
    (by positivity)).trans ?_
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
   let q3 := rexp (32 * g)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q7 := q3⁻¹
   let q8 := Cash.Proof.pre q7 1 Cash.Proof.eps
   let q9 := Cash.Proof.leaf ⟨2, 0, 0⟩ q8
   let q10 := Cash.Proof.pre g 1 Cash.Proof.eps
   let q11 := Cash.Proof.pre q7 1 q10
   let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
   let q13 := Cash.Proof.node q9 q12
   let q14 := Cash.Proof.pre (Cash.L.Lg q13) 1 Cash.Proof.eps
   let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   let q16 := Cash.Proof.pre (log (rexp (-g))) 1 Cash.Proof.eps
   let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
   let q18 := Cash.Proof.node q15 q17
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q8) (@Eq.refl Bool true)
   have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q11) rfl
   let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
   let q22 := Cash.Proof.leaf ⟨1, 0, 1⟩ q11
   have q23 := @Cash.Proof.mulL ℝ _ q21 q22 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q9 q12 q13 q19 q20 (@Cash.Proof.aj ℝ q6 q9 q12)
   let q24 := Cash.Proof.node q21 q22
   have q25 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q23 (@Cash.L.topD ℝ q6 q24)
   have q26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left
     (Cash.L.Rules.exp (-g)))
   let q27 := Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q27) rfl
   have q29 := Cash.Proof.mulL _ _ _ _ _ _ q20 q28 (@Cash.Proof.aj ℝ _ q12 _)
   have q30 := @Cash.Proof.aj ℝ q6 q9 (Cash.Proof.node q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q27))
   have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q8) (@Eq.refl Bool true)
   have q32 := @Cash.Proof.normMul ℝ _ 1 q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q21 q21 (@Cash.Proof.normOne ℝ q6) (@Cash.Proof.normAtom ℝ q6 q7) q31
   have q33 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q10)
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
   let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   have q36 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q35 q21 q9 q12 q13 q19 q34 (@Cash.Proof.aj ℝ q6 q9 q12)
   have q37 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 1 q3) q32) (@Cash.Proof.normAdd ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.ajs ℝ _ _ _)) q36
   have q38 := @Cash.Proof.cLeaf ℝ q6 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (rexp (-g))) q38
   have q40 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ _ q12 _) q30
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q8) rfl
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q11) rfl
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q27) rfl
   have q45 := Cash.Proof.mulL _ _ _ _ _ _ q43 q44 (@Cash.Proof.aj ℝ _ q22 _)
   have q46 := @Cash.Proof.aj ℝ q6 q21 (Cash.Proof.node q22 (Cash.Proof.leaf ⟨0, 1, 1⟩ q27))
   have q52 := @Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
   have q53 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q54 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q55 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q56 := Cash.L.log2Upper _ _ q53 (Cash.Proof.left1 _ _ _ _ _ q54 q55)
   have q57 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q58 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q58 rfl
   have q60 := Cash.Proof.mulL _ _ _ _ _ _ q57 q59 (@Cash.Proof.aj ℝ _ _ _)
   have q61 := Cash.L.posScaleD _ _ _ 1 q52 q60 (Cash.L.packD _ _ q56)
   have q62 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q61
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2010126851, 0, 0⟩) (⟨2010126851, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨2010126851, 0, 0⟩) (⟨0, 2900000000, 0⟩) q58 rfl
   have q65 := Cash.Proof.mulL _ _ _ _ _ _ q63 q64 (@Cash.Proof.aj ℝ _ _ _)
   have q66 := Cash.Proof.hmul _ _ _ _ _ q62 (@Cash.Proof.hpos ℝ q6 (⟨2010126851, 0, 0⟩) rfl) q65
   let q68 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q35
   let q69 := Cash.Proof.pre (Cash.L.Lg q68) 1 Cash.Proof.eps
   let q70 := Cash.Proof.leaf ⟨0, 1, 0⟩ q69
   let q71 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q70) q35
   have q72 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q73 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q35
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q10) rfl
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q8) rfl
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q33 rfl
   have q79 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q10) q21 q21 q22 q24 q77 q78 (@Cash.Proof.aj ℝ q6 q21 q22)
   have q81 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q3))
   have q83 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q84 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q7) q83 (@Cash.Proof.azr ℝ q6 q21)
   have q89 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q90 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q89
   have q91 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
   have q92 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q90 q91
   have q94 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (32 * g)))
   have q96 := fun (q88 : q3 ≤ 0) => have q93 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q92 q88 :); have q95 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q93) (Cash.L.negD _ _ 1 q89 (Cash.L.packD _ _ q94)) :); (Cash.L.botD _ q95 :)
   have q97 := fun (q80 : Cash.L.D q21 6) => have q87 := (fun (q82 : 0 < q7) => have q85 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q84 q82 :); have q86 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q85) q80 :);
     (Cash.L.botD _ q86 :) :); (Or.elim (And.left q81) q87 q96 :)
   have q100 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 (rexp (-g))) (@Cash.Proof.normAtom ℝ q6 (log (rexp (-g))))
   have q101 := @Cash.Proof.cLeaf ℝ q6 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q102 := @Cash.Proof.left1 ℝ _ q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q27) (Cash.Proof.leaf ⟨1, 0, 0⟩ q27) Cash.Proof.z q12 q101 (@Cash.Proof.azr ℝ q6 q12)
   have q103 := Cash.Proof.left1 _ _ _ _ _ q102 (@Cash.Proof.aj ℝ q6 q9 q12)
   have q104 := @Cash.Proof.cLeaf ℝ q6 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q105 := Cash.Proof.left1 _ _ _ _ _ q104 (@Cash.Proof.azr ℝ q6 q15)
   have q111 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q35
   have q112 := @Cash.Proof.cLeaf ℝ q6 q69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q113 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   let q114 := Cash.Proof.leaf ⟨1, 0, 0⟩ q69
   have q115 := @Cash.Proof.left1 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q70 q114 Cash.Proof.z (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q112 q113
   have q119 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q10) rfl
   have q120 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 32) (@Cash.Proof.normAtom ℝ q6 g) q119
   let q121 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
   have q122 := @Cash.Proof.cLeaf ℝ q6 q121 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q123 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q3)) q122
   let q124 := Cash.Proof.leaf ⟨0, 1, 0⟩ q121
   have q125 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨32, 0, 0⟩ q10) q124
   have q126 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q120 q123 q125) (And.right (Cash.L.Rules.exp (32 * g)))
   have q127 := @Cash.Proof.cLeaf ℝ q6 q121 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q128 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   let q129 := Cash.Proof.leaf ⟨1, 0, 0⟩ q121
   have q130 := @Cash.Proof.both ℝ _ q124 (Cash.Proof.leaf ⟨32, 0, 0⟩ q10) q129 (Cash.Proof.leaf ⟨0, 32, 0⟩ q10) Cash.Proof.z Cash.Proof.z Cash.Proof.z q127 q128 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q131 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q129 (Cash.Proof.leaf ⟨0, 32, 0⟩ q10)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q130 (Cash.L.packD _ _ q126))
   have q132 := @Cash.Proof.aLeaf ℝ q6 q10 (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 31, 0⟩) rfl
   let q133 := Cash.Proof.node q129 q70
   have q134 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q133
   have q135 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q70 q129) q134
   let q136 := Cash.Proof.leaf ⟨0, 31, 0⟩ q10
   have q137 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q133) q136
   let q140 := Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps
   let q141 := Cash.Proof.leaf ⟨0, 1, 0⟩ q140
   let q142 := Cash.Proof.node (Cash.Proof.node q15 q70) q141
   have q148 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q140) rfl
   have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q14) (@Eq.refl Bool true)
   have q150 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q69) (@Eq.refl Bool true)
   let q151 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   have q152 := Cash.Proof.mulL _ _ _ _ _ _ q149 q150 (@Cash.Proof.aj ℝ q6 q151 q114)
   let q153 := Cash.Proof.leaf ⟨1, 0, 0⟩ q140
   have q154 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q151 q114) q153
   let q156 := Cash.Proof.node q151 q129
   have q157 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q129 q151) q112 (@Cash.Proof.azr ℝ q6 q156)
   have q158 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q156
   let q159 := Cash.Proof.node q153 q136
   have q160 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q156) q159
   have q161 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q157 q158) (@Cash.Proof.ajs ℝ q6 q136 q153) q160
   have q163 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨2010126851, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2010126852, 0, 0⟩) rfl
   have q164 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨2010126852, 0, 0⟩ Cash.Proof.eps) q156
   have q165 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q156 (Cash.Proof.leaf ⟨2010126851, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2010126852, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
     ⟨2010126852, 0, 0⟩ Cash.Proof.eps) q156) q163 q164
   have q166 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 2900000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q159
   have q167 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨2010126852, 0, 0⟩ Cash.Proof.eps) q156) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2900000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q159)
   have q169 := @Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
   have q170 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q171 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q172 := Cash.L.log2Lower _ _ q53 (Cash.Proof.left0 _ _ _ _ _ q170 q171)
   have q173 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q174 := Cash.Proof.both _ _ _ _ _ _ _ q170 q173 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q175 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q176 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q58 rfl
   have q177 := Cash.Proof.mulL _ _ _ _ _ _ q175 q176 (@Cash.Proof.aj ℝ _ _ _)
   have q178 := Cash.L.posScaleD _ _ _ 2 q169 q177 (Cash.L.negD _ _ 1 q174 (Cash.L.packD _ _ q172))
   have q179 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q180 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q181 := Cash.Proof.both _ _ _ _ _ _ _ q179 q180 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q182 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q181 q178)
   have q183 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2010126822, 0, 0⟩) (⟨0, 2010126822, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q184 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨2010126822, 0, 0⟩) (⟨2900000000, 0, 0⟩) q58 rfl
   have q185 := Cash.Proof.mulL _ _ _ _ _ _ q183 q184 (@Cash.Proof.aj ℝ _ _ _)
   have q186 := Cash.Proof.hmul _ _ _ _ _ q182 (@Cash.Proof.hpos ℝ q6 (⟨2010126822, 0, 0⟩) rfl) q185
   have q187 := @Cash.Proof.cLeaf ℝ q6 q140 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q188 := Cash.Proof.both _ _ _ _ _ _ _ q127 q187 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q189 := @Cash.Proof.cLeaf ℝ q6 q140 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q190 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q3⁻¹)) q189
   have q191 := @Cash.Proof.normSub ℝ _ (-log q3) (log q3⁻¹) q124 q141 (Cash.Proof.node q124 q141) q123 q190 (@Cash.Proof.aj ℝ q6 q124 q141)
   have q192 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q191 (And.right (And.right (Cash.L.Rules.inv q3)))
   have q193 := @Cash.L.negD ℝ _ (Cash.Proof.node q124 q141) (Cash.Proof.node q129 q153) 4 q188 (Cash.L.packD _ _ q192)
   have q194 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q129 q153) Cash.Proof.Kind.eq q193
   have q195 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q121) (@Eq.refl Bool true)
   have q196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q140) rfl
   have q197 := @Cash.Proof.mulL ℝ _ q129 q153 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q124 q141 (Cash.Proof.node q124 q141) q195 q196 (@Cash.Proof.aj ℝ q6 q124 q141)
   have q198 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q199 := Cash.Proof.both _ _ _ _ _ _ _ q179 q198 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q200 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q201 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q202 := Cash.Proof.both _ _ _ _ _ _ _ q200 q201 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q203 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ g _ q35 _ _ (@Cash.Proof.normAtom ℝ q6 g) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ q6) q179) (@Cash.Proof.ajs ℝ _ q35 _)) hg
   have q204 := Cash.L.negD _ _ 6 q199 (Cash.L.negD _ _ 5 q202 (Cash.L.packD _ _ q203))
   have q205 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q35) Cash.Proof.Kind.ge q204
   have q206 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨30, 0, 0⟩) (⟨0, 30, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q207 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨30, 0, 0⟩) (⟨30, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q10) rfl
   have q208 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 30, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨30, 0, 0⟩ q10)
   have q209 := Cash.Proof.hmul _ _ _ _ _ q205 (@Cash.Proof.hpos ℝ q6 (⟨30, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q206 q207 q208)
   have q210 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 g) q201
   have q211 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) q17
   have q212 := @Cash.Proof.cLeaf ℝ q6 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q213 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log (rexp (-g)))) q212
   have q214 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q210 q213 q211) (And.right (Cash.L.Rules.exp (-g)))
   have q215 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ q17 q35 _ _ _ _ q198 q104 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (Cash.L.packD _ _ q214)
   let q216 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
   have q217 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q35 q216) Cash.Proof.Kind.eq q215
   have q218 := @Cash.Proof.aLeaf ℝ q6 q10 (⟨30, 0, 0⟩) (⟨1, 0, 0⟩) (⟨31, 0, 0⟩) rfl
   have q219 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨31, 0, 0⟩ q10) q216
   let q220 := Cash.Proof.node (Cash.Proof.leaf ⟨31, 0, 0⟩ q10) q216
   have q221 := @Cash.Proof.right0 ℝ _ q35 q216 (Cash.Proof.leaf ⟨30, 0, 0⟩ q10) (Cash.Proof.leaf ⟨31, 0, 0⟩ q10) q220 q218 q219
   have q222 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 30, 0⟩ Cash.Proof.eps) q220
   have q223 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q209 q217 (Cash.Proof.left1 _ _ _ _ _ q221 q222)
   have q224 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q194 q197) q223 (@Cash.Proof.both ℝ _ q124 q141 _ q220 _ _ _ (@Cash.Proof.ajs ℝ _ q124 _) (@Cash.Proof.aj ℝ _ q141 q220) (@Cash.Proof.aj ℝ _ _ _))
   have q225 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨0, 2010126822, 0⟩) (⟨0, 30, 0⟩) (⟨0, 2010126852, 0⟩) rfl
   have q226 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 2010126852, 0⟩ Cash.Proof.eps) q124
   have q227 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 30, 0⟩ Cash.Proof.eps) q124 (Cash.Proof.leaf ⟨0, 2010126822, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2010126852, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 2010126852, 0⟩ Cash.Proof.eps) q124) q225 q226
   let q228 := Cash.Proof.node q141 q220
   have q229 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨2900000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q228
   have q230 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2010126852, 0⟩ Cash.Proof.eps) q124) (Cash.Proof.node (Cash.Proof.leaf ⟨2900000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q228)
   have q231 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q186 q224 (Cash.Proof.both _ _ _ _ _ _ _ q227 q229 q230)
   have q232 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨2010126852, 0, 0⟩) (⟨0, 2010126852, 0⟩) rfl
   have q233 := @Cash.Proof.left1 ℝ _ q151 q129 q124 Cash.Proof.z q151 q122 (@Cash.Proof.azr ℝ q6 q151)
   have q234 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨2010126852, 0, 0⟩ Cash.Proof.eps) q156 (Cash.Proof.leaf ⟨0, 2010126852, 0⟩ Cash.Proof.eps) q124 Cash.Proof.z q151 q151 q232 q233 (@Cash.Proof.azl ℝ q6 q151)
   have q235 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2900000000, 0⟩) (⟨2900000000, 0, 0⟩) rfl
   have q236 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨0, 31, 0⟩) (⟨31, 0, 0⟩) rfl
   have q237 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨31, 0, 0⟩ q10) q216 q136 Cash.Proof.z q216 q236 (@Cash.Proof.azl ℝ q6 q216)
   have q238 := @Cash.Proof.both ℝ _ q153 q136 q141 q220 Cash.Proof.z q216 q216 q189 q237 (@Cash.Proof.azl ℝ q6 q216)
   have q239 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2900000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q159 (Cash.Proof.leaf ⟨2900000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q228 Cash.Proof.z q216 q216 q235 q238 (@Cash.Proof.azl ℝ q6 q216)
   have q240 := @Cash.Proof.both ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨2010126852, 0, 0⟩ Cash.Proof.eps) q156) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2900000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q159) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2010126852, 0⟩ Cash.Proof.eps) q124) (Cash.Proof.node (Cash.Proof.leaf ⟨2900000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q228) q151 q216 (Cash.Proof.node q151 q216) q234 q239 (@Cash.Proof.aj ℝ q6 q151 q216)
   have q242 := @Cash.Proof.cLeaf ℝ q6 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q243 := Cash.Proof.both _ _ _ _ _ _ _ q242 q104 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q245 := fun (q1 : ¬1 / q3 * (g + 2) ≤ rexp (-g)) => have q41 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q37 q39 q40) (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q47 := (Cash.L.posScaleD _ _ _ 1
     (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q42 q45 q46) (Cash.L.packD _ _ q41) :); have q48 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q19 q29 q30) q47 :); have q50 := (fun (q5 : Cash.L.D q18 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q13) (@Cash.L.linkGiven ℝ _ _ _ _ _
     (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.left1 ℝ _ q9 _ _ q12 q13 (@Cash.Proof.left1 ℝ _ q12 _ _ _ q12 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q12)) (@Cash.Proof.aj ℝ _ q9 q12))
     (@Cash.Proof.left1 ℝ _ q15 q17 _ _ q15 (@Cash.Proof.cLeaf ℝ _ q16 _ _ rfl) (@Cash.Proof.azr ℝ _ q15)) _ 1 _ _ q25 (Cash.L.packD _ _ q26) q48 q5 rfl :); have q51 := (@Cash.L.unpackD ℝ q6 q18 Cash.Proof.Kind.gt
     (Cash.L.refute _ _ q50) :); have q107 := (fun (q98 : Cash.L.D q24 6) => have q99 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q23 q98 :); (Cash.L.OrderBox.conflict _ _ _ _ _ _
     (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q13) q100 q103 q105 _ 1 _ _ q99 (Cash.L.packD _ _ q26) q48 (@Cash.L.topD ℝ q6 q18) (@Eq.refl Bool true) :) :); have q109 := (fun (q76 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf
     ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q10)) 6) => Cash.L.Product.conflict _ _ _ q79 _ _ _ (Cash.L.refute _ _ q97) q76 (Cash.L.refute _ _ q107) (@Eq.refl Bool true) :); have q110 := (@Cash.L.posScaleD ℝ _ (Cash.Proof.node
     (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q10)) q68 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) 1 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q74 q75 q73) (Cash.L.refute _ _ q109) :);
     have q117 := (fun (q67 : Cash.L.D q71 2) => Cash.L.tangentWeak _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q68) (Cash.Proof.left0 _ _ _ _ _ q72 q73) (Cash.Proof.left0 _ _ _ _ _ q115 q111) q110 q67 :);
     have q118 := (@Cash.L.unpackD ℝ q6 q71 Cash.Proof.Kind.ge (Cash.L.refute _ _ q117) :); have q138 := (Cash.Proof.hadd _ _ _ _ _ q118 q131 (Cash.Proof.both _ _ _ _ _ _ _ q135 q132 q137) :); have q143 := (@Cash.L.weaken ℝ _ q24 1 3 rfl
     (Cash.L.refute _ _ q107) :); have q144 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q23 q143 :); have q146 := (fun (q139 : Cash.L.D q142 3) => Cash.L.orClash _ _ _ _
     (@Cash.L.prodLinked ℝ _ _ q21 q68 q13 _ q114 q15 _ q142 (@Cash.L.linkGiven ℝ _ _ _ q21 _ (@Cash.Proof.invOther ℝ _ q3 q3 _ q21 (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ q6 q7))
     (@Cash.Proof.normAtom ℝ _ _)) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q68) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q13) q36 (@Cash.Proof.ajs ℝ _ _ q114) (@Cash.Proof.both ℝ _ _ q141 q114 _ q15 _ q15
     (@Cash.Proof.left1 ℝ _ q15 q70 q114 _ q15 q112 (@Cash.Proof.azr ℝ q6 q15)) (@Cash.Proof.cLeaf ℝ _ q140 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ q6 q15))) q144 q139 :); have q147 := (@Cash.L.unpackD ℝ q6 q142 Cash.Proof.Kind.eq
     (Cash.L.refute _ _ q146) :); have q155 := (Cash.Proof.heqMul _ _ _ q147 (Cash.Proof.mulL _ _ _ _ _ _ q152 q148 q154) :); have q162 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q138 q155 q161 :);
     have q168 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q66 q162 (Cash.Proof.both _ _ _ _ _ _ _ q165 q166 q167) :); have q241 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q168 q231 q240 :);
     have q244 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q51 q241 q243 :); (Cash.Proof.hfalse q244 :)
   exact Classical.byContradiction q245)

set_option maxHeartbeats 4000000 in
lemma split_cost (hg : 1 ≤ g) (t : ℝ) :
    -price (exp (8*g)) +
      fee (t + exp (-32*g)) * price (exp (8*g)) +
      fee (-t + exp (-32*g)) * price (exp g + exp (8*g)) ≤ exp (-g) := by
  let d := exp (-32*g)
  have extra := grow (r := exp g) (s := exp (8*g)) (by (set_option backward.isDefEq.respectTransparency false in
                                                        let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                        let q3 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps)
                                                        have q5 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q6 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp g) 1 Cash.Proof.eps))
                                                        have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                        have q8 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp g) 1 Cash.Proof.eps))
                                                        have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp g)) q7 q8
                                                        have q10 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 (And.left (Cash.L.Rules.exp g))
                                                        have q11 := @Cash.L.topD ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                        have q12 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (rexp g) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q14 := Cash.Proof.both _ _ _ _ _ _ _ q12 q13 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                        have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (rexp g) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp g)) q15
                                                        have q17 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp g) 1 Cash.Proof.eps))
                                                        have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q16 q17
                                                        have q23 := Cash.Proof.left0 _ _ _ _ _ q5 (@Cash.Proof.azl ℝ q2 q3)
                                                        have q24 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl)
                                                        have q25 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q26 := Cash.Proof.both _ _ _ _ _ _ _ q12 q25 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                        have q27 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q28 := Cash.Proof.both _ _ _ _ _ _ _ q5 q27 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                        have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ g _ q3 _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q12)
                                                          (@Cash.Proof.ajs ℝ _ q3 _)) hg
                                                        have q30 := Cash.L.negD _ _ 6 q26 (Cash.L.negD _ _ 5 q28 (Cash.L.packD _ _ q29))
                                                        have q32 := fun (q22 : Cash.L.D q3 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q3) (@Cash.L.linkOne ℝ q2 Cash.L.Rules.realLaw) q23
                                                          (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q22 q24 q30 (@Cash.L.topD ℝ _ _) rfl
                                                        have q33 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (log (rexp g)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (log (rexp g))) q33
                                                        have q35 := @Cash.Proof.ajs ℝ q2 q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp g)) 1 Cash.Proof.eps))
                                                        have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 g) q34 q35
                                                        have q37 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q36 (And.right (Cash.L.Rules.exp g))
                                                        have q38 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (log (rexp g)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q39 := Cash.Proof.both _ _ _ _ _ _ _ q38 q27 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                        have q40 := @Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp g)) 1 Cash.Proof.eps))
                                                        have q41 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp g)) 1 Cash.Proof.eps))
                                                        have q42 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Cash.L.Lg q3) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q43 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp g)) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                                        have q44 := @Cash.L.topD ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log
                                                          (rexp g)) 1 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q3) 1 Cash.Proof.eps)))
                                                        have q46 := fun (q1 : ¬1 ≤ rexp g) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 (Cash.Proof.negLE _ _ _ q1) :); have q21 := (fun (q4 : Cash.L.D (Cash.Proof.leaf
                                                          ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp g)) 1 Cash.Proof.eps)) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                                                          (@Cash.Proof.normAtom ℝ _ _)) (@Cash.L.linkOne ℝ q2 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q5 q6) (@Cash.Proof.azr ℝ _ _) 1 _ 2 _ (Cash.L.packD _ _ q10) q11
                                                          (Cash.L.negD _ _ 1 q14 (Cash.L.packD _ _ q19)) q4 rfl :);
                                                          (Cash.L.OrderBox.conflict _ _ _ _ _ _ q40 (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q3) (Cash.Proof.left1 _ _ _ _ _ q25 q41) (Cash.Proof.left1 _ _ _ _ _ q42 q43) _ _ 4 _
                                                             (Cash.L.refute _ _ q21) (Cash.L.refute _ _ q32) (Cash.L.negD _ _ 4 q39 (Cash.L.packD _ _ q37)) q44 (@Eq.refl Bool true) :)
                                                        exact Classical.byContradiction q46)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                                                                                   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                   let q4 := Cash.Proof.pre g 1 Cash.Proof.eps
                                                                                                   have q5 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨8, 0, 0⟩ q4)
                                                                                                   have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
                                                                                                   let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                                                                                                   have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                   have q10 := Cash.Proof.left0 _ _ _ _ _ q9 (@Cash.Proof.azl ℝ q3 q8)
                                                                                                   have q11 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                                                                                                   have q12 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                   have q13 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                   have q14 := Cash.Proof.both _ _ _ _ _ _ _ q12 q13 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                                   have q15 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                   have q16 := Cash.Proof.both _ _ _ _ _ _ _ q9 q15 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                                   have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ g _ q8 _ _ (@Cash.Proof.normAtom ℝ _ g)
                                                                                                     (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q12) (@Cash.Proof.ajs ℝ _ q8 _)) hg
                                                                                                   have q18 := Cash.L.negD _ _ 6 q14 (Cash.L.negD _ _ 5 q16 (Cash.L.packD _ _ q17))
                                                                                                   have q20 := fun (q7 : Cash.L.D q8 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q8)
                                                                                                     (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q10 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q7 q11 q18 (@Cash.L.topD ℝ _ _) rfl
                                                                                                   have q21 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨8, 0, 0⟩) rfl) q6 (Cash.L.refute _ _ q20)
                                                                                                   have q23 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                                                                                                     (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left
                                                                                                     (Cash.L.Rules.exp (8 * g)))
                                                                                                   have q24 := @Cash.L.topD ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                                                   have q25 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp (8 * g)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                   have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp (8 * g))) q25
                                                                                                   have q27 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp
                                                                                                     (8 * g)) 1 Cash.Proof.eps))
                                                                                                   have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q26 q27
                                                                                                   have q30 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp (8 * g)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                   have q31 := Cash.Proof.both _ _ _ _ _ _ _ q12 q30 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                                   have q34 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q4) rfl
                                                                                                   have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 8) (@Cash.Proof.normAtom ℝ q3 g) q34
                                                                                                   have q36 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log (rexp (8 * g))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                   have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (log (rexp (8 * g)))) q36
                                                                                                   have q38 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨8, 0, 0⟩ q4) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp
                                                                                                     (8 * g))) 1 Cash.Proof.eps))
                                                                                                   have q39 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q35 q37 q38) (And.right (Cash.L.Rules.exp (8 * g)))
                                                                                                   have q40 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                                                                                   have q41 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log (rexp (8 * g))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                   have q42 := Cash.Proof.both _ _ _ _ _ _ _ q41 q40 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                                   have q43 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                                                                                   have q44 := Cash.Proof.both _ _ _ _ _ _ _ q36 q43 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                                   have q45 := Cash.L.negD _ _ 4 q44 (Cash.L.negD _ _ 4 q42 (Cash.L.packD _ _ q39))
                                                                                                   have q46 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp (8 * g))) 1 Cash.Proof.eps))
                                                                                                   have q47 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨8, 0, 0⟩ q4)
                                                                                                   have q48 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp
                                                                                                     (8 * g))) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                   have q49 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨8, 0, 0⟩ q4)) 1 Cash.Proof.eps))
                                                                                                   have q50 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp
                                                                                                     (8 * g))) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                   have q51 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨8, 0, 0⟩ q4)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                   have q52 := Cash.Proof.both _ _ _ _ _ _ _ q50 q51 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                                   have q53 := @Cash.L.topD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                     (Cash.Proof.pre (log (rexp (8 * g))) 1 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                                                     (Cash.Proof.leaf ⟨8, 0, 0⟩ q4)) 1 Cash.Proof.eps)))
                                                                                                   have q55 := fun (q1 : ¬1 ≤ rexp (8 * g)) => have q29 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q28 (Cash.Proof.negLE _ _ _ q1) :);
                                                                                                     have q33 := (fun (q22 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp (8 * g))) 1 Cash.Proof.eps)) 5) =>
                                                                                                     Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _))
                                                                                                     (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q9 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _) 1 _ 2 _
                                                                                                     (Cash.L.packD _ _ q23) q24 (Cash.L.negD _ _ 1 q31 (Cash.L.packD _ _ q29)) q22 rfl :);
                                                                                                     (Cash.L.OrderBox.conflict _ _ _ _ _ _ q5 q46 (Cash.Proof.left0 _ _ _ _ _ q41 q47) (Cash.Proof.left0 _ _ _ _ _ q48 q49) _ _ 4 7 q21
                                                                                                        (Cash.L.refute _ _ q33) q45 (Cash.L.negD _ _ _ q52 q53) (@Eq.refl Bool true) :)
                                                                                                   exact Classical.byContradiction q55))
  (suffices q0 : 2 * d * price (rexp (8 * g)) ≤ rexp (-g) / 2 → -price (rexp (8 * g)) + fee (t + rexp (-32 * g)) * price (rexp (8 * g)) + fee (-t + rexp (-32 * g)) * price (rexp g + rexp (8 * g)) ≤ rexp (-g) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
      let q4 := rexp (-32 * g)
      have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
      let q6 := price (rexp (8 * g))
      let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
      let q8 := Cash.Proof.pre g 1 Cash.Proof.eps
      have q9 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 1⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
      have q10 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
      let q11 := Cash.Proof.pre q6 1 Cash.Proof.eps
      have q12 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q11) (@Eq.refl Bool true)
      let q13 := Cash.Proof.leaf ⟨0, 1, 1⟩ q11
      have q14 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q13
      let q15 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q13
      have q16 := @Cash.Proof.aj ℝ q7 q15 (Cash.Proof.leaf ⟨4, 0, 0⟩ q8)
      have q17 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q10 q12 q14) q9 q16
      have q18 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q8) rfl
      have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 8) (@Cash.Proof.normAtom ℝ q7 g) q18
      let q20 := Cash.Proof.leaf ⟨8, 0, 0⟩ q8
      have q21 := @Cash.Proof.ajs ℝ q7 q20 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
      have q22 := Cash.Proof.normAdd _ _ _ _ _ q19 (@Cash.Proof.normNat ℝ q7 2) q21
      have q23 := @Cash.Proof.cLeaf ℝ q7 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q6) q23
      let q25 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
      have q26 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q25
      have q27 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q25) q20
      have q28 := Cash.Proof.normSub _ _ _ _ _ q22 q24 (Cash.Proof.left0 _ _ _ _ _ q26 q27)
      have q30 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
      have q31 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 8, 0⟩ q8)
      have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) (Cash.Proof.normNeg _ _ _ q19 q30) q31
      have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) (⟨7, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
      have q35 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨7, 0, 0⟩) rfl) q34
      have q36 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q7) q36
      let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
      have q39 := @Cash.Proof.ajs ℝ q7 q38 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
      have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 g) q37 q39
      have q41 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q40 hg
      have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
      have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
      have q44 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 8, 0⟩ Cash.Proof.eps) q20
      have q45 := Cash.Proof.hmul _ _ _ _ _ q41 (@Cash.Proof.hpos ℝ q7 (⟨8, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q42 q43 q44)
      have q46 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨7, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 1, 0⟩) rfl
      have q47 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q20
      have q48 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q35 q45 (Cash.Proof.right0 _ _ _ _ _ q46 q47)
      have q49 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
      have q50 := Cash.Proof.both _ _ _ _ _ _ _ q36 q49 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
      have q52 := fun (q29 : ¬1 ≤ 8 * g) => have q33 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q32 (Cash.Proof.negLE _ _ _ q29) :); have q51 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q33 q48 q50 :); (Cash.Proof.hfalse q51 :)
      have q53 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 (upper (Classical.byContradiction q52))
      have q54 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q17 (Cash.L.packD _ _ q53)
      have q55 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q15 (Cash.Proof.leaf ⟨4, 0, 0⟩ q8)) Cash.Proof.Kind.ge q54
      have q56 := @Cash.Proof.hpos ℝ q7 (⟨100000000, 0, 69314718⟩) rfl
      have q57 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
      have q58 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      have q59 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
      have q60 := Cash.L.log2Upper _ _ q57 (Cash.Proof.left1 _ _ _ _ _ q58 q59)
      have q61 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
      have q62 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
      have q63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q62 rfl
      have q64 := Cash.Proof.mulL _ _ _ _ _ _ q61 q63 (@Cash.Proof.aj ℝ _ _ _)
      have q65 := Cash.L.posScaleD _ _ _ 1 q56 q64 (Cash.L.packD _ _ q60)
      have q66 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q65
      have q67 := @Cash.Proof.hpos ℝ q7 (⟨35720830349632879, 0, 49999999⟩) rfl
      have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨35720830349632879, 0, 49999999⟩) (⟨35720830349632879, 0, 49999999⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
      have q69 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨35720830349632879, 0, 49999999⟩) (⟨0, 1030685282, 0⟩) q62 rfl
      have q70 := Cash.Proof.mulL _ _ _ _ _ _ q68 q69 (@Cash.Proof.aj ℝ _ _ _)
      let q72 := Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps
      let q73 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 1⟩ q72)) 1 Cash.Proof.eps
      let q74 := Cash.Proof.leaf ⟨1, 0, 0⟩ q73
      let q75 := Cash.Proof.pre (log (rexp (-g))) 1 Cash.Proof.eps
      let q76 := Cash.Proof.leaf ⟨0, 1, 0⟩ q75
      let q77 := Cash.Proof.node (Cash.Proof.node q74 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q76
      have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q72) rfl
      have q79 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp (-g))) (@Cash.Proof.normAtom ℝ q7 (log (rexp (-g))))
      have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
      have q81 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) q57 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q80 q58
      have q82 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 1⟩ q72)
      let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q75
      have q84 := @Cash.Proof.ajs ℝ q7 q83 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
      have q85 := @Cash.Proof.cLeaf ℝ q7 q75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      have q86 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q87 := Cash.Proof.left1 _ _ _ _ _ q86 (@Cash.Proof.azr ℝ q7 q74)
      have q88 := Cash.Proof.both _ _ _ _ _ _ _ q87 q85 (@Cash.Proof.azr ℝ q7 q74)
      have q89 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q79 q81 q82 q78 q84 q88
      have q90 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp (-g))) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q7 Cash.Proof.z))
        (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-g)))
      have q91 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q78 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q90))
      have q92 := fun (q71 : Cash.L.D q77 3) => Cash.L.orClash _ _ _ _ q89 q91 q71
      have q93 := @Cash.L.unpackD ℝ q7 q77 Cash.Proof.Kind.eq (Cash.L.refute _ _ q92)
      have q94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q75) rfl
      have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q73) rfl
      have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q62 rfl
      have q97 := Cash.Proof.mulL _ _ _ _ _ _ q95 q96 (@Cash.Proof.aj ℝ _ _ _)
      let q98 := Cash.Proof.leaf ⟨1, 0, 1⟩ q73
      let q99 := Cash.Proof.leaf ⟨0, 1, 1⟩ q75
      have q100 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q98 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q99
      have q101 := Cash.Proof.heqMul _ _ _ q93 (Cash.Proof.mulL _ _ _ _ _ _ q97 q94 q100)
      let q103 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
      let q104 := Cash.Proof.pre (Cash.L.Lg q103) 1 Cash.Proof.eps
      let q105 := Cash.Proof.leaf ⟨1, 0, 0⟩ q104
      have q106 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      have q107 := Cash.Proof.left0 _ _ _ _ _ q106 (@Cash.Proof.azl ℝ q7 q103)
      have q109 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q7 Cash.Proof.z))
        (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-32 * g)))
      let q111 := Cash.Proof.pre q4 1 q11
      let q112 := Cash.Proof.pre q4 1 Cash.Proof.eps
      have q113 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q112) (@Eq.refl Bool true)
      have q114 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 2) (@Cash.Proof.normAtom ℝ q7 q4) q113
      have q115 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q11)
      have q116 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q115 rfl
      have q117 := Cash.Proof.normMul _ _ _ _ _ q114 (@Cash.Proof.normAtom ℝ q7 q6) q116
      have q118 := @Cash.Proof.cLeaf ℝ q7 q72 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
      have q119 := Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ _ _) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp (-g))) (@Cash.Proof.invConst ℝ _ _ _ _
        (@Cash.Proof.normNat ℝ q7 2) q10) q78)) q118
      have q120 := Cash.Proof.normSub _ _ _ _ _ q117 q119 (@Cash.Proof.aj ℝ _ _ _)
      have q122 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q111) rfl
      have q123 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q7 q72) rfl
      have q124 := Cash.Proof.mulL _ _ _ _ _ _ q122 q123 (@Cash.Proof.aj ℝ _ _ _)
      have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q111) rfl
      have q127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q72) rfl
      have q128 := Cash.Proof.mulL _ _ _ _ _ _ q126 q127 (@Cash.Proof.aj ℝ _ _ _)
      let q130 := Cash.Proof.leaf ⟨2, 0, 0⟩ q111
      have q131 := @Cash.Proof.cLeaf ℝ q7 q72 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
      have q132 := @Cash.Proof.left1 ℝ _ q130 (Cash.Proof.leaf ⟨0, 1, 1⟩ q72) (Cash.Proof.leaf ⟨1, 0, 1⟩ q72) Cash.Proof.z q130 q131 (@Cash.Proof.azr ℝ q7 q130)
      have q133 := @Cash.Proof.cLeaf ℝ q7 q73 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      let q134 := Cash.Proof.pre (Cash.L.Lg q130) 1 Cash.Proof.eps
      let q135 := Cash.Proof.leaf ⟨1, 0, 0⟩ q134
      have q136 := Cash.Proof.left0 _ _ _ _ _ q133 (@Cash.Proof.azl ℝ q7 q135)
      have q138 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q78 (Cash.L.packD _ _ q90)
      have q139 := @Cash.Proof.cLeaf ℝ q7 q73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q140 := @Cash.Proof.cLeaf ℝ q7 q134 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      have q141 := Cash.Proof.both _ _ _ _ _ _ _ q139 q140 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
      let q142 := Cash.Proof.leaf ⟨0, 1, 0⟩ q134
      let q143 := Cash.Proof.node q74 q142
      have q146 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q115 rfl
      have q149 := @Cash.Proof.cLeaf ℝ q7 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      have q150 := Cash.Proof.both _ _ _ _ _ _ _ q36 q149 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
      have q151 := @Cash.Proof.cLeaf ℝ q7 q104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      let q152 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q103
      have q153 := @Cash.Proof.both ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q25) q105 q152 (Cash.Proof.leaf ⟨0, 1, 0⟩ q104) Cash.Proof.z Cash.Proof.z Cash.Proof.z q150 q151 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
      have q154 := @Cash.Proof.cLeaf ℝ q7 q104 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      have q155 := @Cash.Proof.left1 ℝ _ q152 (Cash.Proof.leaf ⟨0, 1, 0⟩ q104) q105 Cash.Proof.z q152 q154 (@Cash.Proof.azr ℝ q7 q152)
      have q159 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q104) rfl
      have q160 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
      have q161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q11) rfl
      have q162 := Cash.Proof.mulL _ _ _ _ _ _ q160 q161 (@Cash.Proof.aj ℝ _ _ _)
      let q163 := Cash.Proof.leaf ⟨1, 0, 1⟩ q11
      let q164 := Cash.Proof.leaf ⟨0, 1, 1⟩ q104
      have q165 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q163) q164
      let q167 := Cash.Proof.node q98 q163
      have q168 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q167
      have q169 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q98 q163) q168
      let q170 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q167
      have q171 := @Cash.Proof.aj ℝ q7 q170 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
      let q172 := Cash.Proof.node q99 q164
      have q173 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q170 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q172
      have q174 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q169 q171) (@Cash.Proof.aj ℝ q7 q99 q164) q173
      have q176 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1030685282, 0⟩) (⟨1, 0, 1⟩) (⟨0, 2061370563, 1⟩) rfl
      have q177 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨35720830349632879, 0, 49999999⟩) (⟨0, 1, 1⟩) (⟨35720830324632879, 0, 49999999⟩) rfl
      have q178 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨35720830324632879, 0, 49999999⟩ Cash.Proof.eps) q167
      let q179 := Cash.Proof.node (Cash.Proof.leaf ⟨35720830324632879, 0, 49999999⟩ Cash.Proof.eps) q167
      have q180 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q167 (Cash.Proof.leaf ⟨35720830349632879, 0, 49999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨35720830324632879, 0, 49999999⟩ Cash.Proof.eps) q179 q177 q178
      have q181 := @Cash.Proof.aj ℝ q7 q179 (Cash.Proof.leaf ⟨0, 2061370563, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
      have q182 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q179 (Cash.Proof.leaf ⟨0, 2061370563, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q172
      have q183 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q180 q176 q181) q182
      have q185 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
      have q186 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q7 32) q185
      have q187 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsL ℝ q7 q8) rfl
      have q188 := Cash.Proof.normMul _ _ _ _ _ q186 (@Cash.Proof.normAtom ℝ q7 g) q187
      let q189 := Cash.Proof.pre (log q4) 1 Cash.Proof.eps
      have q190 := @Cash.Proof.cLeaf ℝ q7 q189 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q191 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (log q4)) q190
      have q192 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨0, 32, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ q189)
      have q193 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q188 q191 q192) (And.right (Cash.L.Rules.exp (-32 * g)))
      have q194 := @Cash.Proof.cLeaf ℝ q7 q189 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      have q195 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
      let q196 := Cash.Proof.leaf ⟨1, 0, 0⟩ q189
      have q197 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q189) (Cash.Proof.leaf ⟨0, 32, 0⟩ q8) q196 (Cash.Proof.leaf ⟨32, 0, 0⟩ q8) Cash.Proof.z Cash.Proof.z Cash.Proof.z q194 q195 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
      have q198 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q196 (Cash.Proof.leaf ⟨32, 0, 0⟩ q8)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q197 (Cash.L.packD _ _ q193))
      have q199 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q189) (@Eq.refl Bool true)
      have q200 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
      let q201 := Cash.Proof.leaf ⟨0, 16, 0⟩ q8
      have q202 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 1⟩ q189) q201
      have q203 := Cash.Proof.heqMul _ _ _ q198 (Cash.Proof.mulL _ _ _ _ _ _ q199 q200 q202)
      let q205 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ q112)) 1 Cash.Proof.eps
      let q206 := Cash.Proof.node q196 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q205) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
      have q207 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q57 (@Cash.L.linkGiven ℝ _ _ q4 _ q196 (@Cash.Proof.normAtom ℝ q7 q4) (@Cash.Proof.normAtom ℝ q7 (log q4))) (@Cash.L.linkAtom ℝ _ _ _) q113 (@Cash.Proof.ajs ℝ _ _ q196)
        (@Cash.Proof.both ℝ _ _ _ q196 _ _ _ _ q194 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q58 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.azl ℝ _ _))
      have q208 := @Cash.Proof.cLeaf ℝ q7 q205 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      have q209 := Cash.Proof.both _ _ _ _ _ _ _ q208 q86 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
      have q210 := Cash.Proof.both _ _ _ _ _ _ _ q190 q209 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
      have q211 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q112) (@Eq.refl Bool true)
      have q212 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q211 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q109))
      have q214 := fun (q204 : Cash.L.D q206 3) => Cash.L.orClash _ _ _ _ q207 q212 (Cash.L.negD _ _ _ q210 q204)
      have q215 := @Cash.L.unpackD ℝ q7 q206 Cash.Proof.Kind.eq (Cash.L.refute _ _ q214)
      have q216 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q189) rfl
      have q217 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q205) rfl
      have q218 := Cash.Proof.mulL _ _ _ _ _ _ q217 q96 (@Cash.Proof.aj ℝ _ _ _)
      let q219 := Cash.Proof.leaf ⟨1, 0, 1⟩ q189
      let q220 := Cash.Proof.leaf ⟨0, 1, 1⟩ q205
      have q221 := @Cash.Proof.aj ℝ q7 q219 (Cash.Proof.node q220 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
      have q222 := Cash.Proof.heqMul _ _ _ q215 (Cash.Proof.mulL _ _ _ _ _ _ q216 q218 q221)
      have q223 := @Cash.Proof.hpos ℝ q7 (⟨50000000, 0, 34657358⟩) rfl
      have q224 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
      have q225 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
      have q226 := Cash.L.log2Lower _ _ q57 (Cash.Proof.left0 _ _ _ _ _ q224 q225)
      have q227 := Cash.Proof.both _ _ _ _ _ _ _ q224 q86 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
      have q228 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
      have q229 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q62 rfl
      have q230 := Cash.Proof.mulL _ _ _ _ _ _ q228 q229 (@Cash.Proof.aj ℝ _ _ _)
      have q231 := Cash.L.posScaleD _ _ _ 2 q223 q230 (Cash.L.negD _ _ 1 q227 (Cash.L.packD _ _ q226))
      have q232 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
      have q233 := Cash.Proof.both _ _ _ _ _ _ _ q36 q232 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
      have q234 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q233 q231)
      have q235 := @Cash.Proof.hpos ℝ q7 (⟨35720829799632879, 0, 49999999⟩) rfl
      have q236 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨35720829799632879, 0, 49999999⟩) (⟨0, 35720829799632879, 49999999⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
      have q237 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨35720829799632879, 0, 49999999⟩) (⟨1030685281, 0, 0⟩) q62 rfl
      have q238 := Cash.Proof.mulL _ _ _ _ _ _ q236 q237 (@Cash.Proof.aj ℝ _ _ _)
      have q239 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨1030685281, 0, 0⟩) (⟨2061370563, 0, 1⟩) rfl
      have q240 := @Cash.Proof.aj ℝ q7 q220 (Cash.Proof.leaf ⟨2061370563, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
      let q241 := Cash.Proof.node q220 (Cash.Proof.leaf ⟨2061370563, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
      have q242 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q239 q240) (@Cash.Proof.aj ℝ q7 q219 q241)
      have q243 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 35720829799632879, 49999999⟩ Cash.Proof.eps) (Cash.Proof.node q219 q241)
      have q244 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q222 (Cash.Proof.hmul _ _ _ _ _ q234 q235 q238) (Cash.Proof.right1 _ _ _ _ _ q242 q243)
      have q245 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 35720829799632879, 49999999⟩ Cash.Proof.eps) q241
      have q246 := @Cash.Proof.cLeaf ℝ q7 q189 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
      have q247 := @Cash.Proof.right0 ℝ _ q219 q241 (Cash.Proof.leaf ⟨0, 1, 1⟩ q189) Cash.Proof.z q241 q246 (@Cash.Proof.azl ℝ q7 q241)
      have q248 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 35720829799632879, 49999999⟩ Cash.Proof.eps) q241) q201
      have q249 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q247 q245) q248
      have q250 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q203 q244 q249
      have q251 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨35720830324632879, 0, 49999999⟩) (⟨0, 35720829799632879, 49999999⟩) (⟨21, 0, 1⟩) rfl
      have q252 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨21, 0, 1⟩ Cash.Proof.eps) q167
      let q253 := Cash.Proof.node (Cash.Proof.leaf ⟨21, 0, 1⟩ Cash.Proof.eps) q167
      have q254 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨35720830324632879, 0, 49999999⟩ Cash.Proof.eps) q167 (Cash.Proof.leaf ⟨0, 35720829799632879, 49999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨21, 0, 1⟩ Cash.Proof.eps) q253 q251 q252
      have q255 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2061370563, 1⟩) (⟨2061370563, 0, 1⟩) rfl
      have q256 := @Cash.Proof.right1 ℝ _ q220 (Cash.Proof.leaf ⟨2061370563, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2061370563, 1⟩ (Cash.Proof.pre (Cash.L.Lg
        (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q220 q255 (@Cash.Proof.azr ℝ q7 q220)
      have q257 := Cash.Proof.both _ _ _ _ _ _ _ q254 q256 (@Cash.Proof.aj ℝ q7 q253 q220)
      let q258 := Cash.Proof.node q164 q201
      have q259 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q164 q201) (@Cash.Proof.aj ℝ q7 q99 q258)
      have q260 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q253 q220) (Cash.Proof.node q99 q258)
      have q262 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      have q263 := Cash.Proof.both _ _ _ _ _ _ _ q85 q262 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
      have q264 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q265 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 g) q264
      have q266 := @Cash.Proof.cLeaf ℝ q7 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q267 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (log (rexp (-g)))) q266
      have q268 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q76
      have q269 := @Cash.Proof.normSub ℝ _ (-g) (log (rexp (-g))) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q76 (Cash.Proof.node q76 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)) q265 q267 q268
      have q270 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q269 (And.right (Cash.L.Rules.exp (-g)))
      have q271 := @Cash.L.negD ℝ _ (Cash.Proof.node q76 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)) (Cash.Proof.node q83 q38) 4 q263 (Cash.L.packD _ _ q270)
      have q272 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q83 q38) Cash.Proof.Kind.eq q271
      have q273 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q75) rfl
      have q274 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
      have q275 := Cash.Proof.mulL _ _ _ _ _ _ q273 q274 (@Cash.Proof.aj ℝ _ _ _)
      have q280 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q73) rfl
      have q281 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q134) rfl
      have q282 := Cash.Proof.mulL _ _ _ _ _ _ q280 q281 (@Cash.Proof.aj ℝ _ _ _)
      let q285 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q205) (Cash.Proof.node q105 q142)
      have q289 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q205) rfl
      have q290 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q104) rfl
      have q291 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q134) rfl
      have q292 := Cash.Proof.mulL _ _ _ _ _ _ q290 q291 (@Cash.Proof.aj ℝ _ _ _)
      let q293 := Cash.Proof.leaf ⟨1, 0, 1⟩ q205
      let q294 := Cash.Proof.leaf ⟨1, 0, 1⟩ q104
      have q295 := @Cash.Proof.aj ℝ q7 q293 (Cash.Proof.node q294 (Cash.Proof.leaf ⟨0, 1, 1⟩ q134))
      have q298 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q38) Cash.Proof.Kind.ge (@Cash.L.negD ℝ _ _ _ 6 (@Cash.Proof.both ℝ _ _ _ _ q38 _ _ _ q36 q262 (@Cash.Proof.azl ℝ q7 Cash.Proof.z))
        (@Cash.L.negD ℝ _ _ _ 5 (@Cash.Proof.both ℝ _ _ q38 _ _ _ _ _ q106 q264 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.L.packD ℝ _ _ _ q41)))
      have q299 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨23, 0, 1⟩) (⟨0, 23, 1⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
      have q300 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨23, 0, 1⟩) (⟨23, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
      have q301 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 23, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨23, 0, 1⟩ q8)
      have q302 := Cash.Proof.hmul _ _ _ _ _ q298 (@Cash.Proof.hpos ℝ q7 (⟨23, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q299 q300 q301)
      have q304 := @Cash.Proof.aLeaf ℝ q7 q8 (⟨1, 0, 1⟩) (⟨23, 0, 1⟩) (⟨12, 0, 0⟩) rfl
      have q305 := @Cash.Proof.aj ℝ q7 q294 (Cash.Proof.leaf ⟨12, 0, 0⟩ q8)
      let q306 := Cash.Proof.node q294 (Cash.Proof.leaf ⟨12, 0, 0⟩ q8)
      have q307 := @Cash.Proof.right1 ℝ _ q294 (Cash.Proof.leaf ⟨23, 0, 1⟩ q8) (Cash.Proof.leaf ⟨1, 0, 1⟩ q8) (Cash.Proof.leaf ⟨12, 0, 0⟩ q8) q306 q304 q305
      let q308 := Cash.Proof.leaf ⟨1, 0, 1⟩ q75
      have q309 := Cash.Proof.left1 _ _ _ _ _ q307 (@Cash.Proof.aj ℝ q7 q308 q306)
      have q310 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 23, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q73)) q293) (Cash.Proof.node q308 q306)
      have q312 := @Cash.Proof.cLeaf ℝ q7 q205 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
      have q313 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨21, 0, 1⟩) (⟨0, 23, 1⟩) (⟨0, 1, 0⟩) rfl
      have q314 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q163
      have q315 := @Cash.Proof.cLeaf ℝ q7 q73 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
      have q316 := @Cash.Proof.left0 ℝ _ q98 q163 (Cash.Proof.leaf ⟨0, 1, 1⟩ q73) Cash.Proof.z q163 q315 (@Cash.Proof.azl ℝ q7 q163)
      let q317 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q163
      have q318 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q313 q316 q314) q312 (@Cash.Proof.azr ℝ q7 q317)
      have q319 := @Cash.Proof.cLeaf ℝ q7 q75 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
      have q320 := @Cash.Proof.cLeaf ℝ q7 q104 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
      have q321 := @Cash.Proof.aLeaf ℝ q7 q8 (⟨0, 16, 0⟩) (⟨12, 0, 0⟩) (⟨0, 4, 0⟩) rfl
      have q322 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨0, 4, 0⟩ q8)
      have q323 := @Cash.Proof.both ℝ _ q99 q258 q308 q306 Cash.Proof.z (Cash.Proof.leaf ⟨0, 4, 0⟩ q8) (Cash.Proof.leaf ⟨0, 4, 0⟩ q8) q319 (Cash.Proof.both _ _ _ _ _ _ _ q320 q321 q322) q322
      have q324 := @Cash.Proof.aj ℝ q7 q317 (Cash.Proof.leaf ⟨0, 4, 0⟩ q8)
      have q325 := @Cash.Proof.both ℝ _ (Cash.Proof.node q253 q220) (Cash.Proof.node q99 q258) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 23, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q73)) q293)
        (Cash.Proof.node q308 q306) q317 (Cash.Proof.leaf ⟨0, 4, 0⟩ q8) (Cash.Proof.node q317 (Cash.Proof.leaf ⟨0, 4, 0⟩ q8)) q318 q323 q324
      have q327 := @Cash.Proof.cLeaf ℝ q7 q11 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
      have q328 := Cash.Proof.both _ _ _ _ _ _ _ q36 q327 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
      have q329 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
      have q330 := Cash.Proof.both _ _ _ _ _ _ _ q328 q329 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
      have q332 := fun (q1 : ¬2 * q4 * q6 ≤ rexp (-g) / 2) => have q121 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q120 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q125 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q7
        (⟨1, 0, 1⟩) rfl) q124 (Cash.L.packD _ _ q121) :); have q129 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q128 q125 :); have q145 := (fun (q110 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q111) 6) =>
        have q137 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q126 q110 :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q130) q82 q132 q136 _ _ _ 7 q137 q138 q129
        (Cash.L.negD _ _ _ q141 (@Cash.L.topD ℝ q7 q143)) (@Eq.refl Bool true) :) :); have q148 := (fun (q108 : Cash.L.D q103 6) => Cash.L.Product.conflict _ _ _ q146 1 _ _ (Cash.L.packD _ _ q109) q108 (Cash.L.refute _ _ q145)
        (@Eq.refl Bool true) :); have q157 := (fun (q102 : Cash.L.D (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q25) q105) 1) => Cash.L.tangentWeak _ _ _ _
        (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q103) q107 q155 (Cash.L.refute _ _ q148) (Cash.L.negD _ _ _ q153 q102) :); have q158 := (@Cash.L.unpackD ℝ q7 (Cash.Proof.node q152 (Cash.Proof.leaf ⟨0, 1, 0⟩ q104)) Cash.Proof.Kind.ge
        (Cash.L.negD _ _ _ q153 (Cash.L.refute _ _ q157)) :); have q166 := (Cash.Proof.hmul _ _ _ _ _ q158 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q162 q159 q165) :);
        have q175 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q101 q166 q174 :); have q184 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q66 q67 q70) q175 q183 :);
        have q261 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q184 q250 (Cash.Proof.both _ _ _ _ _ _ _ q257 q259 q260) :); have q278 := (fun (q276 : Cash.L.D q143 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _
        (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q130) q82 q132 q136 _ _ _ 6 (@Cash.L.posScaleD ℝ _ _ q130 _ 7 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q126 (@Cash.L.topD ℝ _ _)) q138 q129 (@Cash.L.negD ℝ _ q143 _ 5 q141 q276) rfl :);
        have q279 := (@Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q73) q135) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q141 (Cash.L.refute _ _ q278)) :); have q283 := (Cash.Proof.hmul _ _ _ _ _ q279 (@Cash.Proof.hpos ℝ q7
        (⟨1, 0, 1⟩) rfl) q282 :); have q287 := (fun (q284 : Cash.L.D q285 3) => Cash.L.orClash _ _ _ _ (@Cash.L.prodLinked ℝ _ _ _ q103 q130 _ q105 q135 _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q103)
        (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q130) q116 (@Cash.Proof.aj ℝ _ _ q105) (@Cash.Proof.both ℝ _ _ _ _ q105 _ q135 q135 q208 (@Cash.Proof.left0 ℝ _ _ q135 q105 _ q135 q154 (@Cash.Proof.azl ℝ q7 q135))
        (@Cash.Proof.azl ℝ q7 q135))) (@Cash.L.posScaleD ℝ _ _ q130 _ 3 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q126 (@Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true) (Cash.L.refute _ _ q145))) (@Cash.L.negD ℝ _ q285 _ 3
        (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q205 _ _ (@Eq.refl Bool true)) (@Cash.Proof.both ℝ _ q105 q142 _ q135 _ _ _ q151 q140 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) q284) :);
        have q288 := (@Cash.L.unpackD ℝ q7 q285 Cash.Proof.Kind.eq (Cash.L.refute _ _ q287) :); have q296 := (Cash.Proof.heqMul _ _ _ q288 (Cash.Proof.mulL _ _ _ _ _ _ q289 q292 q295) :);
        have q297 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q283 q296 (@Cash.Proof.both ℝ _ _ _ q293 _ _ q294 _ (@Cash.Proof.aj ℝ _ _ q293) (@Cash.Proof.right1 ℝ _ q294 _ _ _ q294 (@Cash.Proof.cLeaf ℝ _ q134 _ _ (@Eq.refl Bool true))
        (@Cash.Proof.azr ℝ _ q294)) (@Cash.Proof.aj ℝ _ _ q294)) :); have q303 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q297 q302 (@Cash.Proof.both ℝ _ _ q294 _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ q293 _ _ _
        (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q293)) (@Cash.Proof.aj ℝ _ q294 _) (@Cash.Proof.aj ℝ _ _ _)) :); have q311 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q272 q275) q303
        (Cash.Proof.right1 _ _ _ _ _ q309 q310) :); have q326 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q261 q311 q325 :); have q331 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q55 q326 q330 :);
        (Cash.Proof.hfalse q331 :)
      exact q0 (id (Classical.byContradiction q332))); intro miss)
  have sum := both t (d := d) (exp_pos _).le
  have le : fee (-t+d) ≤ 2 := by
    have : d ≤ 0.5 := by unfold d; (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                                    let q3 := rexp (-32 * g)
                                    let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                    let q6 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
                                    let q7 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                                    have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                    have q9 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
                                    have q10 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q8 q9
                                    have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                    have q12 := @Cash.Rules.div_rule ℝ q5 (Nat.cast 5) ((10 ^ 1 : ℝ) :)
                                    have q13 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q5 10)
                                    have q14 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                    have q15 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                    have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 5) (Cash.Proof.invConst _ _ _ q13 q14) q15
                                    have q17 := Eq.trans (@Cash.Rules.decimalNeg ℝ q5 5 1) (Eq.trans q12 q16)
                                    have q18 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                    have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (Cash.Proof.normNeg _ _ _ q17 q18) (@Cash.Proof.ajs ℝ _ _ _)
                                    have q21 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                    have q22 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q23 := Cash.Proof.both _ _ _ _ _ _ _ q21 q22 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                    have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                    have q25 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre q3 1 Cash.Proof.eps)
                                    have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q25 (@Eq.refl Bool true)
                                    have q27 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                                    have q29 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q30 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q31 := Cash.Proof.both _ _ _ _ _ _ _ q29 q30 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                    have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                    have q33 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q25 rfl
                                    have q34 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                                    have q36 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ q5 (log q3))
                                    have q37 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                    have q38 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q39 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q37 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q24 q38
                                    have q40 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                                    have q41 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q42 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                                    have q43 := @Cash.L.topD ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                                    have q47 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                                    have q48 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                    have q49 := Cash.L.log2Upper _ _ q37 (Cash.Proof.left1 _ _ _ _ _ q38 q48)
                                    have q50 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                    have q51 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                    have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q51 rfl
                                    have q53 := Cash.Proof.mulL _ _ _ _ _ _ q50 q52 (@Cash.Proof.aj ℝ _ _ _)
                                    have q54 := Cash.L.posScaleD _ _ _ 1 q47 q53 (Cash.L.packD _ _ q49)
                                    have q55 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q54
                                    have q56 := @Cash.Proof.hpos ℝ q5 (⟨108501285299632879, 0, 49999999⟩) rfl
                                    have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨108501285299632879, 0, 49999999⟩) (⟨108501285299632879, 0, 49999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                    have q58 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨108501285299632879, 0, 49999999⟩) (⟨0, 3130685282, 0⟩) q51 rfl
                                    have q59 := Cash.Proof.mulL _ _ _ _ _ _ q57 q58 (@Cash.Proof.aj ℝ _ _ _)
                                    let q60 := Cash.Proof.pre g 1 Cash.Proof.eps
                                    have q61 := @Cash.Proof.cLeaf ℝ q5 q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q62 := Cash.Proof.both _ _ _ _ _ _ _ q29 q61 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                    have q63 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q64 := @Cash.Proof.cLeaf ℝ q5 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q65 := Cash.Proof.both _ _ _ _ _ _ _ q63 q64 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                    have q66 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q29)
                                      (@Cash.Proof.ajs ℝ _ _ _)) hg
                                    have q67 := Cash.L.negD _ _ 6 q62 (Cash.L.negD _ _ 5 q65 (Cash.L.packD _ _ q66))
                                    have q68 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q60)) Cash.Proof.Kind.ge q67
                                    have q69 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                    have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q60) rfl
                                    have q71 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨32, 0, 0⟩ q60)
                                    have q72 := Cash.Proof.hmul _ _ _ _ _ q68 (@Cash.Proof.hpos ℝ q5 (⟨32, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q69 q70 q71)
                                    have q73 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                                    have q74 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                    have q75 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                    have q76 := Cash.L.log2Lower _ _ q37 (Cash.Proof.left0 _ _ _ _ _ q74 q75)
                                    have q77 := Cash.Proof.both _ _ _ _ _ _ _ q74 q41 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                    have q78 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                    have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q51 rfl
                                    have q80 := Cash.Proof.mulL _ _ _ _ _ _ q78 q79 (@Cash.Proof.aj ℝ _ _ _)
                                    have q81 := Cash.L.posScaleD _ _ _ 2 q73 q80 (Cash.L.negD _ _ 1 q77 (Cash.L.packD _ _ q76))
                                    have q82 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                    have q83 := Cash.Proof.both _ _ _ _ _ _ _ q29 q82 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                    have q84 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q83 q81)
                                    have q85 := @Cash.Proof.hpos ℝ q5 (⟨108501283699632879, 0, 49999999⟩) rfl
                                    have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨108501283699632879, 0, 49999999⟩) (⟨0, 108501283699632879, 49999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                    have q87 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨108501283699632879, 0, 49999999⟩) (⟨3130685281, 0, 0⟩) q51 rfl
                                    have q88 := Cash.Proof.mulL _ _ _ _ _ _ q86 q87 (@Cash.Proof.aj ℝ _ _ _)
                                    have q89 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨0, 108501283699632879, 49999999⟩) (⟨0, 108501285299632879, 49999999⟩) rfl
                                    have q90 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨32, 0, 0⟩ q60) (Cash.Proof.leaf ⟨3130685281, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                    have q91 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 108501285299632879, 49999999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ q60) (Cash.Proof.leaf ⟨3130685281, 0, 0⟩ (Cash.Proof.pre
                                      (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                    have q92 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q72 (Cash.Proof.hmul _ _ _ _ _ q84 q85 q88) (Cash.Proof.both _ _ _ _ _ _ _ q89 q90 q91)
                                    have q93 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨108501285299632879, 0, 49999999⟩) (⟨0, 108501285299632879, 49999999⟩) rfl
                                    have q94 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3130685282, 0⟩) (⟨3130685281, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q95 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨32, 0, 0⟩ q60) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                    have q96 := @Cash.Proof.azl ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ q60) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                    have q97 := Cash.Proof.both _ _ _ _ _ _ _ q93 (Cash.Proof.right1 _ _ _ _ _ q94 q95) q96
                                    have q98 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q55 q56 q59) q92 q97
                                    have q99 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                    have q100 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 32) q99
                                    have q101 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsL ℝ q5 q60) rfl
                                    have q102 := Cash.Proof.normMul _ _ _ _ _ q100 (@Cash.Proof.normAtom ℝ q5 g) q101
                                    have q103 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q104 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q3)) q103
                                    have q105 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 32, 0⟩ q60) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                    have q106 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q102 q104 q105) (And.right (Cash.L.Rules.exp (-32 * g)))
                                    have q107 := @Cash.Proof.cLeaf ℝ q5 q60 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                    have q108 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q109 := Cash.Proof.both _ _ _ _ _ _ _ q107 q108 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                    have q110 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q60) rfl
                                    have q111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 31⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                    have q112 := Cash.Proof.mulL _ _ _ _ _ _ q110 q111 (@Cash.Proof.aj ℝ _ _ _)
                                    have q113 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 31⟩) rfl) q112 (Cash.L.negD _ _ 4 q109 (Cash.L.packD _ _ q106))
                                    have q114 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q60) (Cash.Proof.leaf ⟨1, 0, 31⟩ q6)) Cash.Proof.Kind.eq q113
                                    have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q5 q60) rfl
                                    have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨0, 32, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                    have q117 := Cash.Proof.heqMul _ _ _ q114 (Cash.Proof.mulL _ _ _ _ _ _ q115 q116 q105)
                                    have q118 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q98 q117 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q60 _ _ (@Eq.refl Bool true))
                                      (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                    have q120 := fun (q1 : ¬q3 ≤ 0.5) => have q20 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19 (Cash.Proof.negLE _ _ _ q1) :); have q28 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q5
                                      (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q24 q26 q27) (Cash.L.negD _ _ 1 q23 (Cash.L.packD _ _ q20)) :); have q35 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl)
                                      (Cash.Proof.mulL _ _ _ _ _ _ q32 q33 q34) (Cash.L.negD _ _ _ q31 q28) :); have q45 := (fun (q4 : Cash.L.D q7 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q36 q39 (Cash.Proof.left0 _ _ _ _ _ q21 q40)
                                      (Cash.Proof.left0 _ _ _ _ _ q41 q42) _ _ _ _ q43 q10 q35 q4 (@Eq.refl Bool true) :); have q46 := (@Cash.L.unpackD ℝ q5 q7 Cash.Proof.Kind.gt (Cash.L.refute _ _ q45) :);
                                      have q119 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q46 q118 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q41 q103 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q119 :)
                                    exact Classical.byContradiction q120)
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := fee (-t + d)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q6 := @Cash.Rules.div_rule ℝ q4 (Nat.cast 5) ((10 ^ 1 : ℝ) :)
     have q7 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q4 10)
     have q8 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q9 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 5) (Cash.Proof.invConst _ _ _ q7 q8) q9
     have q11 := Eq.trans (@Cash.Rules.decimalNeg ℝ q4 5 1) (Eq.trans q6 q10)
     have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
     let q13 := Cash.Proof.pre (rexp (-32 * g)) 1 Cash.Proof.eps
     have q14 := @Cash.Proof.cLeaf ℝ q4 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp (-32 * g))) q14
     have q16 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
     have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q11 q15 q16) this
     have q18 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q13) (@Eq.refl Bool true)
     let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
     let q20 := Cash.Proof.leaf ⟨2, 0, 0⟩ q13
     have q21 := @Cash.Proof.normMul ℝ _ 2 (rexp (-32 * g)) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q19 q20 (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 (rexp (-32 * g))) q18
     have q22 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q20
     have q23 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q21 q22
     have q24 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (fee (t + d))) (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.aj ℝ _ _ _)
     let q25 := Cash.Proof.pre (fee (t + d)) 1 Cash.Proof.eps
     have q26 := @Cash.Proof.cLeaf ℝ q4 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q27 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q28 := @Cash.Proof.cLeaf ℝ q4 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q29 := Cash.Proof.both _ _ _ _ _ _ _ q26 q28 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     let q30 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q20
     let q31 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
     have q32 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q30 q31) (Cash.Proof.leaf ⟨0, 1, 0⟩ q27)
     have q33 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q30 q31) q32
     have q34 := Cash.Proof.normSub _ _ _ _ _ q23 (Cash.Proof.normNeg _ _ _ q24 q29) q33
     have q35 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q34 sum
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q25) rfl
     have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q38 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q13) (@Eq.refl Bool true)
     have q39 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q19
     have q40 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q20 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q19 (Cash.Proof.node (Cash.Proof.leaf
       ⟨1, 0, 1⟩ Cash.Proof.eps) q19) q37 q38 q39
     have q41 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q19) (Cash.Proof.leaf ⟨0, 1, 1⟩ q25)
     have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q27) rfl
     have q43 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q40 q36 q41) q42 (@Cash.Proof.aj ℝ _ _ _)
     have q44 := Cash.Proof.hmul _ _ _ _ _ q35 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q43
     have q45 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (fee (t + d))) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) (@fee_pos (t + d))
     have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q25) rfl
     have q47 := Cash.Proof.hmul _ _ _ _ _ q45 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q46
     have q48 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q44 q47 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q25 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))
       (@Cash.Proof.aj ℝ _ _ _))
     have q49 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 2) q49
     have q51 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q50 (@Cash.Proof.ajs ℝ _ _ _)
     have q53 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q27) rfl
     have q55 := Cash.Proof.mulL _ _ _ _ _ _ q53 q54 (@Cash.Proof.aj ℝ _ _ _)
     have q57 := @Cash.Proof.cLeaf ℝ q4 q27 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q58 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
     have q59 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q19
     have q60 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q19 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
       ⟨0, 1, 1⟩ Cash.Proof.eps) q19) q58 q59
     have q61 := @Cash.Proof.azr ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q19)
     have q64 := fun (q1 : ¬q2 ≤ 2) => have q52 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q51 (Cash.Proof.negLE _ _ _ q1) :); have q56 := (Cash.Proof.hmul _ _ _ _ _ q52 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q55 :);
       have q62 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q48 q56 (Cash.Proof.both _ _ _ _ _ _ _ q60 q57 q61) :); have q63 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q17 q62 (@Cash.Proof.both ℝ _ _ _ _ q19 _ _ _
       (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q13 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q63 :)
     exact Classical.byContradiction q64)
  have low : 2 * (4 * exp g / exp (8*g)) ≤ exp (-g)/2 := by (set_option backward.isDefEq.respectTransparency false in
                                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                             have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                             have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                                             let q5 := rexp (8 * g)
                                                             let q6 := rexp (-g)
                                                             let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                             let q9 := q5⁻¹
                                                             let q10 := Cash.Proof.pre q9 1 Cash.Proof.eps
                                                             let q11 := Cash.Proof.pre (rexp g) 1 q10
                                                             let q12 := Cash.Proof.leaf ⟨8, 0, 0⟩ q11
                                                             let q13 := Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps
                                                             let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                                                             let q15 := Cash.Proof.pre q6 1 Cash.Proof.eps
                                                             let q16 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 1⟩ q15)) 1 Cash.Proof.eps
                                                             let q17 := Cash.Proof.node q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
                                                             have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q8 q15) rfl
                                                             have q19 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                               (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-g)))
                                                             have q20 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q18 (Cash.L.packD _ _ q19)
                                                             let q21 := Cash.Proof.pre (rexp g) 1 Cash.Proof.eps
                                                             have q22 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q21) rfl
                                                             have q23 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 4) (@Cash.Proof.normAtom ℝ q8 (rexp g)) q22
                                                             have q24 := @Cash.Proof.preL ℝ _ (rexp g) Cash.Proof.eps q10 q10 1 (@Cash.Proof.epsL ℝ q8 q10)
                                                             have q25 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q24 (@Eq.refl Bool true)
                                                             let q26 := Cash.Proof.leaf ⟨4, 0, 0⟩ q11
                                                             have q27 := @Cash.Proof.normMul ℝ _ (4 * rexp g) q9 (Cash.Proof.leaf ⟨4, 0, 0⟩ q21) (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) q26 q23 (@Cash.Proof.normAtom ℝ q8 q9) q25
                                                             have q28 := Eq.trans (@Cash.Rules.div_rule ℝ q8 (4 * rexp g) q5) q27
                                                             have q29 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q11) rfl
                                                             have q30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 2) q28 q29
                                                             have q31 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                             have q32 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q8 2) q31
                                                             have q33 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) q32 q18
                                                             have q34 := @Cash.Proof.cLeaf ℝ q8 q15 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                             have q35 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q8 q6 2) q33) q34
                                                             have q36 := Cash.Proof.normSub _ _ _ _ _ q30 q35 (@Cash.Proof.aj ℝ _ q12 _)
                                                             have q38 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q11) rfl
                                                             have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 7⟩) (⟨0, 1, 15⟩) (@Cash.Proof.epsR ℝ q8 q15) rfl
                                                             have q40 := Cash.Proof.mulL _ _ _ _ _ _ q38 q39 (@Cash.Proof.aj ℝ _ _ _)
                                                             have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q11) rfl
                                                             have q43 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 15⟩) (⟨8, 0, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q15) rfl
                                                             have q44 := Cash.Proof.mulL _ _ _ _ _ _ q42 q43 (@Cash.Proof.aj ℝ _ q12 _)
                                                             have q46 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 1⟩ q15)
                                                             have q47 := @Cash.Proof.cLeaf ℝ q8 q15 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                             have q48 := @Cash.Proof.left1 ℝ _ q12 (Cash.Proof.leaf ⟨0, 1, 1⟩ q15) (Cash.Proof.leaf ⟨1, 0, 1⟩ q15) Cash.Proof.z q12 q47 (@Cash.Proof.azr ℝ q8 q12)
                                                             have q49 := @Cash.Proof.cLeaf ℝ q8 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
                                                             have q51 := @Cash.Proof.left1 ℝ _ q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16) q50 Cash.Proof.z q14 q49 (@Cash.Proof.azr ℝ q8 q14)
                                                             have q52 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨8, 0, 0⟩) rfl) q42 (@Cash.L.topD ℝ _ _)
                                                             have q56 := @Cash.Proof.hpos ℝ q8 (⟨100000000, 0, 69314718⟩) rfl
                                                             have q57 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                             have q58 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q59 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                             have q60 := Cash.L.log2Upper _ _ q57 (Cash.Proof.left1 _ _ _ _ _ q58 q59)
                                                             have q61 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                             have q62 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                             have q63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q62 rfl
                                                             have q64 := Cash.Proof.mulL _ _ _ _ _ _ q61 q63 (@Cash.Proof.aj ℝ _ _ _)
                                                             have q65 := Cash.L.posScaleD _ _ _ 1 q56 q64 (Cash.L.packD _ _ q60)
                                                             have q66 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                               ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q65
                                                             have q67 := @Cash.Proof.hpos ℝ q8 (⟨2796338824632879, 0, 12499999⟩) rfl
                                                             have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2796338824632879, 0, 12499999⟩) (⟨2796338824632879, 0, 12499999⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                             have q69 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨2796338824632879, 0, 12499999⟩) (⟨0, 322741128, 0⟩) q62 rfl
                                                             have q70 := Cash.Proof.mulL _ _ _ _ _ _ q68 q69 (@Cash.Proof.aj ℝ _ _ _)
                                                             have q71 := @Cash.Proof.hpos ℝ q8 (⟨50000000, 0, 34657358⟩) rfl
                                                             have q72 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                             have q73 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                             have q74 := Cash.L.log2Lower _ _ q57 (Cash.Proof.left0 _ _ _ _ _ q72 q73)
                                                             have q75 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q76 := Cash.Proof.both _ _ _ _ _ _ _ q72 q75 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                             have q77 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                             have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q62 rfl
                                                             have q79 := Cash.Proof.mulL _ _ _ _ _ _ q77 q78 (@Cash.Proof.aj ℝ _ _ _)
                                                             have q80 := Cash.L.posScaleD _ _ _ 2 q71 q79 (Cash.L.negD _ _ 1 q76 (Cash.L.packD _ _ q74))
                                                             have q81 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q82 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                             have q83 := Cash.Proof.both _ _ _ _ _ _ _ q81 q82 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                             have q84 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                               ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q83 q80)
                                                             have q85 := @Cash.Proof.hpos ℝ q8 (⟨2796338749632879, 0, 12499999⟩) rfl
                                                             have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2796338749632879, 0, 12499999⟩) (⟨0, 2796338749632879, 12499999⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                             have q87 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨2796338749632879, 0, 12499999⟩) (⟨322741124, 0, 0⟩) q62 rfl
                                                             have q88 := Cash.Proof.mulL _ _ _ _ _ _ q86 q87 (@Cash.Proof.aj ℝ _ _ _)
                                                             let q89 := Cash.Proof.pre g 1 Cash.Proof.eps
                                                             have q90 := @Cash.Proof.cLeaf ℝ q8 q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q91 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 g) q90
                                                             let q92 := Cash.Proof.pre (log q6) 1 Cash.Proof.eps
                                                             have q93 := @Cash.Proof.cLeaf ℝ q8 q92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q94 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log q6)) q93
                                                             let q95 := Cash.Proof.leaf ⟨0, 1, 0⟩ q89
                                                             let q96 := Cash.Proof.leaf ⟨0, 1, 0⟩ q92
                                                             have q97 := Cash.Proof.normSub _ _ _ _ _ q91 q94 (@Cash.Proof.ajs ℝ q8 q95 q96)
                                                             have q98 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q97 (And.right (Cash.L.Rules.exp (-g)))
                                                             have q99 := @Cash.Proof.cLeaf ℝ q8 q92 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q100 := @Cash.Proof.cLeaf ℝ q8 q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q101 := Cash.Proof.both _ _ _ _ _ _ _ q99 q100 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                             let q102 := Cash.Proof.leaf ⟨1, 0, 0⟩ q92
                                                             let q103 := Cash.Proof.leaf ⟨1, 0, 0⟩ q89
                                                             have q104 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q102 q103) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q101 (Cash.L.packD _ _ q98))
                                                             have q105 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q84 q85 q88) q104 (@Cash.Proof.right0 ℝ _ q102 q103 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q102 _ _
                                                               (@Cash.Proof.aj ℝ _ _ q102) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q103))
                                                             let q107 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
                                                             let q108 := Cash.Proof.pre (Cash.L.Lg q26) 1 Cash.Proof.eps
                                                             let q109 := Cash.Proof.leaf ⟨1, 0, 0⟩ q108
                                                             let q110 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q107) q109
                                                             have q111 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q109
                                                             have q112 := @Cash.Proof.cLeaf ℝ q8 q108 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q113 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ q14 _ _ q14 q58 (@Cash.Proof.azl ℝ _ q14)) q112 (@Cash.Proof.azr ℝ q8 q14)
                                                             have q114 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q57 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q26) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q12) q29 q111 q113
                                                             let q116 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                                             have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
                                                             have q118 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                             have q119 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q21)
                                                             have q120 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (rexp g)) q118 q119
                                                             have q121 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q120 (And.left (Cash.L.Rules.exp g))
                                                             have q123 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 q5))
                                                             have q129 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre q5 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q130 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q5) q129
                                                             have q131 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q5 1 Cash.Proof.eps))
                                                             have q132 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q130 q131
                                                             have q134 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q5) q118 (@Cash.Proof.azr ℝ _ _)) (And.left
                                                               (Cash.L.Rules.exp (8 * g)))
                                                             have q136 := fun (q128 : q5 ≤ 0) => have q133 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q132 q128 :); have q135 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q133)
                                                               (Cash.L.negD _ _ 1 q129 (Cash.L.packD _ _ q134)) :); (Cash.L.botD _ q135 :)
                                                             have q137 := fun (q122 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) 6) => have q127 := (fun (q124 : 0 < q9) => have q125 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                                               (@Cash.Proof.normSub ℝ _ q9 _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q9) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z))
                                                               (@Cash.Proof.azr ℝ _ _)) q124 :); have q126 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q125) q122 :); (Cash.L.botD _ q126 :) :); (Or.elim (And.left q123) q127 q136 :)
                                                             have q139 := fun (q115 : Cash.L.D q116 6) => Cash.L.Product.conflict _ _ _ q117 1 _ _ (Cash.L.packD _ _ q121) (Cash.L.refute _ _ q137) q115 (@Eq.refl Bool true)
                                                             have q140 := @Cash.L.weaken ℝ _ q116 1 3 rfl (Cash.L.refute _ _ q139)
                                                             have q141 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨8, 0, 0⟩) rfl) q42 q140
                                                             have q142 := @Cash.Proof.cLeaf ℝ q8 q108 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q143 := @Cash.Proof.cLeaf ℝ q8 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q144 := Cash.Proof.both _ _ _ _ _ _ _ q75 q143 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                             have q145 := Cash.Proof.both _ _ _ _ _ _ _ q144 q142 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                             have q147 := fun (q106 : Cash.L.D q110 3) => Cash.L.orClash _ _ _ _ q114 q141 (Cash.L.negD _ _ _ q145 q106)
                                                             have q148 := @Cash.L.unpackD ℝ q8 q110 Cash.Proof.Kind.eq (Cash.L.refute _ _ q147)
                                                             let q150 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ q21)) 1 Cash.Proof.eps
                                                             let q151 := Cash.Proof.pre (log (rexp g)) 1 Cash.Proof.eps
                                                             let q152 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                               ⟨0, 1, 1⟩ q150)) (Cash.Proof.leaf ⟨1, 0, 1⟩ q151)
                                                             have q153 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨4, 0, 0⟩ q21)
                                                             have q154 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                             have q155 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                             have q156 := Cash.L.assemble _ _ _ _ _ _ q57 q57 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q154 q155
                                                             have q157 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 (rexp g)) (@Cash.Proof.normAtom ℝ q8 (log (rexp g)))
                                                             let q158 := Cash.Proof.leaf ⟨1, 0, 0⟩ q151
                                                             have q159 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q158
                                                             have q160 := @Cash.Proof.cLeaf ℝ q8 q151 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q161 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                             let q162 := Cash.Proof.leaf ⟨1, 0, 0⟩ q150
                                                             have q163 := Cash.Proof.left0 _ _ _ _ _ q161 (@Cash.Proof.azl ℝ q8 q162)
                                                             have q164 := Cash.Proof.both _ _ _ _ _ _ _ q163 q160 (@Cash.Proof.azr ℝ q8 q162)
                                                             have q165 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q156 q157 q153 q22 q159 q164
                                                             have q166 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q21) rfl
                                                             have q167 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨4, 0, 0⟩) rfl) q166 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q121))
                                                             have q168 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q151) rfl
                                                             have q169 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q62 rfl
                                                             have q170 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q150) rfl
                                                             have q171 := Cash.Proof.mulL _ _ _ _ _ _ q169 q170 (@Cash.Proof.aj ℝ _ _ q162)
                                                             let q172 := Cash.Proof.leaf ⟨0, 1, 0⟩ q151
                                                             have q173 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q162) q172
                                                             have q174 := @Cash.Proof.cLeaf ℝ q8 q151 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                             have q175 := @Cash.Proof.cLeaf ℝ q8 q150 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                             have q176 := Cash.Proof.both _ _ _ _ _ _ _ q75 q175 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                             have q177 := Cash.Proof.both _ _ _ _ _ _ _ q176 q174 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                             have q179 := fun (q149 : Cash.L.D q152 3) => have q178 := (Cash.L.posScaleD _ _ _ 3 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q171 q168 q173)
                                                               (Cash.L.negD _ _ _ q177 q149) :); (Cash.L.orClash _ _ _ _ q165 q167 q178 :)
                                                             have q180 := @Cash.L.unpackD ℝ q8 q152 Cash.Proof.Kind.eq (Cash.L.refute _ _ q179)
                                                             have q181 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q151) rfl
                                                             have q182 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q62 rfl
                                                             have q183 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q150) rfl
                                                             have q184 := Cash.Proof.mulL _ _ _ _ _ _ q182 q183 (@Cash.Proof.aj ℝ _ _ _)
                                                             let q185 := Cash.Proof.leaf ⟨0, 1, 0⟩ q150
                                                             have q186 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q185) q158
                                                             have q187 := Cash.Proof.heqMul _ _ _ q180 (Cash.Proof.mulL _ _ _ _ _ _ q184 q181 q186)
                                                             have q188 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                             let q189 := Cash.Proof.node q107 q185
                                                             have q190 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q189
                                                             have q191 := Cash.Proof.both _ _ _ _ _ _ _ q188 (@Cash.Proof.aj ℝ q8 q107 q185) q190
                                                             have q192 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q189)
                                                               (Cash.Proof.node q158 q109)
                                                             have q193 := Cash.Proof.both _ _ _ _ _ _ _ q191 (@Cash.Proof.ajs ℝ q8 q109 q158) q192
                                                             have q194 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨322741124, 0, 0⟩) (⟨3, 0, 0⟩)
                                                               (⟨322741127, 0, 0⟩) rfl
                                                             have q195 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨322741127, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q102
                                                             let q196 := Cash.Proof.node (Cash.Proof.leaf ⟨322741127, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q102
                                                             have q197 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q194 q195) (@Cash.Proof.aj ℝ q8 q196 q189)
                                                             let q198 := Cash.Proof.node q196 q189
                                                             have q199 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 2796338749632879, 12499999⟩ Cash.Proof.eps) q198
                                                             let q200 := Cash.Proof.node q103 q109
                                                             have q201 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q103 q109) (@Cash.Proof.aj ℝ q8 q158 q200)
                                                             let q202 := Cash.Proof.node q158 q200
                                                             have q203 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2796338749632879, 12499999⟩ Cash.Proof.eps) q198) q202
                                                             have q204 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q197 q199) q201 q203
                                                             have q205 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q105 (Cash.Proof.hadd _ _ _ _ _ q148 q187 q193) q204
                                                             have q206 := @Cash.Proof.aLeaf ℝ q8 Cash.Proof.eps (⟨2796338824632879, 0, 12499999⟩) (⟨0, 2796338749632879, 12499999⟩) (⟨6, 0, 0⟩) rfl
                                                             have q207 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 322741128, 0⟩) (⟨322741127, 0, 0⟩)
                                                               (⟨0, 1, 0⟩) rfl
                                                             have q208 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q102
                                                             let q209 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q102
                                                             have q210 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q207 q208) (@Cash.Proof.aj ℝ q8 q209 q189)
                                                             let q211 := Cash.Proof.node q209 q189
                                                             have q212 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨6, 0, 0⟩ Cash.Proof.eps) q211
                                                             have q213 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨6, 0, 0⟩ Cash.Proof.eps) q211) q202
                                                             have q214 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q206 q210 q212) q213
                                                             have q215 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q66 q67 q70) q205 q214
                                                             let q217 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q96
                                                             let q218 := Cash.Proof.node q217 q50
                                                             have q220 := fun (q216 : Cash.L.D q218 3) => Cash.L.orClash _ _ _ _ (@Cash.L.prodLinked ℝ _ _ _ _ _ q102 _ q50 q209 q218 (@Cash.L.linkGiven ℝ _ _ q6 _ q102
                                                               (@Cash.Proof.normAtom ℝ q8 q6) (@Cash.Proof.normAtom ℝ q8 (log q6))) (@Cash.L.ratio ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkOne ℝ _ _) q57 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl)
                                                               (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) (@Eq.refl Bool true)) q58) q46 q18 (@Cash.Proof.ajs ℝ _ q102 _)
                                                               (@Cash.Proof.left0 ℝ _ q217 q50 q209 _ q50 (@Cash.Proof.both ℝ _ _ q96 _ q102 _ _ _ q75 q99 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ q50)))
                                                               (@Cash.L.posScaleD ℝ _ _ _ _ 3 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q18 (@Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true) (Cash.L.packD _ _ q19))) q216
                                                             have q221 := @Cash.L.unpackD ℝ q8 q218 Cash.Proof.Kind.eq (Cash.L.refute _ _ q220)
                                                             have q222 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q89) rfl
                                                             have q223 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 8) (@Cash.Proof.normAtom ℝ q8 g) q222
                                                             let q224 := Cash.Proof.pre (log q5) 1 Cash.Proof.eps
                                                             have q225 := @Cash.Proof.cLeaf ℝ q8 q224 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q226 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log q5)) q225
                                                             let q227 := Cash.Proof.leaf ⟨0, 1, 0⟩ q224
                                                             have q228 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨8, 0, 0⟩ q89) q227
                                                             have q229 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q223 q226 q228) (And.right (Cash.L.Rules.exp (8 * g)))
                                                             have q230 := @Cash.Proof.cLeaf ℝ q8 q224 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q231 := @Cash.Proof.cLeaf ℝ q8 q89 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                                             let q232 := Cash.Proof.leaf ⟨1, 0, 0⟩ q224
                                                             have q233 := @Cash.Proof.both ℝ _ q227 (Cash.Proof.leaf ⟨8, 0, 0⟩ q89) q232 (Cash.Proof.leaf ⟨0, 8, 0⟩ q89) Cash.Proof.z Cash.Proof.z Cash.Proof.z q230 q231
                                                               (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                             have q234 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q232 (Cash.Proof.leaf ⟨0, 8, 0⟩ q89)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q233 (Cash.L.packD _ _ q229))
                                                             let q235 := Cash.Proof.pre (log q5⁻¹) 1 Cash.Proof.eps
                                                             have q236 := @Cash.Proof.cLeaf ℝ q8 q235 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q237 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log q5⁻¹)) q236
                                                             have q238 := @Cash.Proof.aj ℝ q8 q227 (Cash.Proof.leaf ⟨0, 1, 0⟩ q235)
                                                             have q239 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q226 q237 q238) (And.right (And.right (Cash.L.Rules.inv q5)))
                                                             have q240 := @Cash.Proof.cLeaf ℝ q8 q235 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             let q241 := Cash.Proof.leaf ⟨1, 0, 0⟩ q235
                                                             have q242 := @Cash.Proof.both ℝ _ q227 (Cash.Proof.leaf ⟨0, 1, 0⟩ q235) q232 q241 Cash.Proof.z Cash.Proof.z Cash.Proof.z q230 q240 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                             have q243 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q232 q241) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q242 (Cash.L.packD _ _ q239))
                                                             have q244 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q224) (@Eq.refl Bool true)
                                                             have q245 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q235) (@Eq.refl Bool true)
                                                             have q246 := @Cash.Proof.mulL ℝ _ q232 q241 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q227 (Cash.Proof.leaf ⟨0, 1, 0⟩ q235) (Cash.Proof.node q227 (Cash.Proof.leaf
                                                               ⟨0, 1, 0⟩ q235)) q244 q245 q238
                                                             have q247 := Cash.Proof.hadd _ _ _ _ _ q234 (Cash.Proof.heqMul _ _ _ q243 q246) (@Cash.Proof.left0 ℝ _ q232 _ _ _ _ (@Cash.Proof.right0 ℝ _ q227 _ q232 _ _ q225
                                                               (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                             have q248 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q221 q247 (@Cash.Proof.left1 ℝ _ q217 q50 _ _ _ (@Cash.Proof.right0 ℝ _ _ _ q50 _ _ (@Cash.Proof.aj ℝ _ q50 _)
                                                               (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q217 _))
                                                             have q249 := Cash.Proof.both _ _ _ _ _ _ _ q160 q90 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                             have q250 := @Cash.Proof.cLeaf ℝ q8 q151 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q251 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log (rexp g))) q250
                                                             have q252 := @Cash.Proof.normSub ℝ _ g (log (rexp g)) q103 q172 (Cash.Proof.node q172 q103) (@Cash.Proof.normAtom ℝ q8 g) q251 (@Cash.Proof.ajs ℝ q8 q103 q172)
                                                             have q253 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q252 (And.right (Cash.L.Rules.exp g))
                                                             have q254 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q158 q95) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q249 (Cash.L.packD _ _ q253))
                                                             have q255 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q151) rfl
                                                             have q256 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q89) rfl
                                                             have q257 := Cash.Proof.mulL _ _ _ _ _ _ q255 q256 (@Cash.Proof.aj ℝ q8 q172 q103)
                                                             have q258 := Cash.Proof.both _ _ _ _ _ _ _ q81 q100 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                             have q259 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q260 := Cash.Proof.both _ _ _ _ _ _ _ q259 q90 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                             have q261 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ g _ q103 _ _ (@Cash.Proof.normAtom ℝ q8 g) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                               (@Cash.Proof.normOne ℝ _) q81) (@Cash.Proof.ajs ℝ _ q103 _)) hg
                                                             have q262 := Cash.L.negD _ _ 6 q258 (Cash.L.negD _ _ 5 q260 (Cash.L.packD _ _ q261))
                                                             have q263 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q103) Cash.Proof.Kind.ge q262
                                                             have q264 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                             have q265 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q89) rfl
                                                             have q266 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 6, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨6, 0, 0⟩ q89)
                                                             have q267 := Cash.Proof.hmul _ _ _ _ _ q263 (@Cash.Proof.hpos ℝ q8 (⟨6, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q264 q265 q266)
                                                             let q269 := Cash.Proof.leaf ⟨0, 1, 0⟩ q108
                                                             let q270 := Cash.Proof.node q162 (Cash.Proof.node q241 q269)
                                                             have q271 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q5 q5 _ _ (@Cash.Proof.normAtom ℝ q8 q5) (@Cash.Proof.normAtom ℝ q8 q5) (@Cash.Proof.normAtom ℝ q8 q9))
                                                               (@Cash.Proof.normAtom ℝ q8 (log q5⁻¹))
                                                             have q272 := @Cash.Proof.cLeaf ℝ q8 q150 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q273 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q235) q109 q241 Cash.Proof.z q109 q240 (@Cash.Proof.azl ℝ q8 q109)
                                                             have q274 := Cash.Proof.both _ _ _ _ _ _ _ q272 q273 (@Cash.Proof.azl ℝ q8 q109)
                                                             have q275 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q153 q271 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q26) q25 (@Cash.Proof.aj ℝ q8 q162 q241) q274
                                                             have q276 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q11) rfl
                                                             have q277 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨4, 0, 0⟩) rfl) q276 q140
                                                             have q279 := fun (q268 : Cash.L.D q270 3) => Cash.L.orClash _ _ _ _ q275 q277 (@Cash.L.negD ℝ _ q270 _ 3 (@Cash.Proof.both ℝ _ q162 _ q185 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q150 _ _
                                                               (@Eq.refl Bool true)) (@Cash.Proof.both ℝ _ q241 q269 _ q109 _ _ _ q236 q112 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) q268)
                                                             have q280 := @Cash.L.unpackD ℝ q8 q270 Cash.Proof.Kind.eq (Cash.L.refute _ _ q279)
                                                             have q281 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q267 q280 (@Cash.Proof.both ℝ _ _ _ q162 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q162) (@Cash.Proof.right1 ℝ _ q241 q269 _ _ _
                                                               (@Cash.Proof.aj ℝ _ _ q269) (@Cash.Proof.aj ℝ _ q241 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                             have q282 := @Cash.Proof.aLeaf ℝ q8 q89 (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨7, 0, 0⟩) rfl
                                                             have q283 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨7, 0, 0⟩ q89) q269
                                                             let q284 := Cash.Proof.node (Cash.Proof.leaf ⟨7, 0, 0⟩ q89) q269
                                                             have q285 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨6, 0, 0⟩ q89) q269 q103 (Cash.Proof.leaf ⟨7, 0, 0⟩ q89) q284 q282 q283
                                                             have q286 := Cash.Proof.left1 _ _ _ _ _ q285 (@Cash.Proof.aj ℝ q8 q172 q284)
                                                             let q287 := Cash.Proof.node q172 q284
                                                             have q288 := Cash.Proof.right1 _ _ _ _ _ q286 (@Cash.Proof.aj ℝ q8 q241 q287)
                                                             have q289 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6, 0⟩ Cash.Proof.eps) q162) (Cash.Proof.node q241 q287)
                                                             have q290 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q254 q257) q281 (Cash.Proof.right1 _ _ _ _ _ q288 q289)
                                                             have q291 := @Cash.Proof.left1 ℝ _ q50 (Cash.Proof.leaf ⟨0, 1, 0⟩ q235) q241 Cash.Proof.z q50 q240 (@Cash.Proof.azr ℝ q8 q50)
                                                             have q292 := @Cash.Proof.aLeaf ℝ q8 q89 (⟨0, 8, 0⟩) (⟨7, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             let q293 := Cash.Proof.node q95 q269
                                                             have q294 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨7, 0, 0⟩ q89) q269 (Cash.Proof.leaf ⟨0, 8, 0⟩ q89) q95 q293 q292 (@Cash.Proof.aj ℝ q8 q95 q269)
                                                             have q295 := Cash.Proof.right1 _ _ _ _ _ q294 (@Cash.Proof.aj ℝ q8 q172 q293)
                                                             let q296 := Cash.Proof.node q172 q293
                                                             have q297 := Cash.Proof.both _ _ _ _ _ _ _ q291 q295 (@Cash.Proof.aj ℝ q8 q50 q296)
                                                             let q298 := Cash.Proof.node q217 q162
                                                             have q299 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 6, 0⟩ Cash.Proof.eps) q298
                                                             have q300 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q217 q162) q299
                                                             have q301 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6, 0⟩ Cash.Proof.eps) q298) (Cash.Proof.node q50 q296)
                                                             have q302 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q248 q290 (Cash.Proof.both _ _ _ _ _ _ _ q300 q297 q301)
                                                             have q303 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                                             have q304 := @Cash.Proof.left1 ℝ _ q107 q185 q162 Cash.Proof.z q107 q272 (@Cash.Proof.azr ℝ q8 q107)
                                                             have q305 := Cash.Proof.both _ _ _ _ _ _ _ q58 q93 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                             have q306 := Cash.Proof.both _ _ _ _ _ _ _ q305 q304 (@Cash.Proof.azl ℝ q8 q107)
                                                             have q307 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨6, 0, 0⟩ Cash.Proof.eps) q211 (Cash.Proof.leaf ⟨0, 6, 0⟩ Cash.Proof.eps) q298 Cash.Proof.z q107 q107 q303 q306
                                                               (@Cash.Proof.azl ℝ q8 q107)
                                                             have q308 := Cash.Proof.both _ _ _ _ _ _ _ q90 q142 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                             have q309 := Cash.Proof.both _ _ _ _ _ _ _ q250 q308 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                             have q310 := Cash.Proof.right1 _ _ _ _ _ q309 (@Cash.Proof.azr ℝ q8 q50)
                                                             have q311 := Cash.Proof.both _ _ _ _ _ _ _ q307 q310 (@Cash.Proof.aj ℝ q8 q107 q50)
                                                             have q312 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q215 q302 q311
                                                             have q314 := fun (q1 : ¬2 * (4 * rexp g / q5) ≤ q6 / 2) => have q37 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q36 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                               have q41 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 7⟩) rfl) q40 (Cash.L.packD _ _ q37) :); have q45 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8
                                                               (⟨8, 0, 0⟩) rfl) q44 q41 :); have q54 := (fun (q7 : Cash.L.D q17 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                               (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q12) q46 q48 q51 _ _ _ _ q52 q20 q45 q7 (@Eq.refl Bool true) :); have q55 := (@Cash.L.unpackD ℝ q8 q17 Cash.Proof.Kind.gt
                                                               (Cash.L.refute _ _ q54) :); have q313 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q55 q312 (@Cash.Proof.both ℝ _ q14 _ q107 q50 _ _ _ (@Cash.Proof.cLeaf ℝ _ q13 _ _
                                                               (@Eq.refl Bool true)) q49 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q313 :)
                                                             exact Classical.byContradiction q314)
  unfold d at *
  have q := fee_pos (t := -t + exp (-32*g))
  have p := nonneg (exp_pos (8*g)).le
  linear_combination fee (-t + exp (-32*g)) * extra + price (exp (8*g)) * sum +
    (4 * exp g / exp (8*g)) * le + miss + low

end Pad

lemma Integer.pad {K α : Type} [Field K] {x : α → K} {g : ℝ} (h : Integer g x) :
    ∃ f : α → Pad (exp g), x = Pad.read K ∘ f := by
  choose z e b using h
  exact ⟨fun a => Pad.of (z a) (b a),funext e⟩

end OAI.NumberTheory.RankCircuits.Sharp
