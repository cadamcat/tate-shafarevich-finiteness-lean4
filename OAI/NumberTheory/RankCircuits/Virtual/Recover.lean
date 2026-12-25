-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Virtual.Execute
public import OAI.NumberTheory.RankCircuits.Virtual.Mesh

/-!
# Horizontal recovery
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : World S v α}
  {z w : Sig S L α}

namespace World

variable {F : Frame S} {U V : Set F.M} {s : Gates F} {f : Fence F}
  {x y : ℝ}


lemma recover (hx : W.Eval x z) (hy : W.Eval y z)
    (h : F.Window U) {b : ℝ}
    (known : ∀ V, IsCell V → V ⊆ U → ∀ t : ℝ, (∀ k ∈ V, t ≤ b+(y-x)*k.fst) →
      ‖W.e x F V (W.val x z)‖ ≤ exp (-t)) :
    ‖W.e y F U (W.val y z)‖ ≤ exp (-b) := by
  refine le_exp_slack fun ε he => ?_
  obtain ⟨i,hi⟩ := h.bounded
  obtain ⟨T,m⟩ := mesh F i (by (set_option backward.isDefEq.respectTransparency false in
                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                let q3 := |y - x| + 1
                                let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                have q5 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                have q6 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q5
                                have q7 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre ε 1 Cash.Proof.eps)
                                have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q7 rfl
                                have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ε) q6 q8
                                have q10 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps)
                                have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preL ε _ _ _ 1 q10) (@Eq.refl Bool true)
                                have q12 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 ε 2) q9) (@Cash.Proof.normAtom ℝ q4 (q3⁻¹)) q11
                                have q13 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (ε / 2) q3) q12
                                have q14 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre ε 1 (Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (Cash.Proof.normNeg _ _ _ q13 q14) (@Cash.Proof.azl ℝ _ _)
                                have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                have q18 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
                                have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ε) q17 q18
                                have q20 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19 he
                                have q23 := fun (q21 : 0 < q3⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (q3⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4)
                                  (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q21
                                have q25 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|y - x|)) (@Cash.Proof.normOne ℝ q4) (@Cash.Proof.ajs ℝ _ _ _)
                                have q26 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q27 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre |y - x| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q28 := Cash.Proof.both _ _ _ _ _ _ _ q26 q27 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                have q29 := @Cash.Proof.azl ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |y - x| 1 Cash.Proof.eps)))
                                have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (Cash.Proof.normNeg _ _ _ q25 q28) q29
                                have q32 := fun (q24 : q3 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q30 q24
                                have q33 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 q3))
                                have q35 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|y - x|)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4)
                                  (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (@Cash.Rules.abs_rule ℝ q4 (y - x)))
                                have q36 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) q35 (@Cash.Proof.aj ℝ _ _ _)
                                have q38 := fun (q34 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |y - x| 1 Cash.Proof.eps)))) =>
                                  have q37 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q34 q36 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                  (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q37 :)
                                have q39 := Or.resolve_right (Or.imp q23 q32 (And.left q33)) q38
                                have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL ε _ _ _ 1 q10) rfl
                                have q41 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre ε 1 (Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps))
                                have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q41 (@Eq.refl Bool true)
                                have q43 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q20 q39 q40) (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q42
                                have q45 := fun (q1 : ¬0 < ε / 2 / q3) => have q16 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 (@Cash.Proof.negLT ℝ _ _ _ q1) :); have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q16 q43
                                  (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) :); (Cash.Proof.hfalse q44 :)
                                exact Classical.byContradiction q45) : 0 < (ε/2)/(|y-x|+1))
  let := W.ultra y
  refine m.use (glue (W.action y) F (W.val y z) _) h.cell hi ?_
  intro j hj V hV vu vj
  have osc (k) (hk : k ∈ V) : |(y-x)*(k.fst - j.a)| ≤ ε/2 := by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := WithLp.fst k
     let q3 := (y - x) * (q2 - j.a)
     let q4 := |q3|
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q7 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q8 := |q3|
     let q9 := Cash.Proof.pre y 1 Cash.Proof.eps
     have q10 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q9)
     have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
     let q12 := Cash.Proof.pre x 1 Cash.Proof.eps
     have q13 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q12)
     have q14 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q13 rfl
     have q15 := Cash.Proof.mulL _ _ _ _ _ _ q11 q14 (@Cash.Proof.ajs ℝ _ _ _)
     have q16 := Cash.Proof.preR j.a _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q9)
     have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q16 rfl
     have q18 := Cash.Proof.preR j.a _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q12)
     have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q18 rfl
     have q20 := Cash.Proof.mulL _ _ _ _ _ _ q17 q19 (@Cash.Proof.ajs ℝ _ _ _)
     let q21 := Cash.Proof.pre q2 1 q12
     let q22 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
     let q23 := Cash.Proof.pre q2 1 q9
     let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
     let q25 := Cash.Proof.node q22 q24
     let q26 := Cash.Proof.pre j.a 1 q12
     let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
     let q28 := Cash.Proof.pre j.a 1 q9
     let q29 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
     let q30 := Cash.Proof.node q27 q29
     have q31 := Cash.Proof.mulR _ _ _ _ _ _ q15 q20 (@Cash.Proof.aj ℝ q7 q25 q30)
     have q32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ y x _ _ _ (@Cash.Proof.normAtom ℝ _ y) (@Cash.Proof.normNeg ℝ _ x _ _ (@Cash.Proof.normAtom ℝ _ x) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.aj ℝ _ _ _)) q31
     let q33 := Cash.Proof.pre q4 1 Cash.Proof.eps
     have q34 := @Cash.Proof.cLeaf ℝ q7 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q35 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q34
     let q36 := Cash.Proof.node q25 q30
     let q37 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
     have q38 := Cash.Proof.normSub _ _ _ _ _ q32 q35 (@Cash.Proof.aj ℝ q7 q36 q37)
     have q40 := fun (q6 : q8 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q38 q6
     have q42 := @Cash.Proof.cLeaf ℝ q7 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q43 := @Cash.Proof.cLeaf ℝ q7 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q44 := Cash.Proof.both _ _ _ _ _ _ _ q42 q43 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q45 := @Cash.Proof.cLeaf ℝ q7 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q46 := @Cash.Proof.cLeaf ℝ q7 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q47 := Cash.Proof.both _ _ _ _ _ _ _ q45 q46 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q48 := Cash.Proof.both _ _ _ _ _ _ _ q44 q47 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q49 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q32 q48) q35 (@Cash.Proof.aj ℝ _ _ q37)
     have q51 := fun (q41 : q8 = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q49 q41
     have q52 := And.right (And.right (@Cash.Rules.abs_rule ℝ q7 q3))
     let q54 := |y - x|
     let q55 := q54 + 1
     have q56 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q57 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q7 2) q56
     let q58 := Cash.Proof.pre ε 1 Cash.Proof.eps
     have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q58) rfl
     have q60 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 ε) q57 q59
     let q61 := q55⁻¹
     let q62 := Cash.Proof.pre q61 1 Cash.Proof.eps
     have q63 := Cash.Proof.preL ε _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q62)
     have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q63 (@Eq.refl Bool true)
     have q65 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 ε 2) q60) (@Cash.Proof.normAtom ℝ q7 q61) q64
     have q66 := Eq.trans (@Cash.Rules.div_rule ℝ q7 (ε / 2) q55) q65
     have q67 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre j.b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q68 := Cash.Proof.pre j.a 1 Cash.Proof.eps
     have q69 := @Cash.Proof.cLeaf ℝ q7 q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q70 := Cash.Proof.both _ _ _ _ _ _ _ q67 q69 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q71 := @Cash.Proof.cLeaf ℝ q7 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q72 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 j.a) q71
     let q73 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre j.b 1 Cash.Proof.eps)
     let q74 := Cash.Proof.leaf ⟨0, 1, 0⟩ q68
     have q75 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 j.b) q72 (@Cash.Proof.aj ℝ q7 q73 q74)
     have q76 := Cash.Proof.normSub _ _ _ _ _ q66 (Cash.Proof.normNeg _ _ _ q75 q70) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q77 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q76 (@And.right _ _ (@And.right _ _ (@Mesh.tiny S F i T _ m j hj)))
     have q78 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q79 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q80 := Cash.Proof.both _ _ _ _ _ _ _ q78 q79 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q81 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q82 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 x) q81
     have q83 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
     have q84 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 y) q82 q83
     have q85 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q86 := Cash.Proof.both _ _ _ _ _ _ _ q85 q81 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q87 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q84 q80) q86
     have q88 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q54) q87 (@Cash.Proof.ajs ℝ _ _ _)
     have q89 := And.right (And.right (@Cash.Rules.abs_rule ℝ q7 (y - x)))
     have q90 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q88 (And.left q89)
     have q91 := Cash.Proof.preL j.b _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q9)
     have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q91 rfl
     have q93 := Cash.Proof.preL j.b _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q12)
     have q94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q93 rfl
     have q95 := Cash.Proof.mulR _ _ _ _ _ _ q92 q94 (@Cash.Proof.aj ℝ _ _ _)
     let q96 := Cash.Proof.pre q54 1 Cash.Proof.eps
     have q97 := Cash.Proof.preL j.b _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q96)
     have q98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q97 rfl
     let q99 := Cash.Proof.pre j.b 1 q9
     let q100 := Cash.Proof.pre j.b 1 q12
     let q101 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q99) (Cash.Proof.leaf ⟨1, 0, 0⟩ q100)
     let q102 := Cash.Proof.pre j.b 1 q96
     let q103 := Cash.Proof.leaf ⟨0, 1, 0⟩ q102
     have q104 := Cash.Proof.mulR _ _ _ _ _ _ q95 q98 (@Cash.Proof.aj ℝ q7 q101 q103)
     have q105 := Cash.Proof.preL q61 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q9)
     have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preL ε _ _ _ 1 q105) (@Eq.refl Bool true)
     have q107 := Cash.Proof.preL q61 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q12)
     have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (Cash.Proof.preL ε _ _ _ 1 q107) (@Eq.refl Bool true)
     let q109 := Cash.Proof.pre ε 1 (Cash.Proof.pre q61 1 q9)
     let q110 := Cash.Proof.pre ε 1 (Cash.Proof.pre q61 1 q12)
     have q111 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 1⟩ q109) (Cash.Proof.leaf ⟨0, 1, 1⟩ q110)
     have q112 := @Cash.Proof.preR ℝ _ q54 q62 Cash.Proof.eps q62 1 (@Cash.Proof.epsR ℝ q7 q62)
     let q113 := Cash.Proof.pre q54 1 q62
     have q114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.preL ℝ _ ε q62 q96 q113 1 q112) (@Eq.refl Bool true)
     have q115 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q106 q108 q111) q114 (@Cash.Proof.ajs ℝ _ _ _)
     have q116 := Cash.Proof.preL j.a _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q9)
     have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q116 rfl
     have q118 := Cash.Proof.preL j.a _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q12)
     have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q118 rfl
     have q120 := Cash.Proof.mulR _ _ _ _ _ _ q117 q119 (@Cash.Proof.ajs ℝ _ _ _)
     have q121 := Cash.Proof.preL j.a _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q96)
     have q122 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q121 rfl
     let q123 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
     let q124 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
     let q125 := Cash.Proof.node q123 q124
     let q126 := Cash.Proof.pre j.a 1 q96
     let q127 := Cash.Proof.leaf ⟨1, 0, 0⟩ q126
     have q128 := Cash.Proof.mulR _ _ _ _ _ _ q120 q122 (@Cash.Proof.aj ℝ q7 q125 q127)
     have q129 := Cash.Proof.mulL _ _ _ _ _ _ q115 q128 (@Cash.Proof.both ℝ _ _ _ q125 q127 _ _ _ (@Cash.Proof.aj ℝ _ _ q125) (@Cash.Proof.left1 ℝ _ _ _ q127 _ _ (@Cash.Proof.ajs ℝ _ _ q127) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.aj ℝ _ _ _))
     have q130 := Cash.Proof.mulL _ _ _ _ _ _ q104 q129 (@Cash.Proof.ajs ℝ _ _ _)
     let q131 := Cash.Proof.pre ε 1 q113
     have q132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q7 q131) (@Eq.refl Bool true)
     have q133 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q26) rfl
     have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q28) rfl
     have q135 := Cash.Proof.mulL _ _ _ _ _ _ q133 q134 (@Cash.Proof.aj ℝ _ _ _)
     let q136 := Cash.Proof.leaf ⟨1, 0, 3⟩ q131
     let q137 := Cash.Proof.leaf ⟨0, 1, 1⟩ q26
     let q138 := Cash.Proof.leaf ⟨1, 0, 1⟩ q28
     have q139 := @Cash.Proof.aj ℝ q7 q136 (Cash.Proof.node q137 q138)
     have q140 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q7 q110) (@Eq.refl Bool true)
     have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q126) (@Eq.refl Bool true)
     have q142 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q7 q109) (@Eq.refl Bool true)
     let q143 := Cash.Proof.leaf ⟨1, 0, 1⟩ q126
     let q144 := Cash.Proof.leaf ⟨1, 0, 3⟩ q109
     have q145 := Cash.Proof.mulL _ _ _ _ _ _ q141 q142 (@Cash.Proof.aj ℝ q7 q143 q144)
     let q146 := Cash.Proof.leaf ⟨0, 1, 3⟩ q110
     let q147 := Cash.Proof.node q143 q144
     have q148 := Cash.Proof.mulL _ _ _ _ _ _ q140 q145 (@Cash.Proof.aj ℝ q7 q146 q147)
     have q149 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q132 q135 q139) q148 (@Cash.Proof.aj ℝ _ _ _)
     have q150 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q102) (@Eq.refl Bool true)
     have q151 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q99) rfl
     have q152 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q100) rfl
     have q153 := Cash.Proof.mulL _ _ _ _ _ _ q151 q152 (@Cash.Proof.aj ℝ _ _ _)
     let q154 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q99) (Cash.Proof.leaf ⟨1, 0, 1⟩ q100)
     let q155 := Cash.Proof.leaf ⟨0, 1, 1⟩ q102
     have q156 := Cash.Proof.mulL _ _ _ _ _ _ q153 q150 (@Cash.Proof.aj ℝ q7 q154 q155)
     have q157 := Cash.Proof.mulL _ _ _ _ _ _ q149 q156 (@Cash.Proof.aj ℝ _ _ _)
     have q158 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q77 q90 q130) (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q157
     let q159 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q160 := @Cash.Proof.cLeaf ℝ q7 q159 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q161 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q160
     let q162 := Cash.Proof.leaf ⟨0, 1, 0⟩ q159
     have q163 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 j.b) q161 (@Cash.Proof.aj ℝ q7 q73 q162)
     have q164 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q163 (And.right (@vj _ hk))
     have q165 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q9)
     have q166 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q165 rfl
     have q167 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q12)
     have q168 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q167 rfl
     have q169 := Cash.Proof.mulR _ _ _ _ _ _ q166 q168 (@Cash.Proof.ajs ℝ _ _ _)
     have q170 := Cash.Proof.preR q54 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q159)
     have q171 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q170 rfl
     let q172 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
     let q173 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
     let q174 := Cash.Proof.node q172 q173
     let q175 := Cash.Proof.pre q54 1 q159
     let q176 := Cash.Proof.leaf ⟨0, 1, 0⟩ q175
     have q177 := Cash.Proof.mulR _ _ _ _ _ _ q169 q171 (@Cash.Proof.aj ℝ q7 q174 q176)
     have q178 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
     have q179 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 rfl
     have q180 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q93 rfl
     have q181 := Cash.Proof.mulR _ _ _ _ _ _ q179 q180 (@Cash.Proof.aj ℝ _ _ _)
     let q182 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q99) (Cash.Proof.leaf ⟨0, 1, 0⟩ q100)
     let q183 := Cash.Proof.leaf ⟨1, 0, 0⟩ q102
     have q184 := Cash.Proof.mulR _ _ _ _ _ _ q181 q178 (@Cash.Proof.aj ℝ q7 q182 q183)
     have q185 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.node q182 q183) (Cash.Proof.node q174 q176)
     have q186 := Cash.Proof.hmul _ _ _ _ _ q164 q90 (Cash.Proof.mulL _ _ _ _ _ _ q184 q177 q185)
     have q187 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q175) (@Eq.refl Bool true)
     have q188 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q21) rfl
     have q189 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q23) rfl
     have q190 := Cash.Proof.mulL _ _ _ _ _ _ q188 q189 (@Cash.Proof.aj ℝ _ _ _)
     let q191 := Cash.Proof.leaf ⟨1, 0, 1⟩ q21
     let q192 := Cash.Proof.leaf ⟨0, 1, 1⟩ q23
     let q193 := Cash.Proof.node q191 q192
     let q194 := Cash.Proof.leaf ⟨0, 1, 1⟩ q175
     have q195 := Cash.Proof.mulL _ _ _ _ _ _ q190 q187 (@Cash.Proof.aj ℝ q7 q193 q194)
     have q196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q102) rfl
     have q197 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q99) rfl
     have q198 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q100) rfl
     have q199 := Cash.Proof.mulL _ _ _ _ _ _ q197 q198 (@Cash.Proof.aj ℝ _ _ _)
     let q200 := Cash.Proof.leaf ⟨1, 0, 1⟩ q99
     let q201 := Cash.Proof.leaf ⟨0, 1, 1⟩ q100
     let q202 := Cash.Proof.node q200 q201
     let q203 := Cash.Proof.leaf ⟨1, 0, 1⟩ q102
     have q204 := Cash.Proof.mulL _ _ _ _ _ _ q199 q196 (@Cash.Proof.aj ℝ q7 q202 q203)
     have q205 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q193 q194) (Cash.Proof.node q202 q203)
     have q206 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q186 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q195 q204 q205)
     have q207 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q206 q164 (@Cash.Proof.both ℝ _ _ _ q73 q162 _ _ _ (@Cash.Proof.left0 ℝ _ q193 q194 q73 _ _ (@Cash.Proof.aj ℝ _ q193 q73) (@Cash.Proof.aj ℝ _ _ q194))
       (@Cash.Proof.left1 ℝ _ q202 q203 q162 _ _ (@Cash.Proof.aj ℝ _ q203 q162) (@Cash.Proof.aj ℝ _ q202 _)) (@Cash.Proof.aj ℝ _ _ _))
     let q208 := Cash.Proof.node q136 q191
     have q209 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q136 q191) (@Cash.Proof.aj ℝ q7 q208 q192)
     let q210 := Cash.Proof.node q138 q73
     have q211 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q138 q73) (@Cash.Proof.aj ℝ q7 q137 q210)
     let q212 := Cash.Proof.node q208 q192
     let q213 := Cash.Proof.node q137 q210
     have q214 := Cash.Proof.both _ _ _ _ _ _ _ q209 q211 (@Cash.Proof.aj ℝ q7 q212 q213)
     let q215 := Cash.Proof.node q146 q147
     let q216 := Cash.Proof.node q212 q213
     let q217 := Cash.Proof.node q194 q215
     have q218 := Cash.Proof.both _ _ _ _ _ _ _ q214 (@Cash.Proof.ajs ℝ q7 q215 q194) (@Cash.Proof.aj ℝ q7 q216 q217)
     have q219 := @Cash.Proof.cLeaf ℝ q7 q102 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q220 := @Cash.Proof.right0 ℝ _ q203 q162 q155 Cash.Proof.z q162 q219 (@Cash.Proof.azl ℝ q7 q162)
     have q221 := @Cash.Proof.cLeaf ℝ q7 q99 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q222 := @Cash.Proof.cLeaf ℝ q7 q100 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q223 := Cash.Proof.both _ _ _ _ _ _ _ q221 q222 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q224 := Cash.Proof.both _ _ _ _ _ _ _ q223 q220 (@Cash.Proof.azl ℝ q7 q162)
     have q225 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q216 q217) q162
     have q226 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q158 q207 (Cash.Proof.both _ _ _ _ _ _ _ q218 q224 q225)
     have q227 := @Cash.Proof.cLeaf ℝ q7 q58 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q228 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 ε 2) q60) q227
     have q229 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q228 (@Cash.Proof.aj ℝ _ _ _)
     have q231 := And.left (And.right (@Cash.Rules.abs_rule ℝ q7 (y - x)))
     have q232 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q54 _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q54) (Cash.Proof.normNeg _ _ _ q84 q80) (@Cash.Proof.ajs ℝ _ _ _)) q231
     have q233 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q91 rfl
     have q234 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q93 rfl
     have q235 := Cash.Proof.mulR _ _ _ _ _ _ q233 q234 (@Cash.Proof.aj ℝ _ _ _)
     have q236 := Cash.Proof.mulR _ _ _ _ _ _ q235 q178 (@Cash.Proof.aj ℝ q7 q101 q183)
     have q237 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q165 rfl
     have q238 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q167 rfl
     have q239 := Cash.Proof.mulR _ _ _ _ _ _ q237 q238 (@Cash.Proof.ajs ℝ q7 q24 q22)
     have q240 := @Cash.Proof.mulR ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q96) q162 q25 q176 (Cash.Proof.node q25 q176) q239 q171 (@Cash.Proof.aj ℝ q7 q25 q176)
     have q241 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.node q101 q183) (Cash.Proof.node q25 q176)
     have q242 := Cash.Proof.hmul _ _ _ _ _ q164 q232 (Cash.Proof.mulL _ _ _ _ _ _ q236 q240 q241)
     have q243 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q21) rfl
     have q244 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q23) rfl
     have q245 := Cash.Proof.mulL _ _ _ _ _ _ q243 q244 (@Cash.Proof.aj ℝ _ _ _)
     let q246 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q21) (Cash.Proof.leaf ⟨1, 0, 1⟩ q23)
     have q247 := Cash.Proof.mulL _ _ _ _ _ _ q245 q187 (@Cash.Proof.aj ℝ q7 q246 q194)
     have q248 := Cash.Proof.mulL _ _ _ _ _ _ q153 q196 (@Cash.Proof.aj ℝ q7 q154 q203)
     let q249 := Cash.Proof.node q154 q203
     have q250 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q246 q194) q249
     have q251 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q242 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q247 q248 q250)
     have q253 := @Cash.Proof.cLeaf ℝ q7 q23 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q254 := @Cash.Proof.cLeaf ℝ q7 q21 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q255 := @Cash.Proof.left1 ℝ _ q136 q191 (Cash.Proof.leaf ⟨0, 1, 1⟩ q21) Cash.Proof.z q136 q254 (@Cash.Proof.azr ℝ q7 q136)
     have q256 := Cash.Proof.both _ _ _ _ _ _ _ q255 q253 (@Cash.Proof.azr ℝ q7 q136)
     have q257 := Cash.Proof.left0 _ _ _ _ _ q256 (@Cash.Proof.aj ℝ q7 q136 q213)
     have q258 := @Cash.Proof.aLeaf ℝ q7 q175 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
     let q259 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
     let q260 := Cash.Proof.node q146 q259
     have q261 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q146 q259) (@Cash.Proof.aj ℝ q7 q260 q147)
     let q262 := Cash.Proof.node q260 q147
     have q263 := Cash.Proof.both _ _ _ _ _ _ _ q258 q261 (@Cash.Proof.aj ℝ q7 q176 q262)
     let q264 := Cash.Proof.node q136 q213
     let q265 := Cash.Proof.node q176 q262
     have q266 := Cash.Proof.both _ _ _ _ _ _ _ q257 q263 (@Cash.Proof.aj ℝ q7 q264 q265)
     let q267 := Cash.Proof.node q203 q162
     let q268 := Cash.Proof.leaf ⟨0, 1, 1⟩ q58
     have q269 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q162 q203) (@Cash.Proof.aj ℝ q7 q267 q268)
     let q270 := Cash.Proof.node q267 q268
     have q271 := Cash.Proof.right1 _ _ _ _ _ q269 (@Cash.Proof.aj ℝ q7 q154 q270)
     have q272 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q264 q265) (Cash.Proof.node q154 q270)
     have q274 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (Cash.Proof.preL ε _ _ _ 1 q105) rfl
     have q275 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preL ε _ _ _ 1 q107) rfl
     let q276 := Cash.Proof.leaf ⟨0, 1, 1⟩ q109
     let q277 := Cash.Proof.leaf ⟨1, 0, 1⟩ q110
     have q278 := Cash.Proof.mulR _ _ _ _ _ _ q274 q275 (@Cash.Proof.ajs ℝ q7 q276 q277)
     let q279 := Cash.Proof.leaf ⟨1, 0, 1⟩ q131
     have q280 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.node q277 q276) q279
     have q281 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q116 rfl
     have q282 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q118 rfl
     have q283 := Cash.Proof.mulR _ _ _ _ _ _ q281 q282 (@Cash.Proof.ajs ℝ q7 q29 q27)
     have q284 := @Cash.Proof.mulR ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q96) (Cash.Proof.leaf ⟨1, 0, 0⟩ q68) q30 q127 (Cash.Proof.node q30 q127) q283 q122
       (@Cash.Proof.aj ℝ q7 q30 q127)
     let q285 := Cash.Proof.node q127 q276
     have q286 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q276 q127) (@Cash.Proof.aj ℝ q7 q277 q285)
     let q287 := Cash.Proof.node q279 q30
     let q288 := Cash.Proof.node q277 q285
     have q289 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q279 q30) q286 (@Cash.Proof.aj ℝ q7 q287 q288)
     have q290 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q278 q114 q280) q284 q289
     have q291 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q91 rfl
     have q292 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q93 rfl
     have q293 := Cash.Proof.mulR _ _ _ _ _ _ q291 q292 (@Cash.Proof.aj ℝ _ _ _)
     have q294 := Cash.Proof.mulR _ _ _ _ _ _ q293 q98 (@Cash.Proof.aj ℝ q7 q182 q103)
     have q295 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.node q182 q103) (Cash.Proof.node q287 q288)
     have q296 := Cash.Proof.hmul _ _ _ _ _ q77 q232 (Cash.Proof.mulL _ _ _ _ _ _ q294 q290 q295)
     have q297 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q26) rfl
     have q298 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q28) rfl
     have q299 := Cash.Proof.mulL _ _ _ _ _ _ q297 q298 (@Cash.Proof.aj ℝ _ _ _)
     let q300 := Cash.Proof.leaf ⟨1, 0, 1⟩ q26
     let q301 := Cash.Proof.leaf ⟨0, 1, 1⟩ q28
     let q302 := Cash.Proof.node q300 q301
     have q303 := Cash.Proof.mulL _ _ _ _ _ _ q132 q299 (@Cash.Proof.aj ℝ q7 q136 q302)
     have q304 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q7 q110) rfl
     have q305 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q7 q109) rfl
     let q306 := Cash.Proof.leaf ⟨0, 1, 3⟩ q109
     have q307 := Cash.Proof.mulL _ _ _ _ _ _ q141 q305 (@Cash.Proof.aj ℝ q7 q143 q306)
     let q308 := Cash.Proof.leaf ⟨1, 0, 3⟩ q110
     let q309 := Cash.Proof.node q143 q306
     have q310 := Cash.Proof.mulL _ _ _ _ _ _ q304 q307 (@Cash.Proof.aj ℝ q7 q308 q309)
     let q311 := Cash.Proof.node q308 q309
     have q312 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q136 q302) q311
     have q313 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q303 q310 q312) (@Cash.Proof.mulL ℝ _ q182 q103 _ q202 q155 _ q199 q150 (@Cash.Proof.aj ℝ _ q202 q155)) (@Cash.Proof.aj ℝ _ _ _)
     have q314 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q296 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q313
     let q315 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre j.b 1 Cash.Proof.eps)
     let q316 := Cash.Proof.node q301 q315
     have q317 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q301 q315) (@Cash.Proof.aj ℝ q7 q300 q316)
     let q318 := Cash.Proof.node q300 q316
     have q319 := Cash.Proof.left1 _ _ _ _ _ q317 (@Cash.Proof.aj ℝ q7 q136 q318)
     let q320 := Cash.Proof.node q136 q318
     have q321 := Cash.Proof.left0 _ _ _ _ _ q319 (@Cash.Proof.aj ℝ q7 q320 q311)
     have q322 := @Cash.Proof.aj ℝ q7 q155 (Cash.Proof.leaf ⟨1, 0, 0⟩ q68)
     let q323 := Cash.Proof.pre ε 1 q62
     let q324 := Cash.Proof.leaf ⟨1, 0, 1⟩ q323
     let q325 := Cash.Proof.node q201 q324
     have q326 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q201 q324) (@Cash.Proof.aj ℝ q7 q200 q325)
     let q327 := Cash.Proof.node q200 q325
     let q328 := Cash.Proof.node q155 (Cash.Proof.leaf ⟨1, 0, 0⟩ q68)
     have q329 := Cash.Proof.both _ _ _ _ _ _ _ q326 q322 (@Cash.Proof.aj ℝ q7 q327 q328)
     have q330 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q320 q311) (Cash.Proof.node q327 q328)
     have q331 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q314 q77 (Cash.Proof.both _ _ _ _ _ _ _ q321 q329 q330)
     have q333 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q54) (@Cash.Proof.normOne ℝ q7) (@Cash.Proof.ajs ℝ _ _ _)
     have q334 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q335 := @Cash.Proof.cLeaf ℝ q7 q96 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q336 := Cash.Proof.both _ _ _ _ _ _ _ q334 q335 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     let q337 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q96)
     have q338 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) (Cash.Proof.normNeg _ _ _ q333 q336) (@Cash.Proof.azl ℝ q7 q337)
     have q340 := fun (q332 : q55 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q338 q332
     have q342 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q62) rfl
     have q343 := Cash.Proof.preL q54 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q62)
     have q344 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q343 (@Eq.refl Bool true)
     have q345 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q62) (Cash.Proof.leaf ⟨1, 0, 0⟩ q113)
     have q346 := Cash.Proof.normMul _ _ _ _ _ q333 (@Cash.Proof.normAtom ℝ q7 q61) (Cash.Proof.mulL _ _ _ _ _ _ q342 q344 q345)
     have q347 := @Cash.Proof.cLeaf ℝ q7 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q348 := @Cash.Proof.cLeaf ℝ q7 q113 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q349 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q62) (Cash.Proof.leaf ⟨1, 0, 0⟩ q113) (Cash.Proof.leaf ⟨0, 1, 0⟩ q62) (Cash.Proof.leaf ⟨0, 1, 0⟩ q113) Cash.Proof.z Cash.Proof.z Cash.Proof.z q347 q348
       (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q350 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) (Cash.Proof.normNeg _ _ _ q346 q349) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q352 := fun (q341 : q55 * q61 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q350 q341
     have q353 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 q55))
     have q355 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q54 _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q54) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) (And.left (@Cash.Rules.abs_rule ℝ q7 (y - x)))
     have q356 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl) q355 (@Cash.Proof.aj ℝ _ _ _)
     have q358 := fun (q354 : Cash.Proof.Holds Cash.Proof.Kind.eq q337) => have q357 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q354 q356 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
       (@Cash.Proof.cLeaf ℝ _ q96 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q357 :)
     have q359 := Or.resolve_left (Or.imp q340 q352 (And.right (And.right q353))) q358
     have q360 := @Cash.Proof.preR ℝ _ ε q113 Cash.Proof.eps q113 1 (@Cash.Proof.epsR ℝ q7 q113)
     have q361 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q360 (@Eq.refl Bool true)
     have q362 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q58) rfl
     have q363 := Cash.Proof.preR ε _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q62)
     have q364 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q363 rfl
     let q365 := Cash.Proof.leaf ⟨0, 1, 0⟩ q323
     have q366 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q58) q365
     have q367 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.node q365 (Cash.Proof.leaf ⟨1, 0, 0⟩ q58)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q131)
     have q368 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q362 q364 q366) q361 q367
     have q369 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q131) rfl
     have q370 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q323) (@Eq.refl Bool true)
     let q371 := Cash.Proof.leaf ⟨0, 1, 1⟩ q323
     let q372 := Cash.Proof.leaf ⟨1, 0, 1⟩ q58
     have q373 := Cash.Proof.mulL _ _ _ _ _ _ q370 q59 (@Cash.Proof.aj ℝ q7 q371 q372)
     let q374 := Cash.Proof.leaf ⟨0, 1, 1⟩ q131
     have q375 := @Cash.Proof.aj ℝ q7 q374 (Cash.Proof.node q371 q372)
     have q376 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q359 q368) (Cash.Proof.mulL _ _ _ _ _ _ q369 q373 q375)
     have q377 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q165 rfl
     have q378 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q167 rfl
     have q379 := Cash.Proof.mulR _ _ _ _ _ _ q377 q378 (@Cash.Proof.ajs ℝ q7 q173 q172)
     have q380 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q116 rfl
     have q381 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q118 rfl
     have q382 := Cash.Proof.mulR _ _ _ _ _ _ q380 q381 (@Cash.Proof.ajs ℝ q7 q124 q123)
     let q383 := Cash.Proof.leaf ⟨1, 0, 0⟩ q159
     have q384 := @Cash.Proof.mulL ℝ _ q383 q74 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)) q174 q125 (Cash.Proof.node q174 q125) q379 q382 (@Cash.Proof.aj ℝ q7 q174 q125)
     have q385 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q170 rfl
     have q386 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q121 rfl
     let q387 := Cash.Proof.leaf ⟨1, 0, 0⟩ q175
     let q388 := Cash.Proof.leaf ⟨0, 1, 0⟩ q126
     have q389 := Cash.Proof.mulL _ _ _ _ _ _ q385 q386 (@Cash.Proof.aj ℝ q7 q387 q388)
     let q390 := Cash.Proof.node q387 q388
     have q391 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q174 q125) q390
     have q392 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ q383 q74 _ (@Cash.Proof.normAtom ℝ q7 q2) q72 (@Cash.Proof.aj ℝ _ q383 q74)) (And.left (@vj _ hk))
     have q393 := Cash.Proof.hmul _ _ _ _ _ q392 q232 (Cash.Proof.mulR _ _ _ _ _ _ q384 q389 q391)
     have q394 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q393 q392 (@Cash.Proof.aj ℝ _ _ _)
     let q395 := Cash.Proof.node q374 q172
     have q396 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q374 q172) (@Cash.Proof.aj ℝ q7 q395 q173)
     let q397 := Cash.Proof.node q395 q173
     have q398 := Cash.Proof.right0 _ _ _ _ _ q396 (@Cash.Proof.aj ℝ q7 q397 q125)
     let q399 := Cash.Proof.node q397 q125
     have q400 := Cash.Proof.right0 _ _ _ _ _ q398 (@Cash.Proof.aj ℝ q7 q399 q390)
     let q401 := Cash.Proof.node q372 q74
     have q402 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q372 q74) (@Cash.Proof.aj ℝ q7 q383 q401)
     let q403 := Cash.Proof.node q383 q401
     have q404 := Cash.Proof.left1 _ _ _ _ _ q402 (@Cash.Proof.aj ℝ q7 q371 q403)
     have q405 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q399 q390) (Cash.Proof.node q371 q403)
     have q406 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q376 q394 (Cash.Proof.both _ _ _ _ _ _ _ q400 q404 q405)
     have q407 := @Cash.Proof.aLeaf ℝ q7 q131 (⟨1, 0, 3⟩) (⟨0, 1, 1⟩) (⟨0, 1, 3⟩) rfl
     let q408 := Cash.Proof.leaf ⟨0, 1, 3⟩ q131
     have q409 := Cash.Proof.right0 _ _ _ _ _ q407 (@Cash.Proof.aj ℝ q7 q408 q172)
     let q410 := Cash.Proof.node q408 q172
     have q411 := Cash.Proof.right0 _ _ _ _ _ q409 (@Cash.Proof.aj ℝ q7 q410 q173)
     have q412 := @Cash.Proof.aLeaf ℝ q7 q26 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
     have q413 := @Cash.Proof.aLeaf ℝ q7 q28 (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) rfl
     let q414 := Cash.Proof.node q138 q315
     have q415 := @Cash.Proof.left0 ℝ _ q301 q315 q124 q138 q414 q413 (@Cash.Proof.aj ℝ q7 q138 q315)
     have q416 := Cash.Proof.both _ _ _ _ _ _ _ q412 q415 (@Cash.Proof.aj ℝ q7 q137 q414)
     have q417 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q410 q173) (Cash.Proof.node q137 q414)
     have q418 := @Cash.Proof.aLeaf ℝ q7 q126 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
     let q419 := Cash.Proof.leaf ⟨0, 1, 1⟩ q126
     have q420 := Cash.Proof.left0 _ _ _ _ _ q418 (@Cash.Proof.aj ℝ q7 q419 q306)
     let q421 := Cash.Proof.node q419 q306
     have q422 := Cash.Proof.left1 _ _ _ _ _ q420 (@Cash.Proof.aj ℝ q7 q308 q421)
     have q423 := @Cash.Proof.aj ℝ q7 q387 (Cash.Proof.node q308 q421)
     have q424 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q411 q416 q417) (Cash.Proof.right1 _ _ _ _ _ q422 q423) (@Cash.Proof.aj ℝ _ _ _)
     have q425 := @Cash.Proof.cLeaf ℝ q7 q323 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q426 := @Cash.Proof.left1 ℝ _ q201 q324 q371 Cash.Proof.z q201 q425 (@Cash.Proof.azr ℝ q7 q201)
     have q427 := @Cash.Proof.left1 ℝ _ q200 q325 q371 q201 q202 q426 (@Cash.Proof.aj ℝ q7 q200 q201)
     have q428 := Cash.Proof.right1 _ _ _ _ _ q71 (@Cash.Proof.azr ℝ q7 q372)
     let q429 := Cash.Proof.node q155 q383
     have q430 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q155 q383) q428 (@Cash.Proof.aj ℝ q7 q429 q372)
     let q431 := Cash.Proof.node q429 q372
     have q432 := Cash.Proof.both _ _ _ _ _ _ _ q427 q430 (@Cash.Proof.aj ℝ q7 q202 q431)
     have q433 := Cash.Proof.both _ _ _ _ _ _ _ q424 q432 (@Cash.Proof.aj ℝ _ _ _)
     have q434 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q331 q406 q433
     have q435 := @Cash.Proof.cLeaf ℝ q7 q131 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
     have q436 := @Cash.Proof.right0 ℝ _ q408 q172 q136 Cash.Proof.z q172 q435 (@Cash.Proof.azl ℝ q7 q172)
     have q437 := @Cash.Proof.right0 ℝ _ q410 q173 q136 q172 q174 q436 (@Cash.Proof.aj ℝ q7 q172 q173)
     have q438 := @Cash.Proof.aLeaf ℝ q7 q26 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
     have q439 := @Cash.Proof.aLeaf ℝ q7 q28 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
     have q440 := Cash.Proof.both _ _ _ _ _ _ _ q439 q67 (@Cash.Proof.azr ℝ q7 q124)
     have q441 := @Cash.Proof.both ℝ _ q137 q210 q137 q414 q123 q124 q125 q438 q440 (@Cash.Proof.aj ℝ q7 q123 q124)
     have q442 := @Cash.Proof.both ℝ _ q136 q213 (Cash.Proof.node q410 q173) (Cash.Proof.node q137 q414) q174 q125 (Cash.Proof.node q174 q125) q437 q441 (@Cash.Proof.aj ℝ q7 q174 q125)
     have q443 := @Cash.Proof.cLeaf ℝ q7 q175 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q444 := @Cash.Proof.cLeaf ℝ q7 q110 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
     have q445 := @Cash.Proof.left0 ℝ _ q146 q259 q308 Cash.Proof.z q259 q444 (@Cash.Proof.azl ℝ q7 q259)
     have q446 := @Cash.Proof.cLeaf ℝ q7 q126 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q447 := @Cash.Proof.cLeaf ℝ q7 q109 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
     have q448 := @Cash.Proof.both ℝ _ q143 q144 q419 q306 Cash.Proof.z Cash.Proof.z Cash.Proof.z q446 q447 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q449 := @Cash.Proof.both ℝ _ q260 q147 q308 q421 q259 Cash.Proof.z q259 q445 q448 (@Cash.Proof.azr ℝ q7 q259)
     have q450 := @Cash.Proof.both ℝ _ q176 q262 q387 (Cash.Proof.node q308 q421) Cash.Proof.z q259 q259 q443 q449 (@Cash.Proof.azl ℝ q7 q259)
     have q451 := Cash.Proof.both _ _ _ _ _ _ _ q442 q450 (@Cash.Proof.aj ℝ _ _ q259)
     have q452 := @Cash.Proof.cLeaf ℝ q7 q102 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q453 := @Cash.Proof.cLeaf ℝ q7 q159 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q454 := @Cash.Proof.both ℝ _ q203 q162 q155 q383 Cash.Proof.z Cash.Proof.z Cash.Proof.z q452 q453 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q455 := @Cash.Proof.cLeaf ℝ q7 q58 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q456 := @Cash.Proof.both ℝ _ q267 q268 q429 q372 Cash.Proof.z Cash.Proof.z Cash.Proof.z q454 q455 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q457 := @Cash.Proof.both ℝ _ q154 q270 q202 q431 Cash.Proof.z Cash.Proof.z Cash.Proof.z q223 q456 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q458 := Cash.Proof.both _ _ _ _ _ _ _ q451 q457 (@Cash.Proof.azr ℝ _ _)
     have q463 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q165 rfl
     have q464 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q167 rfl
     have q465 := Cash.Proof.mulR _ _ _ _ _ _ q463 q464 (@Cash.Proof.ajs ℝ q7 q24 q22)
     have q466 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q116 rfl
     have q467 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q118 rfl
     have q468 := Cash.Proof.mulR _ _ _ _ _ _ q466 q467 (@Cash.Proof.ajs ℝ q7 q29 q27)
     have q469 := @Cash.Proof.mulL ℝ _ q383 q74 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)) q25 q30 q36 q465 q468 (@Cash.Proof.aj ℝ q7 q25 q30)
     have q470 := Cash.Proof.mulR _ _ _ _ _ _ q469 q389 (@Cash.Proof.aj ℝ q7 q36 q390)
     have q471 := @Cash.Proof.aLeaf ℝ q7 q21 (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨0, 3, 1⟩) rfl
     have q472 := @Cash.Proof.aLeaf ℝ q7 q23 (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨3, 0, 1⟩) rfl
     have q473 := Cash.Proof.both _ _ _ _ _ _ _ q471 q472 (@Cash.Proof.aj ℝ _ _ _)
     let q474 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 3, 1⟩ q21) (Cash.Proof.leaf ⟨3, 0, 1⟩ q23)
     have q475 := Cash.Proof.left0 _ _ _ _ _ q473 (@Cash.Proof.aj ℝ q7 q474 q30)
     have q476 := @Cash.Proof.aLeaf ℝ q7 q175 (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     let q477 := Cash.Proof.leaf ⟨1, 0, 1⟩ q175
     have q478 := Cash.Proof.left0 _ _ _ _ _ q476 (@Cash.Proof.aj ℝ q7 q477 q388)
     let q479 := Cash.Proof.node q474 q30
     let q480 := Cash.Proof.node q477 q388
     have q481 := Cash.Proof.both _ _ _ _ _ _ _ q475 q478 (@Cash.Proof.aj ℝ q7 q479 q480)
     have q482 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q479 q480) q249
     have q483 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q392 q90 q470) q251 (Cash.Proof.right0 _ _ _ _ _ q481 q482)
     let q484 := Cash.Proof.node q259 q388
     have q485 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q259 q388) (@Cash.Proof.aj ℝ q7 q477 q484)
     let q486 := Cash.Proof.node q477 q484
     have q487 := Cash.Proof.right1 _ _ _ _ _ q485 (@Cash.Proof.aj ℝ q7 q479 q486)
     let q488 := Cash.Proof.node q203 q268
     have q489 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q268 q203) (@Cash.Proof.aj ℝ q7 q154 q488)
     have q490 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q479 q486) (Cash.Proof.node q154 q488)
     have q492 := @Cash.Proof.aLeaf ℝ q7 q23 (⟨0, 1, 1⟩) (⟨3, 0, 1⟩) (⟨1, 0, 0⟩) rfl
     have q493 := @Cash.Proof.aLeaf ℝ q7 q21 (⟨1, 0, 1⟩) (⟨0, 3, 1⟩) (⟨0, 1, 0⟩) rfl
     let q494 := Cash.Proof.node q136 q22
     have q495 := @Cash.Proof.left1 ℝ _ q136 q191 (Cash.Proof.leaf ⟨0, 3, 1⟩ q21) q22 q494 q493 (@Cash.Proof.aj ℝ q7 q136 q22)
     have q496 := Cash.Proof.both _ _ _ _ _ _ _ q495 q492 (@Cash.Proof.aj ℝ q7 q494 q24)
     have q497 := @Cash.Proof.aLeaf ℝ q7 q26 (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) rfl
     have q498 := @Cash.Proof.aLeaf ℝ q7 q28 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
     let q499 := Cash.Proof.node q301 q73
     have q500 := @Cash.Proof.left0 ℝ _ q138 q73 q29 q301 q499 q498 (@Cash.Proof.aj ℝ q7 q301 q73)
     have q501 := Cash.Proof.both _ _ _ _ _ _ _ q497 q500 (@Cash.Proof.aj ℝ q7 q300 q499)
     have q502 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q494 q24) (Cash.Proof.node q300 q499)
     have q503 := @Cash.Proof.cLeaf ℝ q7 q175 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     let q504 := Cash.Proof.node q419 q144
     have q505 := @Cash.Proof.left0 ℝ _ q143 q144 q388 q419 q504 q418 (@Cash.Proof.aj ℝ q7 q419 q144)
     have q506 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q146 q259) q505 (@Cash.Proof.aj ℝ q7 q260 q504)
     have q507 := Cash.Proof.both _ _ _ _ _ _ _ q503 q506 (@Cash.Proof.azl ℝ q7 (Cash.Proof.node q260 q504))
     have q508 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q496 q501 q502) q507 (@Cash.Proof.aj ℝ _ _ _)
     have q509 := Cash.Proof.both _ _ _ _ _ _ _ q508 q271 (@Cash.Proof.aj ℝ _ _ _)
     let q511 := Cash.Proof.node q408 q318
     have q512 := @Cash.Proof.left0 ℝ _ q136 q318 q374 q408 q511 q407 (@Cash.Proof.aj ℝ q7 q408 q318)
     have q513 := Cash.Proof.left0 _ _ _ _ _ q512 (@Cash.Proof.aj ℝ q7 q511 q311)
     have q514 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q511 q311) (Cash.Proof.node q202 q431)
     have q515 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q331 (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q376 q392 (@Cash.Proof.left1 ℝ _ q374 _ _ _ _ q404 (@Cash.Proof.aj ℝ _ q374 _)))
       (Cash.Proof.both _ _ _ _ _ _ _ q513 q432 q514)
     have q516 := @Cash.Proof.left0 ℝ _ q136 q22 q408 Cash.Proof.z q22 q435 (@Cash.Proof.azl ℝ q7 q22)
     have q517 := @Cash.Proof.left0 ℝ _ q494 q24 q408 q22 q25 q516 (@Cash.Proof.aj ℝ q7 q22 q24)
     have q518 := @Cash.Proof.aLeaf ℝ q7 q26 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
     have q519 := @Cash.Proof.aLeaf ℝ q7 q28 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
     have q520 := Cash.Proof.both _ _ _ _ _ _ _ q519 q67 (@Cash.Proof.azr ℝ q7 q29)
     have q521 := @Cash.Proof.both ℝ _ q300 q499 q300 q316 q27 q29 q30 q518 q520 (@Cash.Proof.aj ℝ q7 q27 q29)
     have q522 := @Cash.Proof.both ℝ _ (Cash.Proof.node q494 q24) (Cash.Proof.node q300 q499) q408 q318 q25 q30 q36 q517 q521 (@Cash.Proof.aj ℝ q7 q25 q30)
     have q523 := @Cash.Proof.cLeaf ℝ q7 q126 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q524 := @Cash.Proof.both ℝ _ q419 q144 q143 q306 Cash.Proof.z Cash.Proof.z Cash.Proof.z q523 q447 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q525 := @Cash.Proof.both ℝ _ q260 q504 q308 q309 q259 Cash.Proof.z q259 q445 q524 (@Cash.Proof.azr ℝ q7 q259)
     have q526 := @Cash.Proof.both ℝ _ (Cash.Proof.node (Cash.Proof.node q494 q24) (Cash.Proof.node q300 q499)) (Cash.Proof.node q260 q504) q511 q311 q36 q259 (Cash.Proof.node q36 q259) q522 q525 (@Cash.Proof.aj ℝ q7 q36 q259)
     have q527 := Cash.Proof.both _ _ _ _ _ _ _ q526 q457 (@Cash.Proof.azr ℝ _ _)
     have q529 := @Cash.Proof.cLeaf ℝ q7 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q530 := @Cash.Proof.cLeaf ℝ q7 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q531 := Cash.Proof.both _ _ _ _ _ _ _ q529 q530 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q532 := @Cash.Proof.cLeaf ℝ q7 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q533 := @Cash.Proof.cLeaf ℝ q7 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q534 := Cash.Proof.both _ _ _ _ _ _ _ q532 q533 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q535 := @Cash.Proof.both ℝ _ q174 q125 q25 q30 Cash.Proof.z Cash.Proof.z Cash.Proof.z q531 q534 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q536 := @Cash.Proof.cLeaf ℝ q7 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q537 := @Cash.Proof.both ℝ _ (Cash.Proof.node q174 q125) q37 q36 q259 Cash.Proof.z Cash.Proof.z Cash.Proof.z q535 q536 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q539 := fun (q1 : ¬q4 ≤ ε / 2) => have q230 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q229 (Cash.Proof.negLE _ _ _ q1) :); have q252 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q230 q251
       (@Cash.Proof.both ℝ _ _ _ _ q249 _ _ _ (@Cash.Proof.right1 ℝ _ q246 q194 _ _ _ (@Cash.Proof.ajs ℝ _ _ q194) (@Cash.Proof.aj ℝ _ q246 _)) (@Cash.Proof.right1 ℝ _ q154 q203 _ _ _ (@Cash.Proof.ajs ℝ _ _ q203)
       (@Cash.Proof.aj ℝ _ q154 _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q273 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q226 q252 (Cash.Proof.both _ _ _ _ _ _ _ q266 q271 q272) :);
       have q459 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q273 q434 q458 :); have q461 := (fun (q53 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q36 q37)) =>
       have q460 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q53 q459 (@Cash.Proof.both ℝ _ q36 q37 _ q259 _ _ _ q48 (@Cash.Proof.cLeaf ℝ _ q33 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :);
       (Cash.Proof.hfalse q460 :) :); have q462 := (Or.resolve_left (Or.imp q40 q51 (And.right q52)) q461 :); have q491 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q230 q483 (Cash.Proof.both _ _ _ _ _ _ _ q487 q489 q490) :);
       have q510 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q226 q491 q509 :); have q528 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q510 q515 q527 :);
       have q538 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q462 q528 q537 :); (Cash.Proof.hfalse q538 :)
     exact Classical.byContradiction q539)
  exact transport_bound hx hy hV
    (known V hV vu (b+(y-x)*j.a-ε/2) (fun k hk => by (set_option backward.isDefEq.respectTransparency false in
                                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                      have q5 := @Cash.Rules.abs_rule ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) ((y - x) * (WithLp.fst k - j.a))
                                                      have q8 := fun (q1 : ¬b + (y - x) * j.a - ε / 2 ≤ b + (y - x) * WithLp.fst k) => have q3 : ((|(y - x) * (WithLp.fst k - j.a)|) : ℝ) ≤ (ε / 2) := ((osc _ hk) :);
                                                        have q4 : ((b + (y - x) * WithLp.fst k) : ℝ) < (b + (y - x) * j.a - ε / 2) := ((not_le.mp q1) :);
                                                        have q6 : ((-((y - x) * (WithLp.fst k - j.a))) : ℝ) ≤ (|(y - x) * (WithLp.fst k - j.a)|) := ((And.left (And.right (And.right q5))) :);
                                                        (lt_irrefl _ (by linear_combination q3 + q4 + q6 : (0 : ℝ) < 0) :)
                                                      exact Classical.byContradiction q8)))
    (fun k hk => by (set_option backward.isDefEq.respectTransparency false in
                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     have q5 := @Cash.Rules.abs_rule ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) ((y - x) * (WithLp.fst k - j.a))
                     have q8 := fun (q1 : ¬b - ε + (y - x) * WithLp.fst k ≤ b + (y - x) * j.a - ε / 2) => have q3 : ((|(y - x) * (WithLp.fst k - j.a)|) : ℝ) ≤ (ε / 2) := ((osc _ hk) :);
                       have q4 : ((b + (y - x) * j.a - ε / 2) : ℝ) < (b - ε + (y - x) * WithLp.fst k) := ((not_le.mp q1) :); have q6 : (((y - x) * (WithLp.fst k - j.a)) : ℝ) ≤ (|(y - x) * (WithLp.fst k - j.a)|) := ((And.left
                       (And.right q5)) :); (lt_irrefl _ (by linear_combination q3 + q4 + q6 : (0 : ℝ) < 0) :)
                     exact Classical.byContradiction q8))

lemma across (F : Frame S) {lo hi : ℝ} (l : 0 < lo) (r : 0 < hi)
    {P} (g : Glues F P) {U} (h : IsCell U)
    (out : ∀ V, IsCell V → V ⊆ U → (∀ k ∈ V, k.fst ∉ Ioo lo hi) → P V)
    (inside : ∀ V, lo < hi → IsCell V → V ⊆ U → (∀ k ∈ V, k.fst ∈ Ioo lo hi) → P V) :
    P U := by
  rcases lt_or_ge lo hi with m|m
  · have c : IsCut U F.H lo := ⟨h,F.H_ne_zero,fun _ => l.ne'⟩
    refine g c (out _ c.left inter_subset_left ?_) ?_
    · simp only [mem_inter_iff,mem_half,F.inner_H]; exact fun _ hk b => hk.2.not_gt b.1
    have d : IsCut (U ∩ half (-F.H) (-lo)) F.H hi :=
      ⟨c.flip.left,F.H_ne_zero,fun _ => r.ne'⟩
    apply g d
    · refine inside _ m d.left (fun _ hk => hk.1.1) ?_
      simp only [mem_inter_iff,mem_half,inner_neg_left,F.inner_H,neg_lt_neg_iff]
      exact fun _ hk => ⟨hk.1.2,hk.2⟩
    · refine out _ d.flip.left (fun _ hk => hk.1.1) ?_
      simp only [mem_inter_iff,mem_half,inner_neg_left,F.inner_H,neg_lt_neg_iff]
      exact fun _ hk b => hk.2.not_gt b.2
  · exact out _ h subset_rfl (by simp [Ioo_eq_empty_of_le m])

end World
end OAI.NumberTheory.RankCircuits.Virtual
