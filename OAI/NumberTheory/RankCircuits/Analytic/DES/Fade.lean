-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Ideal

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Zeta Tally Leaf

structure Amount (M : ℝ) (t : Finset ℝ) (m : ℕ) (f : ℝ → ℝ) : Prop where
  pos : 0 < m
  low : f 0 = m
  high : ∀ i ∈ t, 2 * exp (-i/10) ≤ f i ∧ f i ≤ 1
  total : (∑ i ∈ insert 0 t, f i) ≤ M

set_option maxHeartbeats 4000000 in
def spinner (p : ℝ) (hp : p ∈ Set.Icc 0 1) : Prob Bool where
  avg f := p*f true + (1-p)*f false
  avg_const _ := by (set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     let q2 := p * qi1 + (1 - p) * qi1
                     let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                     have q5 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre qi1 1 Cash.Proof.eps)
                     have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL p _ _ _ 1 q5) rfl
                     have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 p) (@Cash.Proof.normAtom ℝ q4 qi1) q6
                     have q8 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre p 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 p) q8
                     have q10 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre p 1 Cash.Proof.eps))
                     have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q9 q10
                     have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q5 rfl
                     have q13 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL p _ _ _ 1 q5) rfl
                     have q14 := Cash.Proof.mulL _ _ _ _ _ _ q12 q13 (@Cash.Proof.aj ℝ _ _ _)
                     have q15 := Cash.Proof.normMul _ _ _ _ _ q11 (@Cash.Proof.normAtom ℝ q4 qi1) q14
                     have q16 := Cash.Proof.normAdd _ _ _ _ _ q7 q15 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _))
                     have q17 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 qi1) (Cash.Proof.normNeg _ _ _ q16 q17) q17
                     have q19 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 qi1) => Cash.Proof.certify _ _ _ _ q18 q3
                     have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 qi1) q17
                     have q23 := fun (q20 : Cash.Proof.cmp Cash.Proof.Kind.gt qi1 q2) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q16 q21 q17) q20
                     have q25 := @Cash.Proof.mzl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                     have q26 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q4) q25
                     have q28 := fun (q24 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q27 := (Cash.Proof.hadd _ _ _ _ _ q24 q26 (@Cash.Proof.azl ℝ q4 Cash.Proof.z) :); (Cash.Proof.hfalse q27 :)
                     have q31 := fun (q1 : ¬q2 = qi1) => have q29 := (Or.resolve_left (Or.imp q19 q23 (Cash.Proof.neCases _ _ _ q1)) q28 :); have q30 := (Cash.Proof.hadd _ _ _ _ _ q29 (@Cash.Proof.hz ℝ q4)
                       (@Cash.Proof.azl ℝ q4 Cash.Proof.z) :); (Cash.Proof.hfalse q30 :)
                     exact Classical.byContradiction q31)
  avg_add _ _ := by (set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1 qi2
                     let q2 := p * (qi1 true + qi2 true) + (1 - p) * (qi1 false + qi2 false)
                     let q3 := p * qi1 true + (1 - p) * qi1 false + (p * qi2 true + (1 - p) * qi2 false)
                     let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                     have q6 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (qi1 true) 1 Cash.Proof.eps)
                     have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL p _ _ _ 1 q6) rfl
                     have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 p) (@Cash.Proof.normAtom ℝ q5 (qi1 true)) q7
                     let q9 := Cash.Proof.pre (qi1 false) 1 Cash.Proof.eps
                     have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q9) rfl
                     have q11 := Cash.Proof.preL p _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q9)
                     have q12 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q11 rfl
                     have q13 := Cash.Proof.mulL _ _ _ _ _ _ q10 q12 (@Cash.Proof.ajs ℝ _ _ _)
                     have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ p _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normNeg ℝ _ p _ _ (@Cash.Proof.normAtom ℝ q5 p) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                       (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q5 (qi1 false)) q13
                     have q15 := Cash.Proof.normAdd _ _ _ _ _ q8 q14 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                     have q16 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (qi2 true) 1 Cash.Proof.eps)
                     have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL p _ _ _ 1 q16) rfl
                     have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 p) (@Cash.Proof.normAtom ℝ q5 (qi2 true)) q17
                     let q19 := Cash.Proof.pre (qi2 false) 1 Cash.Proof.eps
                     have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q19) rfl
                     have q21 := Cash.Proof.preL p _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q19)
                     have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q21 rfl
                     have q23 := Cash.Proof.mulL _ _ _ _ _ _ q20 q22 (@Cash.Proof.ajs ℝ _ _ _)
                     have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ p _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normNeg ℝ _ p _ _ (@Cash.Proof.normAtom ℝ q5 p) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                       (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q5 (qi2 false)) q23
                     have q25 := Cash.Proof.normAdd _ _ _ _ _ q18 q24 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                     let q26 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre p 1 q9)
                     let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre p 1 q19)
                     have q28 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) (Cash.Proof.leaf ⟨1, 0, 0⟩ q19)
                     let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p 1 (Cash.Proof.pre (qi2 true) 1 Cash.Proof.eps))
                     let q30 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) (Cash.Proof.leaf ⟨1, 0, 0⟩ q19)
                     have q31 := Cash.Proof.right1 _ _ _ _ _ q28 (@Cash.Proof.aj ℝ q5 q29 q30)
                     let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p 1 (Cash.Proof.pre (qi1 true) 1 Cash.Proof.eps))
                     let q33 := Cash.Proof.node q29 q30
                     have q34 := Cash.Proof.left1 _ _ _ _ _ q31 (@Cash.Proof.aj ℝ q5 q32 q33)
                     have q35 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q26 q27) (Cash.Proof.node q32 q33)
                     have q36 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q26 q27) q34 q35
                     have q37 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (qi1 false)) (@Cash.Proof.normAtom ℝ q5 (qi2 false)) q28
                     have q38 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ p _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normNeg ℝ _ p _ _ (@Cash.Proof.normAtom ℝ q5 p) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                       (@Cash.Proof.aj ℝ _ _ _)) q37 (@Cash.Proof.mulL ℝ _ _ _ q30 q30 _ _ (@Cash.Proof.mulR ℝ _ _ _ _ _ _ q30 q10 q20 q28) (@Cash.Proof.mulR ℝ _ _ _ _ q26 q27 _ q12 q22 (@Cash.Proof.aj ℝ q5 q26 q27))
                       (@Cash.Proof.ajs ℝ _ q30 _))
                     have q39 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normMul ℝ _ p _ _ _ _ (@Cash.Proof.normAtom ℝ q5 p) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (qi1 true)) (@Cash.Proof.normAtom ℝ q5 (qi2 true))
                       (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.mulR ℝ _ _ _ _ q29 q32 _ q17 q7 (@Cash.Proof.ajs ℝ _ q29 q32))) q38 (@Cash.Proof.right1 ℝ _ _ q30 _ _ _ (@Cash.Proof.left1 ℝ _ q32 q29 q30 q33 _ (@Cash.Proof.aj ℝ q5 q29 q30)
                       (@Cash.Proof.aj ℝ q5 q32 q33)) q35)
                     have q40 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre p 1 (Cash.Proof.pre (qi1 true) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q41 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre p 1 (Cash.Proof.pre (qi2 true) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q42 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q43 := @Cash.Proof.cLeaf ℝ q5 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q44 := Cash.Proof.both _ _ _ _ _ _ _ q42 q43 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                     have q45 := Cash.Proof.both _ _ _ _ _ _ _ q41 q44 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                     have q46 := Cash.Proof.both _ _ _ _ _ _ _ q40 q45 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                     have q47 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre p 1 q9) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q48 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre p 1 q19) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q49 := Cash.Proof.both _ _ _ _ _ _ _ q47 q48 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                     have q50 := Cash.Proof.both _ _ _ _ _ _ _ q49 q46 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                     have q51 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q15 q25 q36) (Cash.Proof.normNeg _ _ _ q39 q50) q50
                     have q52 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q51 q4
                     have q55 := fun (q53 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q2 q3 _ _ _ q39 (@Cash.Proof.normNeg ℝ _ q3 _ _
                       (Cash.Proof.normAdd _ _ _ _ _ q15 q25 q36) q50) q50) q53
                     have q57 := @Cash.Proof.mzl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                     have q58 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q5) q57
                     have q60 := fun (q56 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q59 := (Cash.Proof.hadd _ _ _ _ _ q56 q58 (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :); (Cash.Proof.hfalse q59 :)
                     have q63 := fun (q1 : ¬q2 = q3) => have q61 := (Or.resolve_left (Or.imp q52 q55 (Cash.Proof.neCases _ _ _ q1)) q60 :); have q62 := (Cash.Proof.hadd _ _ _ _ _ q61 (@Cash.Proof.hz ℝ q5)
                       (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :); (Cash.Proof.hfalse q62 :)
                     exact Classical.byContradiction q63)
  mul_avg _ _ := by (set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1 qi2
                     let q2 := qi1 * (p * qi2 true + (1 - p) * qi2 false)
                     let q3 := p * (qi1 * qi2 true) + (1 - p) * (qi1 * qi2 false)
                     let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                     have q6 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (qi2 true) 1 Cash.Proof.eps)
                     have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qi1 _ _ _ 1 q6) rfl
                     have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 qi1) (@Cash.Proof.normAtom ℝ q5 (qi2 true)) q7
                     have q9 := Cash.Proof.preR qi1 _ _ _ 1 (Cash.Proof.preL p _ _ _ 1 q6)
                     have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
                     have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 p) q8 q10
                     let q12 := Cash.Proof.pre (qi2 false) 1 Cash.Proof.eps
                     have q13 := Cash.Proof.preL qi1 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q12)
                     have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
                     have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 qi1) (@Cash.Proof.normAtom ℝ q5 (qi2 false)) q14
                     let q16 := Cash.Proof.pre qi1 1 q12
                     have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q16) rfl
                     have q18 := Cash.Proof.preL p _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q12)
                     have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR qi1 _ _ _ 1 q18) rfl
                     let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
                     let q21 := Cash.Proof.pre p 1 q12
                     let q22 := Cash.Proof.pre qi1 1 q21
                     let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ q22
                     have q24 := Cash.Proof.mulL _ _ _ _ _ _ q17 q19 (@Cash.Proof.ajs ℝ q5 q20 q23)
                     have q25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ p _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normNeg ℝ _ p _ _ (@Cash.Proof.normAtom ℝ q5 p) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                       (@Cash.Proof.aj ℝ _ _ _)) q15 q24
                     have q26 := Cash.Proof.normAdd _ _ _ _ _ q11 q25 (@Cash.Proof.ajs ℝ _ _ _)
                     have q27 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre p 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 p) q27
                     have q29 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre p 1 Cash.Proof.eps))
                     have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q28 q29
                     have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q12) rfl
                     have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q18 rfl
                     have q33 := Cash.Proof.mulL _ _ _ _ _ _ q31 q32 (@Cash.Proof.ajs ℝ _ _ _)
                     have q34 := Cash.Proof.normMul _ _ _ _ _ q30 (@Cash.Proof.normAtom ℝ q5 (qi2 false)) q33
                     have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL p _ _ _ 1 q6) rfl
                     have q36 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 p) (@Cash.Proof.normAtom ℝ q5 (qi2 true)) q35
                     let q37 := Cash.Proof.pre p 1 (Cash.Proof.pre (qi2 true) 1 Cash.Proof.eps)
                     let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
                     have q39 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q37) (Cash.Proof.node q38 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12))
                     have q40 := Cash.Proof.preL qi1 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q21)
                     have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q40 rfl
                     let q42 := Cash.Proof.node q23 q20
                     have q43 := @Cash.Proof.mulR ℝ _ q38 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)) q23 q20 q42 q41 q14 (@Cash.Proof.aj ℝ q5 q23 q20)
                     have q44 := Cash.Proof.preL qi1 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q37)
                     have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
                     have q46 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 q37)) q42
                     have q47 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 qi1) (Cash.Proof.normAdd _ _ _ _ _ q36 q34 q39) (Cash.Proof.mulR _ _ _ _ _ _ q45 q43 q46)
                     have q48 := @Cash.Proof.cLeaf ℝ q5 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q49 := @Cash.Proof.cLeaf ℝ q5 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q50 := @Cash.Proof.both ℝ _ q23 q20 (Cash.Proof.leaf ⟨1, 0, 0⟩ q22) (Cash.Proof.leaf ⟨0, 1, 0⟩ q16) Cash.Proof.z Cash.Proof.z Cash.Proof.z q48 q49 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                     have q51 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre qi1 1 q37) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q52 := Cash.Proof.both _ _ _ _ _ _ _ q50 q51 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                     have q53 := Cash.Proof.normSub _ _ _ _ _ q26 (Cash.Proof.normNeg _ _ _ q47 q52) q52
                     have q54 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q53 q4
                     have q57 := fun (q55 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q2 q3 _ _ _ q47 (@Cash.Proof.normNeg ℝ _ q3 _ _ q26 q52) q52) q55
                     have q59 := @Cash.Proof.mzl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                     have q60 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q5) q59
                     have q62 := fun (q58 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q61 := (Cash.Proof.hadd _ _ _ _ _ q58 q60 (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :); (Cash.Proof.hfalse q61 :)
                     have q65 := fun (q1 : ¬q2 = q3) => have q63 := (Or.resolve_left (Or.imp q54 q57 (Cash.Proof.neCases _ _ _ q1)) q62 :); have q64 := (Cash.Proof.hadd _ _ _ _ _ q63 (@Cash.Proof.hz ℝ q5)
                       (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :); (Cash.Proof.hfalse q64 :)
                     exact Classical.byContradiction q65)
  avg_mono h := by (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 qi2
                    let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                    let q3 := Cash.Proof.pre (qi1 true) 1 Cash.Proof.eps
                    have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (qi1 true)) q4
                    let q6 := Cash.Proof.pre (qi2 true) 1 Cash.Proof.eps
                    have q7 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                    have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (qi2 true)) q5 q7
                    have q9 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q8 (h true)
                    have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                    have q11 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p 1 Cash.Proof.eps))
                    have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 p) q10 q11
                    have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (And.left hp)
                    have q14 := Cash.Proof.preR p _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q6)
                    have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                    have q16 := Cash.Proof.preR p _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q3)
                    have q17 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q16 rfl
                    have q18 := Cash.Proof.mulL _ _ _ _ _ _ q15 q17 (@Cash.Proof.ajs ℝ _ _ _)
                    have q19 := Cash.Proof.preL p _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q3)
                    have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                    have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 p) (@Cash.Proof.normAtom ℝ q2 (qi1 true)) q20
                    let q22 := Cash.Proof.pre (qi1 false) 1 Cash.Proof.eps
                    have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q22) rfl
                    have q24 := Cash.Proof.preL p _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q22)
                    have q25 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q24 rfl
                    have q26 := Cash.Proof.mulL _ _ _ _ _ _ q23 q25 (@Cash.Proof.ajs ℝ _ _ _)
                    have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ p _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normNeg ℝ _ p _ _ (@Cash.Proof.normAtom ℝ q2 p) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                      (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q2 (qi1 false)) q26
                    have q28 := Cash.Proof.normAdd _ _ _ _ _ q21 q27 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                    have q29 := Cash.Proof.preL p _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q6)
                    have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                    have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 p) (@Cash.Proof.normAtom ℝ q2 (qi2 true)) q30
                    let q32 := Cash.Proof.pre (qi2 false) 1 Cash.Proof.eps
                    have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q32) rfl
                    have q34 := Cash.Proof.preL p _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q32)
                    have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q34 rfl
                    have q36 := Cash.Proof.mulL _ _ _ _ _ _ q33 q35 (@Cash.Proof.aj ℝ _ _ _)
                    have q37 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ p _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normNeg ℝ _ p _ _ (@Cash.Proof.normAtom ℝ q2 p) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                      (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q2 (qi2 false)) q36
                    have q38 := Cash.Proof.normAdd _ _ _ _ _ q31 q37 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                    have q39 := @Cash.Proof.cLeaf ℝ q2 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q40 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre p 1 q6) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q41 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre p 1 q32) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q42 := Cash.Proof.both _ _ _ _ _ _ _ q40 q41 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                    have q43 := Cash.Proof.both _ _ _ _ _ _ _ q39 q42 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                    have q44 := Cash.Proof.normSub _ _ _ _ _ q28 (Cash.Proof.normNeg _ _ _ q38 q43) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                      (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                    have q46 := @Cash.Proof.cLeaf ℝ q2 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (qi1 false)) q46
                    have q48 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q32) (Cash.Proof.leaf ⟨0, 1, 0⟩ q22)
                    have q49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (qi2 false)) q47 q48
                    have q50 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q49 (h false)
                    have q51 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre p 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 p) q51
                    have q53 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre p 1 Cash.Proof.eps))
                    have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q52 q53
                    have q55 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q54 (And.right hp)
                    have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q32) rfl
                    have q57 := Cash.Proof.preR p _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q32)
                    have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q57 rfl
                    have q59 := Cash.Proof.mulR _ _ _ _ _ _ q56 q58 (@Cash.Proof.aj ℝ _ _ _)
                    have q60 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q22) rfl
                    have q61 := Cash.Proof.preR p _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q22)
                    have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q61 rfl
                    have q63 := Cash.Proof.mulR _ _ _ _ _ _ q60 q62 (@Cash.Proof.ajs ℝ _ _ _)
                    have q64 := Cash.Proof.mulL _ _ _ _ _ _ q59 q63 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                    have q65 := @Cash.Proof.cLeaf ℝ q2 q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q66 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre p 1 q22) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p 1 q3)
                    have q68 := Cash.Proof.left1 _ _ _ _ _ q66 (@Cash.Proof.azr ℝ q2 q67)
                    have q69 := Cash.Proof.both _ _ _ _ _ _ _ q65 q68 (@Cash.Proof.azl ℝ q2 q67)
                    have q70 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre p 1 q32) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q71 := Cash.Proof.both _ _ _ _ _ _ _ q70 q46 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                    let q72 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre p 1 q6)
                    have q73 := Cash.Proof.left1 _ _ _ _ _ q71 (@Cash.Proof.azr ℝ q2 q72)
                    have q74 := Cash.Proof.both _ _ _ _ _ _ _ q69 q73 (@Cash.Proof.aj ℝ q2 q67 q72)
                    have q77 := fun (q1 : ¬p * qi1 true + (1 - p) * qi1 false ≤ p * qi2 true + (1 - p) * qi2 false) => have q45 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q44 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                      have q75 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q45 (Cash.Proof.hmul _ _ _ _ _ q50 q55 q64) q74 :); have q76 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
                      (Cash.Proof.hmul _ _ _ _ _ q9 q13 q18) q75 (@Cash.Proof.both ℝ _ _ _ q67 q72 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q40 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q76 :)
                    exact Classical.byContradiction q77)

def gain (i : ℝ) (n : ℕ) := n / exp (i/2)

set_option maxHeartbeats 4000000 in
lemma interpolate_one {i a : ℝ} (hi : 0 < i) (ha : 2 * exp (-i/10) ≤ a ∧ a ≤ 1) :
    ∃ (n : Bool → ℕ) (p : Prob Bool),
      (∀ b, Dyad i (n b)) ∧ (∀ b, gain i (n b) ≤ 2*a) ∧
      p.avg (fun b => gain i (n b)) = a := by
  have ep := exp_pos (i/2)
  have lo : 1 ≤ exp (0.4*i) := one_le_exp_iff.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                       have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                       let q4 := Cash.Proof.pre i 1 Cash.Proof.eps
                                                       have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                       have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 i) q3 q5
                                                       have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 hi
                                                       have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                       have q9 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q2 10)
                                                       have q10 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                       have q11 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 9⟩) (⟨2, 0, 4⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                       have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 4) (Cash.Proof.invConst _ _ _ q9 q10) q11
                                                       have q13 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (Nat.cast 4) (10 ^ 1)) q12
                                                       have q14 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 4⟩) (⟨1, 0, 0⟩) (⟨2, 0, 4⟩) (@Cash.Proof.epsL ℝ q2 q4) rfl
                                                       have q15 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q2 4 1) q13) (@Cash.Proof.normAtom ℝ q2 i) q14
                                                       have q16 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨2, 0, 4⟩) (⟨0, 2, 4⟩) rfl
                                                       have q17 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 2, 4⟩ q4)
                                                       have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q15 q16) q17
                                                       have q20 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 4⟩) (⟨5, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q4) rfl
                                                       have q22 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q24 := fun (q1 : ¬0 ≤ OfScientific.ofScientific 4 true 1 * i) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 (Cash.Proof.negLE _ _ _ q1) :);
                                                         have q21 := (Cash.Proof.hmul _ _ _ _ _ q19 (@Cash.Proof.hpos ℝ q2 (⟨5, 0, 1⟩) rfl) q20 :); have q23 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q21 q22 :);
                                                         (Cash.Proof.hfalse q23 :)
                                                       exact Classical.byContradiction q24))
  have bound : 2 * exp (0.4*i) ≤ a * exp (i/2) := by
    rw [show 0.4*i = -i/10+i/2 by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 := OfScientific.ofScientific 4 true 1 * i
                                   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   let q5 := -i / 10 + i / 2
                                   let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                   let q8 := Cash.Proof.pre i 1 Cash.Proof.eps
                                   have q9 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 i) q9
                                   have q11 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                   have q12 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q7 10) q11
                                   have q13 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
                                   have q14 := Eq.trans (@Cash.Rules.div_rule ℝ q7 (-i) 10) (Cash.Proof.normMul _ _ _ _ _ q10 q12 q13)
                                   have q15 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                   have q16 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q7 2) q15
                                   have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
                                   have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 i) q16 q17
                                   have q19 := @Cash.Proof.aLeaf ℝ q7 q8 (⟨0, 1, 9⟩) (⟨1, 0, 1⟩) (⟨2, 0, 4⟩) rfl
                                   have q20 := Cash.Proof.normAdd _ _ _ _ _ q14 (Eq.trans (@Cash.Rules.div_rule ℝ q7 i 2) q18) q19
                                   have q21 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q7 10)
                                   have q22 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 9⟩) (⟨2, 0, 4⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                   have q23 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 4) (Cash.Proof.invConst _ _ _ q21 q11) q22
                                   have q24 := Eq.trans (@Cash.Rules.div_rule ℝ q7 (Nat.cast 4) (10 ^ 1)) q23
                                   have q25 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 4⟩) (⟨1, 0, 0⟩) (⟨2, 0, 4⟩) (@Cash.Proof.epsL ℝ q7 q8) rfl
                                   have q26 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q7 4 1) q24) (@Cash.Proof.normAtom ℝ q7 i) q25
                                   have q27 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨2, 0, 4⟩) (⟨0, 2, 4⟩) rfl
                                   have q28 := Cash.Proof.normSub _ _ _ _ _ q20 (Cash.Proof.normNeg _ _ _ q26 q27) q27
                                   have q29 := fun (q6 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q5) => Cash.Proof.certify _ _ _ _ q28 q6
                                   have q31 := Cash.Proof.normSub _ _ _ _ _ q26 (Cash.Proof.normNeg _ _ _ q20 q27) q27
                                   have q32 := fun (q30 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q2) => Cash.Proof.certify _ _ _ _ q31 q30
                                   have q34 := @Cash.Proof.mzl ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                   have q35 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q7) q34
                                   have q37 := fun (q33 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q36 := (Cash.Proof.hadd _ _ _ _ _ q33 q35 (@Cash.Proof.azl ℝ q7 Cash.Proof.z) :); (Cash.Proof.hfalse q36 :)
                                   have q40 := fun (q1 : ¬q2 = q5) => have q38 := (Or.resolve_left (Or.imp q29 q32 (Cash.Proof.neCases _ _ _ q1)) q37 :); have q39 := (Cash.Proof.hadd _ _ _ _ _ q38 (@Cash.Proof.hz ℝ q7)
                                     (@Cash.Proof.azl ℝ q7 Cash.Proof.z) :); (Cash.Proof.hfalse q39 :)
                                   exact Classical.byContradiction q40),exp_add]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     let q4 := rexp (-i / 10)
     let q5 := rexp (i / 2)
     let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q7 := @Cash.Proof.certify _ q6 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
       (@Cash.Proof.azr ℝ _ _)) ep
     let q8 := Cash.Proof.pre q4 1 Cash.Proof.eps
     have q9 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q8) (@Eq.refl Bool true)
     have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.normAtom ℝ q6 q4) q9
     have q11 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) (Cash.Proof.normNeg _ _ _ q10 q11) (@Cash.Proof.ajs ℝ _ _ _)
     have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (And.left ha)
     have q14 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q8) (@Eq.refl Bool true)
     have q15 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre a 1 Cash.Proof.eps)
     have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q15 rfl
     have q17 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
     have q18 := Cash.Proof.hmul _ _ _ _ _ q13 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q14 q16 q17)
     have q19 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q8)
     have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q19 (@Eq.refl Bool true)
     let q21 := Cash.Proof.pre q5 1 Cash.Proof.eps
     have q22 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q21)
     have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q22 rfl
     let q24 := Cash.Proof.pre q5 1 q8
     let q25 := Cash.Proof.pre a 1 q21
     have q26 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q24) (Cash.Proof.leaf ⟨1, 0, 1⟩ q25)
     have q27 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ q7 q18 (Cash.Proof.mulR _ _ _ _ _ _ q20 q23 q26)
     have q28 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q24) (@Eq.refl Bool true)
     have q29 := Cash.Proof.preR q5 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q8)
     have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 (@Eq.refl Bool true)
     let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
     let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
     have q33 := @Cash.Proof.normMul ℝ _ q4 q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) q31 q32 (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ q6 q5) q30
     have q34 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) q33 q28
     have q35 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q21)
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
     let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
     have q38 := @Cash.Proof.normMul ℝ _ a q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) q31 q37 (@Cash.Proof.normAtom ℝ q6 a) (@Cash.Proof.normAtom ℝ q6 q5) q36
     have q39 := @Cash.Proof.cLeaf ℝ q6 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q40 := @Cash.Proof.normNeg ℝ _ (a * q5) q37 (Cash.Proof.leaf ⟨0, 1, 0⟩ q25) q38 q39
     have q41 := Cash.Proof.normSub _ _ _ _ _ q34 q40 (@Cash.Proof.aj ℝ _ _ _)
     have q43 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q24) (@Eq.refl Bool true)
     have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q25) (@Eq.refl Bool true)
     have q45 := @Cash.Proof.aj ℝ q6 q32 (Cash.Proof.leaf ⟨0, 1, 1⟩ q25)
     have q48 := fun (q1 : ¬2 * (q4 * q5) ≤ a * q5) => have q42 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q41 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q46 := (Cash.Proof.hmul _ _ _ _ _ q42 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl)
       (Cash.Proof.mulL _ _ _ _ _ _ q43 q44 q45) :); have q47 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q27 q46 (@Cash.Proof.both ℝ _ _ _ q32 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q24 _ _ (@Eq.refl Bool true))
       (@Cash.Proof.cLeaf ℝ _ q25 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q47 :)
     exact Classical.byContradiction q48)
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (show 1 ≤ a * exp (i/2) by (set_option backward.isDefEq.respectTransparency false in
                                                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                       let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                       have q4 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (rexp (i / 2)) 1 Cash.Proof.eps)
                                                                       have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q4) rfl
                                                                       have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) (@Cash.Proof.normAtom ℝ q3 (rexp (i / 2))) q5
                                                                       have q7 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre a 1 (Cash.Proof.pre (rexp (i / 2)) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q6 q7) (@Cash.Proof.aj ℝ _ _ _)
                                                                       have q10 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q10
                                                                       have q12 := @Cash.Proof.normAtom ℝ q3 (rexp (OfScientific.ofScientific 4 true 1 * i))
                                                                       have q13 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp (OfScientific.ofScientific 4 true 1 * i)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                                         ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                       have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q12 q11 q13) lo
                                                                       have q15 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                       have q16 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (rexp (OfScientific.ofScientific 4 true 1 * i)) 1 Cash.Proof.eps)
                                                                       have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q16 (@Eq.refl Bool true)
                                                                       have q18 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (rexp
                                                                         (OfScientific.ofScientific 4 true 1 * i)) 1 Cash.Proof.eps))
                                                                       have q19 := Cash.Proof.hmul _ _ _ _ _ q14 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q15 q17 q18)
                                                                       have q20 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q21 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (rexp
                                                                         (OfScientific.ofScientific 4 true 1 * i)) 1 Cash.Proof.eps))
                                                                       have q22 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q19 (Cash.Proof.right0 _ _ _ _ _ q20 q21)
                                                                       have q23 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (rexp (OfScientific.ofScientific 4 true 1 * i)) 1 Cash.Proof.eps)
                                                                       have q24 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q23 (@Eq.refl Bool true)
                                                                       have q25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) q12 q24
                                                                       have q26 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp (OfScientific.ofScientific 4 true 1 * i)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                       have q27 := Cash.Proof.normSub _ _ _ _ _ q6 (Cash.Proof.normNeg _ _ _ q25 q26) (@Cash.Proof.ajs ℝ _ _ _)
                                                                       have q28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 bound
                                                                       have q29 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q22 q28 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q26 (@Cash.Proof.azr ℝ _ _))
                                                                         (@Cash.Proof.aj ℝ _ _ _))
                                                                       have q31 := fun (q1 : ¬1 ≤ a * rexp (i / 2)) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q8 (Cash.Proof.negLE _ _ _ q1) :);
                                                                         have q30 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q29 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q10 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                                                         (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q30 :)
                                                                       exact Classical.byContradiction q31))
    (show (1:ℝ) < 2 by (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                        have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                        have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q4
                        have q6 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q5 q6
                        have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q11 := fun (q1 : @Not (@LT.lt ℝ _ 1 2)) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :); have q10 := (Cash.Proof.hadd _ _ _ _ _ q8 (@Cash.Proof.hpos ℝ q3
                          (⟨1, 0, 0⟩) rfl) q9 :); (Cash.Proof.hfalse q10 :)
                        exact Classical.byContradiction q11))
  let p := a * exp (i/2) / 2^k - 1
  have hp : p ∈ Set.Icc 0 1 := ⟨by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                    have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    let q4 := rexp (i / 2)
                                    have q5 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre q4 1 Cash.Proof.eps)
                                    have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q5) rfl
                                    have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) (@Cash.Proof.normAtom ℝ q2 q4) q6
                                    let q8 : ℝ := 2 ^ k
                                    let q9 := Cash.Proof.pre q8 1 Cash.Proof.eps
                                    have q10 := @Cash.Proof.cLeaf ℝ q2 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 q8) q10
                                    let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                    have q13 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 (Cash.Proof.pre q4 1 Cash.Proof.eps))) q12
                                    have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q7 q11 q13) hk
                                    let q16 := q8⁻¹
                                    have q18 := fun (q15 : 0 < q16) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q16 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q16) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                      (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q15
                                    have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q11 (@Cash.Proof.azl ℝ q2 q12)
                                    have q22 := fun (q19 : q8 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 q19
                                    have q23 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 q8))
                                    have q27 := fun (q25 : @LT.lt ℝ _ 0 (2 ^ k)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q8 _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q8) (@Cash.Proof.normNeg ℝ _ _ _ _
                                      (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q25
                                    have q29 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                    have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 2) q29
                                    have q31 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                    have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q30 q31
                                    have q34 := fun (q28 : @LE.le ℝ _ 2 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 q28
                                    have q35 := And.left (And.right (@Cash.Rules.powFacts ℝ q2 2 k))
                                    have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                    have q38 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q37
                                    have q39 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q41 := fun (q36 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.ge (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } Cash.Proof.eps)) =>
                                      have q40 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q36 q38 q39 :); (Cash.Proof.hfalse q40 :)
                                    have q42 := @Cash.Proof.cLeaf ℝ q2 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q44 := fun (q24 : Cash.Proof.Holds Cash.Proof.Kind.ge q12) => have q43 := (Cash.Proof.hadd _ _ _ _ _ q24 (Or.resolve_right (Or.imp q27 q34 q35) q41) q42 :); (Cash.Proof.hfalse q43 :)
                                    have q45 := Or.resolve_right (Or.imp q18 q22 (And.left q23)) q44
                                    let q46 := Cash.Proof.pre q16 1 Cash.Proof.eps
                                    have q47 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q46)
                                    have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q47) (@Eq.refl Bool true)
                                    have q49 := Cash.Proof.preL q8 _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q46)
                                    have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q49 rfl
                                    let q51 := Cash.Proof.pre q8 1 q46
                                    let q52 := Cash.Proof.leaf ⟨0, 1, 0⟩ q51
                                    let q53 := Cash.Proof.pre a 1 (Cash.Proof.pre q4 1 q46)
                                    have q54 := @Cash.Proof.ajs ℝ q2 q52 (Cash.Proof.leaf ⟨1, 0, 0⟩ q53)
                                    have q55 := Cash.Proof.hmul _ _ _ _ _ q14 q45 (Cash.Proof.mulL _ _ _ _ _ _ q50 q48 q54)
                                    have q56 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q56
                                    have q58 := Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ _ q8) (@Cash.Proof.normMul ℝ _ _ q16 _ _ _ q7 (@Cash.Proof.normAtom ℝ _ q16) q48)) q57 (@Cash.Proof.ajs ℝ _ _ _)
                                    have q59 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q60 := @Cash.Proof.cLeaf ℝ q2 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q61 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q53) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                      ⟨0, 1, 0⟩ q53) Cash.Proof.z Cash.Proof.z Cash.Proof.z q59 q60 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                    have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q58 q61) (@Cash.Proof.azl ℝ _ _)
                                    have q66 := fun (q64 : q8 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q20 q64
                                    have q68 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q52
                                    have q69 := @Cash.Proof.cLeaf ℝ q2 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
                                    have q71 := @Cash.Proof.normMul ℝ _ q8 q16 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) (Cash.Proof.leaf ⟨1, 0, 0⟩ q46) (Cash.Proof.leaf ⟨1, 0, 0⟩ q51) (@Cash.Proof.normAtom ℝ q2 q8) (@Cash.Proof.normAtom ℝ q2 q16) q70
                                    have q72 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q71 q69) q68
                                    have q74 := fun (q67 : q8 * q16 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q72 q67
                                    have q77 := fun (q75 : Cash.Proof.Holds Cash.Proof.Kind.eq q12) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q12 _ _ q75 (Or.resolve_right (Or.imp q27 q34 q35) q41) q42)
                                    have q78 := Or.resolve_left (Or.imp q66 q74 (And.right (And.right q23))) q77
                                    have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                    have q80 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q51) (@Eq.refl Bool true)
                                    have q81 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q51)
                                    have q82 := Cash.Proof.heqMul _ _ _ q78 (Cash.Proof.mulL _ _ _ _ _ _ q79 q80 q81)
                                    have q85 := fun (q1 : ¬0 ≤ p) => have q63 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q62 (Cash.Proof.negLE _ _ _ q1) :); have q83 := (Cash.Proof.hadd _ _ _ _ _ q63 q82
                                      (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q56 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                      have q84 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q55 q83 (@Cash.Proof.both ℝ _ _ q52 _ _ _ _ _ q60 (@Cash.Proof.cLeaf ℝ _ q51 _ _ (@Eq.refl Bool true))
                                      (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q84 :)
                                    exact Classical.byContradiction q85),by (set_option backward.isDefEq.respectTransparency false in
                                                                             let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                             have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                             let q4 : ℝ := 2 ^ k
                                                                             have q5 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q2 2)
                                                                             let q6 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                                                             have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q6) rfl
                                                                             have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q4) q5 q7
                                                                             let q9 := rexp (i / 2)
                                                                             have q10 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre q9 1 Cash.Proof.eps)
                                                                             have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q10) rfl
                                                                             have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) (@Cash.Proof.normAtom ℝ q2 q9) q11
                                                                             let q13 := Cash.Proof.pre a 1 (Cash.Proof.pre q9 1 Cash.Proof.eps)
                                                                             have q14 := @Cash.Proof.cLeaf ℝ q2 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                             have q15 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.powAdd ℝ q2 2 k 1) q8) (Cash.Proof.normNeg _ _ _ q12 q14) (@Cash.Proof.aj ℝ _ _ _)
                                                                             have q16 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q15 hk'
                                                                             have q17 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q6) rfl
                                                                             have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q2 q13) (@Eq.refl Bool true)
                                                                             have q19 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 1⟩ q13)
                                                                             have q20 := Cash.Proof.hmul _ _ _ _ _ q16 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q17 q18 q19)
                                                                             let q22 := q4⁻¹
                                                                             have q24 := fun (q21 : 0 < q22) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q22 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q22)
                                                                               (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q21
                                                                             have q26 := @Cash.Proof.cLeaf ℝ q2 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                             have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 q4) q26
                                                                             let q28 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                                                             have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q27 (@Cash.Proof.azl ℝ q2 q28)
                                                                             have q31 := fun (q25 : q4 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q29 q25
                                                                             have q32 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 q4))
                                                                             have q36 := fun (q34 : @LT.lt ℝ _ 0 (2 ^ k)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q4)
                                                                               (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q34
                                                                             have q38 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                             have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 2) q38
                                                                             have q40 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                                                             have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q39 q40
                                                                             have q43 := fun (q37 : @LE.le ℝ _ 2 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q41 q37
                                                                             have q44 := And.left (And.right (@Cash.Rules.powFacts ℝ q2 2 k))
                                                                             have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                             have q47 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q46
                                                                             have q48 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                             have q50 := fun (q45 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.ge (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } Cash.Proof.eps)) =>
                                                                               have q49 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q45 q47 q48 :); (Cash.Proof.hfalse q49 :)
                                                                             have q51 := @Cash.Proof.cLeaf ℝ q2 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                             have q53 := fun (q33 : Cash.Proof.Holds Cash.Proof.Kind.ge q28) => have q52 := (Cash.Proof.hadd _ _ _ _ _ q33 (Or.resolve_right (Or.imp q36 q43 q44) q50) q51 :);
                                                                               (Cash.Proof.hfalse q52 :)
                                                                             have q54 := Or.resolve_right (Or.imp q24 q31 (And.left q32)) q53
                                                                             let q55 := Cash.Proof.pre q22 1 Cash.Proof.eps
                                                                             have q56 := Cash.Proof.preL q9 _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q55)
                                                                             have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (Cash.Proof.preL a _ _ _ 1 q56) (@Eq.refl Bool true)
                                                                             have q58 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q55)
                                                                             have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
                                                                             let q60 := Cash.Proof.pre q4 1 q55
                                                                             let q61 := Cash.Proof.pre a 1 (Cash.Proof.pre q9 1 q55)
                                                                             have q62 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q60) (Cash.Proof.leaf ⟨0, 1, 1⟩ q61)
                                                                             have q63 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q20 q54 (Cash.Proof.mulL _ _ _ _ _ _ q59 q57 q62)
                                                                             have q64 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                             have q65 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q64
                                                                             have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q56) rfl
                                                                             let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q61
                                                                             have q68 := @Cash.Proof.normMul ℝ _ (a * q9) q22 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) (Cash.Proof.leaf ⟨1, 0, 0⟩ q55) q67 q12 (@Cash.Proof.normAtom ℝ q2 q22) q66
                                                                             have q69 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (a * q9) q4) q68
                                                                             have q70 := @Cash.Proof.ajs ℝ q2 q67 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                             have q71 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                             have q72 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q67
                                                                             have q73 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q67 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                               ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q67) q71 q72
                                                                             have q74 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q69 q65 q70) q65 q73
                                                                             have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                             have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q2 q61) (@Eq.refl Bool true)
                                                                             have q78 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q61)
                                                                             have q82 := fun (q80 : q4 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q29 q80
                                                                             have q84 := @Cash.Proof.cLeaf ℝ q2 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                             have q85 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q4) (@Cash.Proof.normAtom ℝ q2 q22) q59
                                                                             have q86 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q60)
                                                                             have q87 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q85 q84) q86
                                                                             have q89 := fun (q83 : q4 * q22 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q87 q83
                                                                             have q92 := fun (q90 : Cash.Proof.Holds Cash.Proof.Kind.eq q28) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q28 _ _ q90 (Or.resolve_right
                                                                               (Or.imp q36 q43 q44) q50) q51)
                                                                             have q93 := Or.resolve_left (Or.imp q82 q89 (And.right (And.right q32))) q92
                                                                             have q96 := fun (q1 : ¬p ≤ 1) => have q75 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q74 (Cash.Proof.negLE _ _ _ q1) :);
                                                                               have q79 := (Cash.Proof.hmul _ _ _ _ _ q75 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q76 q77 q78) :);
                                                                               have q94 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q79 q93 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
                                                                               (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q95 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q63 q94
                                                                               (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q61 _ _ (@Eq.refl Bool true)) q84 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q95 :)
                                                                             exact Classical.byContradiction q96)⟩
  refine ⟨fun b => 2 ^ (k + b.toNat), spinner p hp, ?_, ?_, ?_⟩
  · intro b
    refine ⟨⟨_,rfl⟩,?_,?_⟩ <;> cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> push_cast <;> (first
                                                                                                           | (set_option backward.isDefEq.respectTransparency false in
                                                                                                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                              let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                              have q4 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (rexp (i / 2)) 1 Cash.Proof.eps)
                                                                                                              have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q4) rfl
                                                                                                              have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) (@Cash.Proof.normAtom ℝ q3 (rexp (i / 2))) q5
                                                                                                              have q7 := @Cash.Proof.normAtom ℝ q3 (rexp (OfScientific.ofScientific 4 true 1 * i))
                                                                                                              have q8 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (rexp (OfScientific.ofScientific 4 true 1 * i)) 1 Cash.Proof.eps)
                                                                                                              have q9 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q8 (@Eq.refl Bool true)
                                                                                                              have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) q7 q9
                                                                                                              have q11 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp (OfScientific.ofScientific 4 true 1 * i)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩)
                                                                                                                (⟨0, 2, 0⟩) rfl
                                                                                                              have q12 := Cash.Proof.normSub _ _ _ _ _ q6 (Cash.Proof.normNeg _ _ _ q10 q11) (@Cash.Proof.ajs ℝ _ _ _)
                                                                                                              have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 bound
                                                                                                              have q14 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (2 ^ k) 1 Cash.Proof.eps)
                                                                                                              have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                                                                                                              have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (2 ^ k)) (@Cash.Proof.normPowZero ℝ q3 2) q15
                                                                                                              have q17 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (2 ^ k) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              have q18 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.powAdd ℝ q3 2 k 0) q16) q17
                                                                                                              have q19 := Cash.Proof.normSub _ _ _ _ _ q7 q18 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                              have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q14 rfl
                                                                                                              have q22 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (rexp (OfScientific.ofScientific 4 true 1 * i)) 1 Cash.Proof.eps)
                                                                                                              have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q22 (@Eq.refl Bool true)
                                                                                                              have q24 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (rexp
                                                                                                                (OfScientific.ofScientific 4 true 1 * i)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre
                                                                                                                (2 ^ k) 1 Cash.Proof.eps))
                                                                                                              have q26 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q3 2)
                                                                                                              have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q14 rfl
                                                                                                              have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (2 ^ k)) q26 q27
                                                                                                              have q29 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre a 1 (Cash.Proof.pre (rexp (i / 2)) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩)
                                                                                                                (⟨0, 1, 0⟩) rfl
                                                                                                              have q30 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (2 ^ k) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                                                (Cash.Proof.pre a 1 (Cash.Proof.pre (rexp (i / 2)) 1 Cash.Proof.eps)))
                                                                                                              have q31 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.powAdd ℝ q3 2 k 1) q28) (Cash.Proof.normNeg _ _ _ q6 q29) q30
                                                                                                              have q32 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q31 hk'
                                                                                                              have q35 := fun (q1 : ¬rexp (OfScientific.ofScientific 4 true 1 * i) ≤ 2 ^ (k + 0)) =>
                                                                                                                have q20 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                                                                                have q25 := (Cash.Proof.hmul _ _ _ _ _ q20 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q23 q21 q24) :);
                                                                                                                have q33 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q25 q32 (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                                                                                (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))
                                                                                                                (@Cash.Proof.aj ℝ _ _ _)) :); have q34 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q33
                                                                                                                (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q29 (@Cash.Proof.azl ℝ _ _)) :);
                                                                                                                (Cash.Proof.hfalse q34 :)
                                                                                                              exact Classical.byContradiction q35)
                                                                                                           | (set_option backward.isDefEq.respectTransparency false in
                                                                                                              let q2 := rexp (OfScientific.ofScientific 4 true 1 * i)
                                                                                                              have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                              let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                              let q5 := rexp (i / 2)
                                                                                                              have q6 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q5 1 Cash.Proof.eps)
                                                                                                              have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q6) rfl
                                                                                                              have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 a) (@Cash.Proof.normAtom ℝ q4 q5) q7
                                                                                                              let q9 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                                                                              have q10 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q9) (@Eq.refl Bool true)
                                                                                                              have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 q2) q10
                                                                                                              have q12 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                              have q13 := Cash.Proof.normSub _ _ _ _ _ q8 (Cash.Proof.normNeg _ _ _ q11 q12) (@Cash.Proof.ajs ℝ _ _ _)
                                                                                                              have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 bound
                                                                                                              have q15 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q4 2)
                                                                                                              let q16 : ℝ := Cash.Proof.pre (2 ^ k) 1 Cash.Proof.eps
                                                                                                              have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q16) rfl
                                                                                                              have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (2 ^ k)) q15 q17
                                                                                                              have q19 := @Cash.Proof.cLeaf ℝ q4 q16 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                              have q20 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.powAdd ℝ q4 2 k 1) q18) q19
                                                                                                              have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q20 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                              have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q9) (@Eq.refl Bool true)
                                                                                                              have q24 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q4 q16) rfl
                                                                                                              have q25 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q9) (Cash.Proof.leaf ⟨0, 4, 0⟩ q16)
                                                                                                              have q27 := @Cash.Proof.cLeaf ℝ q4 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (2 ^ k)) q27
                                                                                                              let q29 := Cash.Proof.pre a 1 (Cash.Proof.pre q5 1 Cash.Proof.eps)
                                                                                                              let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
                                                                                                              have q31 := @Cash.Proof.aj ℝ q4 q30 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
                                                                                                              have q32 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q8 q28 q31) hk
                                                                                                              have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q29) (@Eq.refl Bool true)
                                                                                                              have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q16) rfl
                                                                                                              have q35 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q29) (Cash.Proof.leaf ⟨0, 2, 0⟩ q16)
                                                                                                              have q36 := Cash.Proof.hmul _ _ _ _ _ q32 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q33 q34 q35)
                                                                                                              have q37 := Eq.trans (@Cash.Rules.powAdd ℝ q4 2 k 1) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (2 ^ k))
                                                                                                                (@Cash.Proof.normPowOne ℝ _ _ _ (@Cash.Proof.normNat ℝ q4 2)) q17)
                                                                                                              have q38 := @Cash.Proof.cLeaf ℝ q4 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
                                                                                                              have q40 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q16) q39
                                                                                                              have q41 := Cash.Proof.normSub _ _ _ _ _ q37 (@Cash.Proof.normNeg ℝ _ (a * q5) q30 q39 q8 q38) q40
                                                                                                              have q42 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q41 hk'
                                                                                                              have q43 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsR ℝ q4 q29) rfl
                                                                                                              have q44 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q16) rfl
                                                                                                              have q45 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 3, 0⟩ q29) (Cash.Proof.leaf ⟨6, 0, 0⟩ q16)
                                                                                                              have q46 := Cash.Proof.hmul _ _ _ _ _ q42 (@Cash.Proof.hpos ℝ q4 (⟨3, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q43 q44 q45)
                                                                                                              have q47 := @Cash.Proof.aLeaf ℝ q4 q29 (⟨2, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              have q48 := @Cash.Proof.aLeaf ℝ q4 q16 (⟨0, 2, 0⟩) (⟨6, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                                                              have q49 := @Cash.Proof.aj ℝ q4 q39 (Cash.Proof.leaf ⟨4, 0, 0⟩ q16)
                                                                                                              have q50 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q36 q46 (Cash.Proof.both _ _ _ _ _ _ _ q47 q48 q49)
                                                                                                              have q53 := fun (q1 : ¬q2 ≤ 2 ^ (k + 1)) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q21
                                                                                                                (Cash.Proof.negLE _ _ _ q1) :); have q26 := (Cash.Proof.hmul _ _ _ _ _ q22 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl)
                                                                                                                (Cash.Proof.mulL _ _ _ _ _ _ q23 q24 q25) :); have q51 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q26 q50
                                                                                                                (@Cash.Proof.left1 ℝ _ _ _ _ q39 _ (@Cash.Proof.right1 ℝ _ q39 _ _ _ q39 (@Cash.Proof.cLeaf ℝ _ q16 _ _ (@Eq.refl Bool true))
                                                                                                                (@Cash.Proof.azr ℝ _ q39)) (@Cash.Proof.aj ℝ _ _ q39)) :); have q52 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q14 q51
                                                                                                                (@Cash.Proof.both ℝ _ _ q30 _ q39 _ _ _ (@Cash.Proof.cLeaf ℝ _ q9 _ _ (@Eq.refl Bool true)) q38 (@Cash.Proof.azl ℝ _ _)) :);
                                                                                                                (Cash.Proof.hfalse q52 :)
                                                                                                              exact Classical.byContradiction q53)
                                                                                                           | (set_option backward.isDefEq.respectTransparency false in
                                                                                                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                              let q3 := rexp (i / 2)
                                                                                                              let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                              let q5 := Cash.Proof.pre a 1 Cash.Proof.eps
                                                                                                              have q6 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q5)
                                                                                                              have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
                                                                                                              have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 a) (@Cash.Proof.normAtom ℝ q4 q3) q7
                                                                                                              let q9 : ℝ := Cash.Proof.pre (2 ^ k) 1 Cash.Proof.eps
                                                                                                              have q10 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (2 ^ k)) q10
                                                                                                              let q12 := Cash.Proof.pre q3 1 q5
                                                                                                              have q13 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                                                                                                              have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q8 q11 q13) hk
                                                                                                              have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q9) rfl
                                                                                                              have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (2 ^ k)) (@Cash.Proof.normPowZero ℝ q4 2) q15
                                                                                                              let q17 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                                                                              have q18 := @Cash.Proof.cLeaf ℝ q4 q17 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                              have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ q3 _ _ _ (@Cash.Proof.normNat ℝ _ 2)
                                                                                                                (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl)) q18
                                                                                                              have q20 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.powAdd ℝ q4 2 k 0) q16) q19 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                              have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                                                              have q23 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q22
                                                                                                              have q24 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q24
                                                                                                              have q26 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                                                                                              have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q25 q26
                                                                                                              have q28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 (And.right ha)
                                                                                                              have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                                                                              have q30 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q5)
                                                                                                              have q31 := Cash.Proof.hmul _ _ _ _ _ q28 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q22 q29 q30)
                                                                                                              have q32 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                                                                                                              have q33 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q5)
                                                                                                              have q34 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q23 q31 (Cash.Proof.right0 _ _ _ _ _ q32 q33)
                                                                                                              have q35 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3)
                                                                                                                (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) ep
                                                                                                              have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q17) rfl
                                                                                                              have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q6 rfl
                                                                                                              have q38 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (Cash.Proof.leaf ⟨0, 1, 1⟩ q12)
                                                                                                              have q39 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q34 q35 (Cash.Proof.mulL _ _ _ _ _ _ q36 q37 q38)
                                                                                                              have q40 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q12) (@Eq.refl Bool true)
                                                                                                              have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q17) rfl
                                                                                                              have q42 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) (Cash.Proof.leaf ⟨2, 0, 0⟩ q17)
                                                                                                              have q43 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q39 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl)
                                                                                                                (Cash.Proof.mulL _ _ _ _ _ _ q40 q41 q42)
                                                                                                              have q46 := fun (q1 : ¬2 ^ (k + 0) ≤ 2 * q3) => have q21 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20
                                                                                                                (Cash.Proof.negLE _ _ _ q1) :); have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q21 q43 (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                                                                                (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q17 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))
                                                                                                                (@Cash.Proof.aj ℝ _ _ _)) :); have q45 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q14 q44
                                                                                                                (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q9 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q12 _ _
                                                                                                                (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q45 :)
                                                                                                              exact Classical.byContradiction q46)
                                                                                                           | (set_option backward.isDefEq.respectTransparency false in
                                                                                                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                              let q3 := rexp (i / 2)
                                                                                                              let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                              have q5 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3)
                                                                                                                (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) ep
                                                                                                              have q6 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q6
                                                                                                              have q8 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                                                (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                                                                              have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q7 q8
                                                                                                              have q10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 (And.right ha)
                                                                                                              have q11 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre q3 1 Cash.Proof.eps)
                                                                                                              have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
                                                                                                              have q13 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre a 1 Cash.Proof.eps)
                                                                                                              have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q13) rfl
                                                                                                              have q15 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                                                (Cash.Proof.pre q3 1 (Cash.Proof.pre a 1 Cash.Proof.eps)))
                                                                                                              have q16 := Cash.Proof.hmul _ _ _ _ _ q5 q10 (Cash.Proof.mulR _ _ _ _ _ _ q12 q14 q15)
                                                                                                              have q17 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q4 2)
                                                                                                              have q18 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (2 ^ k) 1 Cash.Proof.eps)
                                                                                                              have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q18 rfl
                                                                                                              have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (2 ^ k)) q17 q19
                                                                                                              have q21 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                              have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ q3 _ _ _ (@Cash.Proof.normNat ℝ q4 2)
                                                                                                                (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl)) q21
                                                                                                              have q23 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.powAdd ℝ q4 2 k 1) q20) q22 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                              have q25 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q18 rfl
                                                                                                              have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) q11 rfl
                                                                                                              have q27 := Cash.Proof.mulL _ _ _ _ _ _ q25 q26 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                              have q29 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre a 1 Cash.Proof.eps)
                                                                                                              have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q3 _ _ _ 1 q29) rfl
                                                                                                              have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 a) (@Cash.Proof.normAtom ℝ q4 q3) q30
                                                                                                              have q32 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (2 ^ k) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (2 ^ k)) q32
                                                                                                              have q34 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 (Cash.Proof.pre a 1 Cash.Proof.eps)))
                                                                                                                (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (2 ^ k) 1 Cash.Proof.eps))
                                                                                                              have q35 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q31 q33 q34) hk
                                                                                                              have q38 := fun (q1 : ¬2 ^ (k + 1) ≤ 2 * q3) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23
                                                                                                                (Cash.Proof.negLE _ _ _ q1) :); have q28 := (Cash.Proof.hmul _ _ _ _ _ q24 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q27 :);
                                                                                                                have q36 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q28 q35 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q32
                                                                                                                (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) :);
                                                                                                                have q37 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q16 q36 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                                                                (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q37 :)
                                                                                                              exact Classical.byContradiction q38))
  · intro b
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true,gain] <;> push_cast <;> (first
                                                                                     | (set_option backward.isDefEq.respectTransparency false in
                                                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                        let q3 : ℝ := 2 ^ (k + 0)
                                                                                        let q4 := rexp (i / 2)
                                                                                        let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                        let q6 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                                                                        have q7 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q6)
                                                                                        have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
                                                                                        have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 a) (@Cash.Proof.normAtom ℝ q5 q4) q8
                                                                                        let q10 : ℝ := 2 ^ k
                                                                                        let q11 := Cash.Proof.pre q10 1 Cash.Proof.eps
                                                                                        have q12 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                        have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q10) q12
                                                                                        let q14 := Cash.Proof.pre a 1 q6
                                                                                        let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                                                                                        let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                                                                                        have q17 := Cash.Proof.normSub _ _ _ _ _ q9 q13 (@Cash.Proof.ajs ℝ q5 q15 q16)
                                                                                        have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 hk
                                                                                        have q20 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                        have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q20
                                                                                        let q22 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                                                                        have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q21 (@Cash.Proof.azl ℝ q5 q22)
                                                                                        have q25 := fun (q19 : q4 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q23 q19
                                                                                        let q27 := q4⁻¹
                                                                                        let q28 := Cash.Proof.pre q27 1 Cash.Proof.eps
                                                                                        have q29 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q28)
                                                                                        have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 (@Eq.refl Bool true)
                                                                                        have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (@Cash.Proof.normAtom ℝ q5 q27) q30
                                                                                        let q32 := Cash.Proof.pre q4 1 q28
                                                                                        have q33 := @Cash.Proof.cLeaf ℝ q5 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                        have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q31 q33) (@Cash.Proof.aj ℝ _ _ _)
                                                                                        have q36 := fun (q26 : q4 * q27 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q34 q26
                                                                                        have q37 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q4))
                                                                                        have q39 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4)
                                                                                          (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) ep
                                                                                        have q40 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                        have q42 := fun (q38 : Cash.Proof.Holds Cash.Proof.Kind.eq q22) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q38 q39 q40)
                                                                                        have q43 := Or.resolve_left (Or.imp q25 q36 (And.right (And.right q37))) q42
                                                                                        have q44 := @Cash.Proof.preB ℝ _ q4 q28 Cash.Proof.eps q28 1 1 (@Cash.Proof.epsR ℝ q5 q28)
                                                                                        let q45 := Cash.Proof.pre q4 2 q28
                                                                                        have q46 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ a q32 q6 q45 1 q44) (@Eq.refl Bool true)
                                                                                        have q47 := @Cash.Proof.preR ℝ _ q10 q32 Cash.Proof.eps q32 1 (@Cash.Proof.epsR ℝ q5 q32)
                                                                                        have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q47 (@Eq.refl Bool true)
                                                                                        let q49 := Cash.Proof.pre q10 1 q32
                                                                                        let q50 := Cash.Proof.leaf ⟨0, 1, 0⟩ q49
                                                                                        let q51 := Cash.Proof.pre a 1 q45
                                                                                        let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
                                                                                        have q53 := Cash.Proof.mulR _ _ _ _ _ _ q48 q46 (@Cash.Proof.ajs ℝ q5 q50 q52)
                                                                                        have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q11) rfl
                                                                                        have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q14) (@Eq.refl Bool true)
                                                                                        let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                                                                        let q57 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
                                                                                        have q58 := Cash.Proof.mulR _ _ _ _ _ _ q54 q55 (@Cash.Proof.aj ℝ q5 q56 q57)
                                                                                        have q59 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q52 q56) (Cash.Proof.node q50 q57)
                                                                                        have q60 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q56 q52) (@Cash.Proof.ajs ℝ q5 q57 q50) q59
                                                                                        have q61 := Cash.Proof.heqMul _ _ _ q43 (Cash.Proof.mulL _ _ _ _ _ _ q58 q53 q60)
                                                                                        have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q51) (@Eq.refl Bool true)
                                                                                        have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
                                                                                        let q64 := Cash.Proof.leaf ⟨0, 1, 0⟩ q51
                                                                                        have q65 := Cash.Proof.mulL _ _ _ _ _ _ q62 q63 (@Cash.Proof.aj ℝ q5 q64 q16)
                                                                                        have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q49) (@Eq.refl Bool true)
                                                                                        have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q14) (@Eq.refl Bool true)
                                                                                        let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
                                                                                        have q69 := Cash.Proof.mulL _ _ _ _ _ _ q66 q67 (@Cash.Proof.aj ℝ q5 q68 q15)
                                                                                        have q70 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q64 q16) (Cash.Proof.node q68 q15)
                                                                                        have q71 := Cash.Proof.heqMul _ _ _ q61 (Cash.Proof.mulL _ _ _ _ _ _ q65 q69 q70)
                                                                                        have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q5 q14) rfl
                                                                                        let q73 := Cash.Proof.leaf ⟨0, 1, 1⟩ q14
                                                                                        have q74 := Cash.Proof.mulR _ _ _ _ _ _ q54 q72 (@Cash.Proof.aj ℝ q5 q56 q73)
                                                                                        have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.preR ℝ _ a q32 q6 q45 1 q44) rfl
                                                                                        let q76 := Cash.Proof.leaf ⟨1, 0, 1⟩ q51
                                                                                        have q77 := Cash.Proof.mulR _ _ _ _ _ _ q48 q75 (@Cash.Proof.ajs ℝ q5 q50 q76)
                                                                                        have q78 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q76 q56) (Cash.Proof.node q50 q73)
                                                                                        have q79 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q56 q76) (@Cash.Proof.ajs ℝ q5 q73 q50) q78
                                                                                        have q80 := Cash.Proof.heqMul _ _ _ q43 (Cash.Proof.mulL _ _ _ _ _ _ q74 q77 q79)
                                                                                        have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q51) rfl
                                                                                        have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
                                                                                        let q83 := Cash.Proof.leaf ⟨2, 0, 0⟩ q11
                                                                                        have q84 := Cash.Proof.mulL _ _ _ _ _ _ q81 q82 (@Cash.Proof.aj ℝ q5 q52 q83)
                                                                                        have q85 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q49) rfl
                                                                                        have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q14) rfl
                                                                                        let q87 := Cash.Proof.leaf ⟨0, 2, 0⟩ q49
                                                                                        have q88 := Cash.Proof.mulL _ _ _ _ _ _ q85 q86 (@Cash.Proof.aj ℝ q5 q87 q57)
                                                                                        let q89 := Cash.Proof.node q52 q83
                                                                                        have q90 := @Cash.Proof.aj ℝ q5 q89 (Cash.Proof.node q87 q57)
                                                                                        have q91 := Cash.Proof.heqMul _ _ _ q80 (Cash.Proof.mulL _ _ _ _ _ _ q84 q88 q90)
                                                                                        have q92 := @Cash.Proof.normAtom ℝ q5 (rexp (OfScientific.ofScientific 4 true 1 * i))
                                                                                        let q93 := Cash.Proof.pre (rexp (OfScientific.ofScientific 4 true 1 * i)) 1 Cash.Proof.eps
                                                                                        have q94 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q93) (@Eq.refl Bool true)
                                                                                        have q95 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) q92 q94
                                                                                        have q96 := @Cash.Proof.cLeaf ℝ q5 q93 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                        have q97 := Cash.Proof.normSub _ _ _ _ _ q9 (Cash.Proof.normNeg _ _ _ q95 q96) (@Cash.Proof.aj ℝ _ q15 _)
                                                                                        have q98 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q97 bound
                                                                                        have q99 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                        let q100 := Cash.Proof.leaf ⟨0, 2, 0⟩ q93
                                                                                        have q101 := Cash.Proof.right0 _ _ _ _ _ q99 (@Cash.Proof.azl ℝ q5 q100)
                                                                                        have q102 := Cash.Proof.left1 _ _ _ _ _ q101 (@Cash.Proof.aj ℝ q5 q87 q100)
                                                                                        have q103 := @Cash.Proof.aj ℝ q5 q89 (Cash.Proof.node q87 q100)
                                                                                        have q104 := Cash.Proof.hadd _ _ _ _ _ q91 q98 (Cash.Proof.left1 _ _ _ _ _ q102 q103)
                                                                                        have q105 := @Cash.Proof.cLeaf ℝ q5 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                        have q106 := @Cash.Proof.aLeaf ℝ q5 q11 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                        have q107 := @Cash.Proof.both ℝ _ q64 q16 q52 q83 Cash.Proof.z q56 q56 q105 q106 (@Cash.Proof.azl ℝ q5 q56)
                                                                                        have q108 := @Cash.Proof.aLeaf ℝ q5 q49 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                        let q109 := Cash.Proof.node q15 q100
                                                                                        have q110 := Cash.Proof.both _ _ _ _ _ _ _ q108 (@Cash.Proof.aj ℝ q5 q15 q100) (@Cash.Proof.aj ℝ q5 q50 q109)
                                                                                        have q111 := @Cash.Proof.aj ℝ q5 q56 (Cash.Proof.node q50 q109)
                                                                                        have q112 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q71 q104 (Cash.Proof.both _ _ _ _ _ _ _ q107 q110 q111)
                                                                                        have q113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
                                                                                        have q114 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q10) (@Cash.Proof.normPowZero ℝ q5 2) q113
                                                                                        have q115 := @Eq.trans ℝ q3 (q10 * 2 ^ 0) q56 (@Cash.Rules.powAdd ℝ q5 2 k 0) q114
                                                                                        have q116 := Cash.Proof.preL q10 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q28)
                                                                                        have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q116 (@Eq.refl Bool true)
                                                                                        have q118 := Cash.Proof.normMul _ _ _ _ _ q115 (@Cash.Proof.normAtom ℝ q5 q27) q117
                                                                                        let q119 := Cash.Proof.pre a 1 Cash.Proof.eps
                                                                                        have q120 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q119) rfl
                                                                                        have q121 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 a) q120
                                                                                        have q122 := @Cash.Proof.cLeaf ℝ q5 q119 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                        have q123 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 q3 q4) q118) (Cash.Proof.normNeg _ _ _ q121 q122)
                                                                                          (@Cash.Proof.aj ℝ _ _ _)
                                                                                        have q125 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                        have q126 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q125
                                                                                        have q127 := Cash.Proof.normSub _ _ _ _ _ q92 q126 (@Cash.Proof.ajs ℝ _ _ _)
                                                                                        have q128 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q127 lo
                                                                                        have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q14) rfl
                                                                                        have q130 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q93) (@Eq.refl Bool true)
                                                                                        have q131 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ q14) (Cash.Proof.leaf ⟨0, 1, 0⟩ q93)
                                                                                        have q132 := Cash.Proof.hmul _ _ _ _ _ q98 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q129 q130 q131)
                                                                                        have q133 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q128 q132 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _
                                                                                          (@Cash.Proof.cLeaf ℝ _ q93 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                                        have q134 := @Cash.Proof.cLeaf ℝ q5 q119 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                        have q135 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 a) q134
                                                                                        have q136 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q119)
                                                                                        have q137 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q135 q136
                                                                                        have q138 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q137 (And.right ha)
                                                                                        have q139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q6) rfl
                                                                                        have q140 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q7 rfl
                                                                                        have q141 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) q57
                                                                                        have q142 := Cash.Proof.hmul _ _ _ _ _ q138 q39 (Cash.Proof.mulL _ _ _ _ _ _ q139 q140 q141)
                                                                                        have q143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                                                                        have q144 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q14) rfl
                                                                                        let q145 := Cash.Proof.leaf ⟨1, 0, 1⟩ q6
                                                                                        have q146 := Cash.Proof.mulL _ _ _ _ _ _ q143 q144 (@Cash.Proof.aj ℝ q5 q145 q73)
                                                                                        have q147 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q142 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q146
                                                                                        have q148 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q133 q147 (@Cash.Proof.both ℝ _ _ _ q145 q73 _ _ _ (@Cash.Proof.aj ℝ _ _ q145)
                                                                                          (@Cash.Proof.cLeaf ℝ _ q14 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))
                                                                                        let q149 := Cash.Proof.pre q10 1 q28
                                                                                        have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q149) (@Eq.refl Bool true)
                                                                                        have q151 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q28)
                                                                                        have q152 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (Cash.Proof.preL q10 _ _ _ 1 q151) (@Eq.refl Bool true)
                                                                                        let q153 := Cash.Proof.leaf ⟨0, 1, 0⟩ q149
                                                                                        let q154 := Cash.Proof.leaf ⟨1, 0, 1⟩ q49
                                                                                        have q155 := Cash.Proof.mulR _ _ _ _ _ _ q150 q152 (@Cash.Proof.ajs ℝ q5 q153 q154)
                                                                                        have q156 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q119) rfl
                                                                                        have q157 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) q7 rfl
                                                                                        let q158 := Cash.Proof.leaf ⟨2, 0, 0⟩ q119
                                                                                        let q159 := Cash.Proof.node q57 q158
                                                                                        have q160 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q145 (Cash.Proof.leaf ⟨0, 2, 0⟩ q119) q158 q57 q159 q156 q157
                                                                                          (@Cash.Proof.ajs ℝ q5 q158 q57)
                                                                                        have q161 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q154 q153) q159
                                                                                        have q163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q49) rfl
                                                                                        have q164 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q149) rfl
                                                                                        let q165 := Cash.Proof.leaf ⟨0, 2, 0⟩ q149
                                                                                        have q166 := Cash.Proof.mulL _ _ _ _ _ _ q163 q164 (@Cash.Proof.aj ℝ q5 q68 q165)
                                                                                        have q167 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q14) rfl
                                                                                        have q168 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q119) rfl
                                                                                        let q169 := Cash.Proof.leaf ⟨0, 2, 0⟩ q14
                                                                                        let q170 := Cash.Proof.leaf ⟨4, 0, 0⟩ q119
                                                                                        have q171 := Cash.Proof.mulL _ _ _ _ _ _ q167 q168 (@Cash.Proof.aj ℝ q5 q169 q170)
                                                                                        let q172 := Cash.Proof.node q68 q165
                                                                                        let q173 := Cash.Proof.node q169 q170
                                                                                        have q174 := Cash.Proof.mulL _ _ _ _ _ _ q166 q171 (@Cash.Proof.aj ℝ q5 q172 q173)
                                                                                        have q176 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q149) rfl
                                                                                        have q177 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q5 q119) rfl
                                                                                        let q178 := Cash.Proof.leaf ⟨2, 0, 0⟩ q149
                                                                                        let q179 := Cash.Proof.leaf ⟨0, 4, 0⟩ q119
                                                                                        have q180 := Cash.Proof.mulL _ _ _ _ _ _ q176 q177 (@Cash.Proof.aj ℝ q5 q178 q179)
                                                                                        have q182 := @Cash.Proof.cLeaf ℝ q5 q149 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                        have q183 := @Cash.Proof.left1 ℝ _ q68 q165 q178 Cash.Proof.z q68 q182 (@Cash.Proof.azr ℝ q5 q68)
                                                                                        have q184 := @Cash.Proof.cLeaf ℝ q5 q119 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                                        have q185 := @Cash.Proof.left1 ℝ _ q169 q170 q179 Cash.Proof.z q169 q184 (@Cash.Proof.azr ℝ q5 q169)
                                                                                        have q186 := @Cash.Proof.both ℝ _ q172 q173 q178 q179 q68 q169 (Cash.Proof.node q68 q169) q183 q185 (@Cash.Proof.aj ℝ q5 q68 q169)
                                                                                        have q188 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                                        have q189 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q32) rfl
                                                                                        have q190 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q32)
                                                                                        have q191 := Cash.Proof.heqMul _ _ _ q43 (Cash.Proof.mulL _ _ _ _ _ _ q188 q189 q190)
                                                                                        have q194 := fun (q192 : 0 < q27) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q27 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q27)
                                                                                          (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q192
                                                                                        have q197 := fun (q195 : q4 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 q195
                                                                                        have q200 := fun (q198 : Cash.Proof.Holds Cash.Proof.Kind.ge q22) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q22 _ _ q198 q39 q40)
                                                                                        have q201 := Or.resolve_right (Or.imp q194 q197 (And.left q37)) q200
                                                                                        have q202 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q28) rfl
                                                                                        have q203 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q29 rfl
                                                                                        have q204 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q28) (Cash.Proof.leaf ⟨1, 0, 1⟩ q32)
                                                                                        have q205 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q148 q201 (Cash.Proof.mulL _ _ _ _ _ _ q202 q203 q204)
                                                                                        have q206 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q32) rfl
                                                                                        have q207 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q5 q28) rfl
                                                                                        have q208 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ q32) (Cash.Proof.leaf ⟨0, 4, 0⟩ q28)
                                                                                        have q209 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q205 (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q206 q207 q208)
                                                                                        have q210 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q191 q209 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _
                                                                                          (@Cash.Proof.cLeaf ℝ _ q32 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                                        have q211 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q28) rfl
                                                                                        let q212 := Cash.Proof.leaf ⟨4, 0, 0⟩ q28
                                                                                        have q213 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (Cash.Proof.leaf
                                                                                          ⟨4, 0, 0⟩ Cash.Proof.eps) q212 q201 (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q211
                                                                                        have q214 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                                        have q215 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q93) rfl
                                                                                        let q216 := Cash.Proof.leaf ⟨2, 0, 0⟩ q93
                                                                                        have q217 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q216
                                                                                        have q218 := Cash.Proof.hmul _ _ _ _ _ q128 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q214 q215 q217)
                                                                                        have q219 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.node q212 q216)
                                                                                        have q220 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q212 q216) q219
                                                                                        have q221 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q213 q218 q220
                                                                                        have q222 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q210 q221 (@Cash.Proof.both ℝ _ _ _ _ _ _ q216 q216
                                                                                          (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.right0 ℝ _ q212 q216 _ _ q216 (@Cash.Proof.cLeaf ℝ _ q28 _ _ (@Eq.refl Bool true))
                                                                                          (@Cash.Proof.azl ℝ _ q216)) (@Cash.Proof.azl ℝ _ q216))
                                                                                        have q224 := @Cash.Proof.cLeaf ℝ q5 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                        have q225 := @Cash.Proof.aLeaf ℝ q5 q14 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                        have q226 := @Cash.Proof.cLeaf ℝ q5 q93 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                        have q227 := @Cash.Proof.both ℝ _ q15 q100 q169 q216 q57 Cash.Proof.z q57 q225 q226 (@Cash.Proof.azr ℝ q5 q57)
                                                                                        have q228 := @Cash.Proof.both ℝ _ q50 q109 q68 (Cash.Proof.node q169 q216) Cash.Proof.z q57 q57 q224 q227 (@Cash.Proof.azl ℝ q5 q57)
                                                                                        have q229 := Cash.Proof.left1 _ _ _ _ _ q228 (@Cash.Proof.aj ℝ q5 q56 q57)
                                                                                        have q231 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                        have q232 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                        have q233 := Cash.Proof.both _ _ _ _ _ _ _ q231 q232 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                                        have q235 := fun (q1 : ¬q3 / q4 ≤ 2 * a) => have q124 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q123 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                                                          have q162 := (Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ q124 q148 (Cash.Proof.mulL _ _ _ _ _ _ q155 q160 q161) :);
                                                                                          have q175 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q162 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q174 :);
                                                                                          have q181 := (Cash.Proof.hmul _ _ _ _ _ q124 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q180 :);
                                                                                          have q187 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q175 q181 q186 :);
                                                                                          have q223 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q187 q222 (@Cash.Proof.left1 ℝ _ q68 q169 q216 _ _
                                                                                          (@Cash.Proof.aj ℝ _ q169 q216) (@Cash.Proof.aj ℝ _ q68 _)) :);
                                                                                          have q230 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q112 q223 q229 :);
                                                                                          have q234 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q18 q230 q233 :); (Cash.Proof.hfalse q234 :)
                                                                                        exact Classical.byContradiction q235)
                                                                                     | (set_option backward.isDefEq.respectTransparency false in
                                                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                        let q3 := rexp (i / 2)
                                                                                        let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                        let q6 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                                                        have q7 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                        have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q7
                                                                                        let q9 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                                                                        have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q8 (@Cash.Proof.azl ℝ q5 q9)
                                                                                        have q12 := fun (q4 : q3 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q10 q4
                                                                                        let q14 := q3⁻¹
                                                                                        let q15 := Cash.Proof.pre q14 1 Cash.Proof.eps
                                                                                        have q16 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q15)
                                                                                        have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 (@Eq.refl Bool true)
                                                                                        have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ q5 q14) q17
                                                                                        let q19 := Cash.Proof.pre q3 1 q15
                                                                                        have q20 := @Cash.Proof.cLeaf ℝ q5 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                        have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q18 q20) (@Cash.Proof.aj ℝ _ _ _)
                                                                                        have q23 := fun (q13 : q3 * q14 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q21 q13
                                                                                        have q24 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q3))
                                                                                        have q26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3)
                                                                                          (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) ep
                                                                                        have q27 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                        have q29 := fun (q25 : Cash.Proof.Holds Cash.Proof.Kind.eq q9) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q25 q26 q27)
                                                                                        have q30 := Or.resolve_left (Or.imp q12 q23 (And.right (And.right q24))) q29
                                                                                        have q31 := @Cash.Proof.preB ℝ _ q3 q15 Cash.Proof.eps q15 1 1 (@Cash.Proof.epsR ℝ q5 q15)
                                                                                        let q32 := Cash.Proof.pre q3 2 q15
                                                                                        have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ a q19 q6 q32 1 q31) (@Eq.refl Bool true)
                                                                                        let q34 : ℝ := 2 ^ k
                                                                                        have q35 := @Cash.Proof.preR ℝ _ q34 q19 Cash.Proof.eps q19 1 (@Cash.Proof.epsR ℝ q5 q19)
                                                                                        have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q35 (@Eq.refl Bool true)
                                                                                        let q37 := Cash.Proof.pre q34 1 q19
                                                                                        let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
                                                                                        let q39 := Cash.Proof.pre a 1 q32
                                                                                        let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
                                                                                        have q41 := Cash.Proof.mulR _ _ _ _ _ _ q36 q33 (@Cash.Proof.ajs ℝ q5 q38 q40)
                                                                                        let q42 := Cash.Proof.pre q34 1 Cash.Proof.eps
                                                                                        have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q42) rfl
                                                                                        let q44 := Cash.Proof.pre a 1 q6
                                                                                        have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q44) (@Eq.refl Bool true)
                                                                                        let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q42
                                                                                        let q47 := Cash.Proof.leaf ⟨0, 1, 0⟩ q44
                                                                                        have q48 := Cash.Proof.mulR _ _ _ _ _ _ q43 q45 (@Cash.Proof.aj ℝ q5 q46 q47)
                                                                                        let q49 := Cash.Proof.node q40 q46
                                                                                        let q50 := Cash.Proof.node q38 q47
                                                                                        have q51 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q46 q40) (@Cash.Proof.ajs ℝ q5 q47 q38) (@Cash.Proof.aj ℝ q5 q49 q50)
                                                                                        have q52 := Cash.Proof.heqMul _ _ _ q30 (Cash.Proof.mulL _ _ _ _ _ _ q48 q41 q51)
                                                                                        have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q39) (@Eq.refl Bool true)
                                                                                        have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q42) rfl
                                                                                        let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
                                                                                        let q56 := Cash.Proof.leaf ⟨0, 1, 0⟩ q42
                                                                                        have q57 := Cash.Proof.mulL _ _ _ _ _ _ q53 q54 (@Cash.Proof.aj ℝ q5 q55 q56)
                                                                                        have q58 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q37) (@Eq.refl Bool true)
                                                                                        have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q44) (@Eq.refl Bool true)
                                                                                        let q60 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
                                                                                        let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
                                                                                        have q62 := Cash.Proof.mulL _ _ _ _ _ _ q58 q59 (@Cash.Proof.aj ℝ q5 q60 q61)
                                                                                        have q63 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q55 q56) (Cash.Proof.node q60 q61)
                                                                                        have q64 := Cash.Proof.heqMul _ _ _ q52 (Cash.Proof.mulL _ _ _ _ _ _ q57 q62 q63)
                                                                                        have q65 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q5 2)
                                                                                        have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q42) rfl
                                                                                        have q67 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q34) q65 q66
                                                                                        have q68 := Cash.Proof.preL q34 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q15)
                                                                                        have q69 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q68 (@Eq.refl Bool true)
                                                                                        have q70 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.powAdd ℝ q5 2 k 1) q67) (@Cash.Proof.normAtom ℝ q5 q14) q69
                                                                                        have q71 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (2 ^ (k + 1)) q3) q70
                                                                                        let q72 := Cash.Proof.pre a 1 Cash.Proof.eps
                                                                                        have q73 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q72) rfl
                                                                                        have q74 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 a) q73
                                                                                        have q75 := @Cash.Proof.cLeaf ℝ q5 q72 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                        have q76 := Cash.Proof.normSub _ _ _ _ _ q71 (Cash.Proof.normNeg _ _ _ q74 q75) (@Cash.Proof.aj ℝ _ _ _)
                                                                                        have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q72) rfl
                                                                                        let q79 := Cash.Proof.pre q34 1 q15
                                                                                        have q80 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q79) (@Eq.refl Bool true)
                                                                                        let q81 := Cash.Proof.leaf ⟨1, 0, 0⟩ q79
                                                                                        let q82 := Cash.Proof.leaf ⟨0, 1, 0⟩ q72
                                                                                        have q83 := Cash.Proof.mulL _ _ _ _ _ _ q80 q78 (@Cash.Proof.aj ℝ q5 q81 q82)
                                                                                        have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                                        have q86 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q85
                                                                                        have q87 := @Cash.Proof.cLeaf ℝ q5 q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                        have q88 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 a) q87
                                                                                        have q89 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q82
                                                                                        have q90 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q88 q89
                                                                                        have q91 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q90 (And.right ha)
                                                                                        have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q72) rfl
                                                                                        have q93 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q72)
                                                                                        have q94 := Cash.Proof.hmul _ _ _ _ _ q91 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q85 q92 q93)
                                                                                        have q95 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                                                                                        have q96 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q72)
                                                                                        have q97 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q86 q94 (Cash.Proof.right0 _ _ _ _ _ q95 q96)
                                                                                        have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q6) rfl
                                                                                        have q99 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q6)
                                                                                        have q100 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q99 rfl
                                                                                        let q101 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                                                                        let q102 := Cash.Proof.leaf ⟨0, 1, 1⟩ q44
                                                                                        have q103 := Cash.Proof.mulL _ _ _ _ _ _ q98 q100 (@Cash.Proof.aj ℝ q5 q101 q102)
                                                                                        have q104 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q97 q26 q103
                                                                                        have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 rfl
                                                                                        let q106 := Cash.Proof.leaf ⟨1, 0, 0⟩ q72
                                                                                        have q107 := @Cash.Proof.normMul ℝ _ a q3 q106 q101 q61 (@Cash.Proof.normAtom ℝ q5 a) (@Cash.Proof.normAtom ℝ q5 q3) q105
                                                                                        have q108 := @Cash.Proof.normAtom ℝ q5 (rexp (OfScientific.ofScientific 4 true 1 * i))
                                                                                        let q109 := Cash.Proof.pre (rexp (OfScientific.ofScientific 4 true 1 * i)) 1 Cash.Proof.eps
                                                                                        have q110 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q109) (@Eq.refl Bool true)
                                                                                        have q111 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) q108 q110
                                                                                        have q112 := @Cash.Proof.cLeaf ℝ q5 q109 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                        have q113 := @Cash.Proof.aj ℝ q5 q61 (Cash.Proof.leaf ⟨0, 2, 0⟩ q109)
                                                                                        have q114 := Cash.Proof.normSub _ _ _ _ _ q107 (Cash.Proof.normNeg _ _ _ q111 q112) q113
                                                                                        have q115 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q114 bound
                                                                                        have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q44) rfl
                                                                                        have q117 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q109) (@Eq.refl Bool true)
                                                                                        have q118 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ q44) (Cash.Proof.leaf ⟨0, 1, 0⟩ q109)
                                                                                        have q119 := Cash.Proof.hmul _ _ _ _ _ q115 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q116 q117 q118)
                                                                                        have q120 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q104 q119 (@Cash.Proof.left1 ℝ _ q101 q102 _ _ _
                                                                                          (@Cash.Proof.right0 ℝ _ _ _ q102 _ _ (@Cash.Proof.cLeaf ℝ _ q44 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ q101 _))
                                                                                        have q121 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q15)
                                                                                        have q122 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q34 _ _ _ 1 q121) (@Eq.refl Bool true)
                                                                                        have q123 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q99 rfl
                                                                                        have q124 := @Cash.Proof.mulL ℝ _ q81 q82 q101 q60 q47 (Cash.Proof.node q60 q47) q122 q123 (@Cash.Proof.aj ℝ q5 q60 q47)
                                                                                        have q125 := Cash.Proof.preL q14 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q109)
                                                                                        let q126 := Cash.Proof.pre q14 1 q109
                                                                                        have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q34 q15 q109 q126 1 q125) (@Eq.refl Bool true)
                                                                                        have q128 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q109)
                                                                                        have q129 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q128 rfl
                                                                                        let q130 := Cash.Proof.pre q34 1 q126
                                                                                        let q131 := Cash.Proof.leaf ⟨0, 1, 0⟩ q130
                                                                                        let q132 := Cash.Proof.pre a 1 q109
                                                                                        let q133 := Cash.Proof.leaf ⟨1, 0, 0⟩ q132
                                                                                        have q134 := Cash.Proof.mulL _ _ _ _ _ _ q127 q129 (@Cash.Proof.aj ℝ q5 q131 q133)
                                                                                        have q135 := Cash.Proof.mulR _ _ _ _ _ _ q124 q134 (@Cash.Proof.ajs ℝ _ _ _)
                                                                                        have q138 := @Cash.Proof.cLeaf ℝ q5 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                        have q139 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q34) q138
                                                                                        have q140 := @Cash.Proof.normSub ℝ _ (a * q3) q34 q61 q56 (Cash.Proof.node q56 q61) q107 q139 (@Cash.Proof.ajs ℝ q5 q61 q56)
                                                                                        have q141 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q140 hk
                                                                                        have q142 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q5 q44) rfl
                                                                                        have q143 := @Cash.Proof.mulR ℝ _ q46 q102 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q46 q102 (Cash.Proof.node q46 q102) q43 q142
                                                                                          (@Cash.Proof.aj ℝ q5 q46 q102)
                                                                                        have q144 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.preR ℝ _ a q19 q6 q32 1 q31) rfl
                                                                                        let q145 := Cash.Proof.leaf ⟨1, 0, 1⟩ q39
                                                                                        have q146 := Cash.Proof.mulR _ _ _ _ _ _ q36 q144 (@Cash.Proof.ajs ℝ q5 q38 q145)
                                                                                        have q147 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q145 q46) (Cash.Proof.node q38 q102)
                                                                                        have q148 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q46 q145) (@Cash.Proof.ajs ℝ q5 q102 q38) q147
                                                                                        have q149 := Cash.Proof.heqMul _ _ _ q30 (Cash.Proof.mulL _ _ _ _ _ _ q143 q146 q148)
                                                                                        have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q39) rfl
                                                                                        let q151 := Cash.Proof.leaf ⟨2, 0, 0⟩ q42
                                                                                        have q152 := Cash.Proof.mulL _ _ _ _ _ _ q150 q66 (@Cash.Proof.aj ℝ q5 q40 q151)
                                                                                        have q153 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q37) rfl
                                                                                        have q154 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q44) rfl
                                                                                        let q155 := Cash.Proof.leaf ⟨0, 2, 0⟩ q37
                                                                                        have q156 := Cash.Proof.mulL _ _ _ _ _ _ q153 q154 (@Cash.Proof.aj ℝ q5 q155 q47)
                                                                                        let q157 := Cash.Proof.node q40 q151
                                                                                        let q158 := Cash.Proof.node q155 q47
                                                                                        have q159 := Cash.Proof.mulL _ _ _ _ _ _ q152 q156 (@Cash.Proof.aj ℝ q5 q157 q158)
                                                                                        have q160 := @Cash.Proof.aLeaf ℝ q5 q42 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                        have q161 := @Cash.Proof.right1 ℝ _ q40 q151 q56 q46 q49 q160 (@Cash.Proof.aj ℝ q5 q40 q46)
                                                                                        have q162 := @Cash.Proof.cLeaf ℝ q5 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                        have q163 := @Cash.Proof.right1 ℝ _ q155 q47 q61 Cash.Proof.z q155 q162 (@Cash.Proof.azr ℝ q5 q155)
                                                                                        have q164 := @Cash.Proof.both ℝ _ q56 q61 q157 q158 q49 q155 (Cash.Proof.node q49 q155) q161 q163 (@Cash.Proof.aj ℝ q5 q49 q155)
                                                                                        have q165 := Cash.Proof.hadd _ _ _ _ _ q141 (Cash.Proof.heqMul _ _ _ q149 q159) q164
                                                                                        let q166 := Cash.Proof.node q49 q133
                                                                                        have q167 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q133 q49) (@Cash.Proof.aj ℝ q5 q131 q166)
                                                                                        have q168 := @Cash.Proof.aLeaf ℝ q5 q37 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                        let q169 := Cash.Proof.node q38 q81
                                                                                        have q170 := @Cash.Proof.left0 ℝ _ q60 q81 q155 q38 q169 q168 (@Cash.Proof.aj ℝ q5 q38 q81)
                                                                                        let q171 := Cash.Proof.node q47 q82
                                                                                        have q172 := Cash.Proof.left0 _ _ _ _ _ q170 (@Cash.Proof.aj ℝ q5 q169 q171)
                                                                                        let q173 := Cash.Proof.node q131 q166
                                                                                        let q174 := Cash.Proof.node q169 q171
                                                                                        have q175 := Cash.Proof.both _ _ _ _ _ _ _ q167 q172 (@Cash.Proof.aj ℝ q5 q173 q174)
                                                                                        have q177 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                        have q178 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q177
                                                                                        have q179 := Cash.Proof.normSub _ _ _ _ _ q108 q178 (@Cash.Proof.ajs ℝ _ _ _)
                                                                                        have q180 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q179 lo
                                                                                        have q181 := Cash.Proof.preR q14 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q109)
                                                                                        have q182 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ q34 q109 q15 q126 1 q181) (@Eq.refl Bool true)
                                                                                        have q183 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q109)
                                                                                        have q184 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q183 rfl
                                                                                        let q185 := Cash.Proof.leaf ⟨1, 0, 0⟩ q130
                                                                                        let q186 := Cash.Proof.leaf ⟨0, 1, 0⟩ q132
                                                                                        have q187 := Cash.Proof.mulR _ _ _ _ _ _ q182 q184 (@Cash.Proof.aj ℝ q5 q185 q186)
                                                                                        have q188 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q79) (@Eq.refl Bool true)
                                                                                        have q189 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q72) rfl
                                                                                        let q190 := Cash.Proof.leaf ⟨0, 1, 0⟩ q79
                                                                                        have q191 := Cash.Proof.mulR _ _ _ _ _ _ q188 q189 (@Cash.Proof.aj ℝ q5 q190 q106)
                                                                                        let q192 := Cash.Proof.node q190 q106
                                                                                        let q193 := Cash.Proof.node q185 q186
                                                                                        have q194 := Cash.Proof.mulL _ _ _ _ _ _ q191 q187 (@Cash.Proof.ajs ℝ q5 q192 q193)
                                                                                        have q196 := @Cash.Proof.cLeaf ℝ q5 q130 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                        have q197 := @Cash.Proof.cLeaf ℝ q5 q132 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                        have q198 := @Cash.Proof.left1 ℝ _ q49 q133 q186 Cash.Proof.z q49 q197 (@Cash.Proof.azr ℝ q5 q49)
                                                                                        have q199 := @Cash.Proof.both ℝ _ q131 q166 q185 q186 Cash.Proof.z q49 q49 q196 q198 (@Cash.Proof.azl ℝ q5 q49)
                                                                                        have q200 := @Cash.Proof.cLeaf ℝ q5 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                        have q201 := @Cash.Proof.left1 ℝ _ q38 q81 q190 Cash.Proof.z q38 q200 (@Cash.Proof.azr ℝ q5 q38)
                                                                                        have q202 := @Cash.Proof.cLeaf ℝ q5 q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                        have q203 := @Cash.Proof.left1 ℝ _ q47 q82 q106 Cash.Proof.z q47 q202 (@Cash.Proof.azr ℝ q5 q47)
                                                                                        have q204 := @Cash.Proof.both ℝ _ q169 q171 q190 q106 q38 q47 q50 q201 q203 (@Cash.Proof.aj ℝ q5 q38 q47)
                                                                                        have q205 := @Cash.Proof.both ℝ _ q173 q174 q193 q192 q49 q50 (Cash.Proof.node q49 q50) q199 q204 (@Cash.Proof.aj ℝ q5 q49 q50)
                                                                                        have q208 := fun (q1 : ¬2 ^ (k + 1) / q3 ≤ 2 * a) => have q77 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q76 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                                                          have q84 := (Cash.Proof.hmul _ _ _ _ _ q77 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q83 :);
                                                                                          have q136 := (Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q84 q120 q135 :);
                                                                                          have q137 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q84 q136 (@Cash.Proof.right1 ℝ _ _ _ _ _ _
                                                                                          (@Cash.Proof.both ℝ _ q81 q82 q60 q47 _ _ _ (@Cash.Proof.ajs ℝ _ q81 q60) (@Cash.Proof.ajs ℝ _ q82 q47) (@Cash.Proof.aj ℝ _ _ _))
                                                                                          (@Cash.Proof.aj ℝ _ _ _)) :); have q176 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q137 q165 q175 :);
                                                                                          have q195 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q180 q84 q194 :);
                                                                                          have q206 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q176 q195 q205 :);
                                                                                          have q207 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q64 q206 (@Cash.Proof.both ℝ _ _ _ q49 q50 _ _ _ (@Cash.Proof.both ℝ _ q55 q56 q40 q46 _ _ _
                                                                                          (@Cash.Proof.cLeaf ℝ _ q39 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q42 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _))
                                                                                          (@Cash.Proof.both ℝ _ q60 q61 q38 q47 _ _ _ (@Cash.Proof.cLeaf ℝ _ q37 _ _ (@Eq.refl Bool true)) q162 (@Cash.Proof.azl ℝ _ _))
                                                                                          (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q207 :)
                                                                                        exact Classical.byContradiction q208))
  · simp only [spinner,Bool.toNat_false,Bool.toNat_true,gain]
    push_cast
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff ep.ne']
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := p * 2 ^ (k + 1) + (1 - p) * 2 ^ (k + 0)
     let q4 := rexp (i / 2)
     let q5 := a * q4
     let q7 : ℝ := 2 ^ k
     let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q9 := Cash.Proof.pre q7 1 Cash.Proof.eps
     have q10 := @Cash.Proof.cLeaf ℝ q8 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q7) q10
     let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
     have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q11 (@Cash.Proof.azl ℝ q8 q12)
     have q15 := fun (q6 : q7 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q13 q6
     let q17 := Cash.Proof.pre q7⁻¹ 1 Cash.Proof.eps
     have q18 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q17)
     have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
     have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q7) (@Cash.Proof.normAtom ℝ q8 (q7⁻¹)) q19
     let q21 := Cash.Proof.pre q7 1 q17
     have q22 := @Cash.Proof.cLeaf ℝ q8 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) (Cash.Proof.normNeg _ _ _ q20 q22) (@Cash.Proof.aj ℝ _ _ _)
     have q25 := fun (q16 : q7 * q7⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q23 q16
     have q26 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 q7))
     have q30 := fun (q28 : @LT.lt ℝ _ 0 (2 ^ k)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q7 _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q7) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q8)
       (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q28
     have q32 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q8 2) q32
     have q34 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
     have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q33 q34
     have q37 := fun (q31 : @LE.le ℝ _ 2 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q35 q31
     have q38 := And.left (And.right (@Cash.Rules.powFacts ℝ q8 2 k))
     have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
     have q41 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q40
     have q42 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q44 := fun (q39 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.ge (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } Cash.Proof.eps)) => have q43 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q39 q41 q42 :);
       (Cash.Proof.hfalse q43 :)
     have q45 := @Cash.Proof.cLeaf ℝ q8 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q47 := fun (q27 : Cash.Proof.Holds Cash.Proof.Kind.eq q12) => have q46 := (Cash.Proof.hadd _ _ _ _ _ q27 (Or.resolve_right (Or.imp q30 q37 q38) q44) q45 :); (Cash.Proof.hfalse q46 :)
     have q48 := Or.resolve_left (Or.imp q15 q25 (And.right (And.right q26))) q47
     have q49 := @Cash.Proof.preR ℝ _ q4 q21 Cash.Proof.eps q21 1 (@Cash.Proof.epsR ℝ q8 q21)
     let q50 := Cash.Proof.pre q4 1 Cash.Proof.eps
     let q51 := Cash.Proof.pre q4 1 q21
     have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preR ℝ _ a q21 q50 q51 1 q49) (@Eq.refl Bool true)
     let q53 := Cash.Proof.pre a 1 q50
     have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q53) (@Eq.refl Bool true)
     let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ q53
     let q56 := Cash.Proof.pre a 1 q51
     let q57 := Cash.Proof.leaf ⟨0, 1, 0⟩ q56
     have q58 := Cash.Proof.mulL _ _ _ _ _ _ q54 q52 (@Cash.Proof.ajs ℝ q8 q55 q57)
     have q60 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q50)
     have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
     have q62 := @Cash.Proof.normMul ℝ _ a q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q50) q55 (@Cash.Proof.normAtom ℝ q8 a) (@Cash.Proof.normAtom ℝ q8 q4) q61
     have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ a q50 q17 _ 1 (@Cash.Proof.preL ℝ _ q4 _ q17 q17 1 (@Cash.Proof.epsL ℝ q8 q17))) rfl
     have q64 := Cash.Proof.normMul _ _ _ _ _ q62 (@Cash.Proof.normAtom ℝ q8 (q7⁻¹)) q63
     have q65 := Eq.trans (@Cash.Rules.div_rule ℝ q8 (a * q4) q7) q64
     have q66 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q67 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q8) q66
     have q68 := Cash.Proof.normSub _ _ _ _ _ q65 q67 (@Cash.Proof.ajs ℝ _ _ _)
     have q69 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q8 2)
     have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q9) rfl
     have q71 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q7) q69 q70
     have q72 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q8 q9) rfl
     have q73 := Cash.Proof.preR q7 _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q17)
     let q74 := Cash.Proof.pre q4 1 q17
     have q75 := @Cash.Proof.preL ℝ _ a q74 q9 q51 1 (Cash.Proof.preL q4 _ _ _ 1 q73)
     have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q75 rfl
     have q77 := Cash.Proof.mulL _ _ _ _ _ _ q72 q76 (@Cash.Proof.ajs ℝ _ _ _)
     have q78 := Cash.Proof.normMul _ _ _ _ _ q68 (Eq.trans (@Cash.Rules.powAdd ℝ q8 2 k 1) q71) q77
     have q79 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q80 := Cash.Proof.pre a 1 q74
     have q81 := @Cash.Proof.cLeaf ℝ q8 q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q82 := Cash.Proof.both _ _ _ _ _ _ _ q79 q81 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q83 := @Cash.Proof.aLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q84 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q80)
     have q85 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) (Cash.Proof.normNeg _ _ _ q68 q82) (Cash.Proof.right0 _ _ _ _ _ q83 q84)
     have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q9) rfl
     have q87 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q7) (@Cash.Proof.normPowZero ℝ q8 2) q86
     have q88 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q9) rfl
     have q89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q75 rfl
     have q90 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨2, 0, 0⟩ q9) q57
     have q91 := Cash.Proof.normMul _ _ _ _ _ q85 (Eq.trans (@Cash.Rules.powAdd ℝ q8 2 k 0) q87) (Cash.Proof.mulL _ _ _ _ _ _ q88 q89 q90)
     have q92 := @Cash.Proof.aLeaf ℝ q8 q56 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q93 := @Cash.Proof.cLeaf ℝ q8 q9 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q94 := Cash.Proof.leaf ⟨1, 0, 0⟩ q56
     have q95 := Cash.Proof.both _ _ _ _ _ _ _ q92 q93 (@Cash.Proof.azr ℝ q8 q94)
     have q96 := @Cash.Proof.cLeaf ℝ q8 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q97 := @Cash.Proof.normNeg ℝ _ q3 q94 q57 (Cash.Proof.normAdd _ _ _ _ _ q78 q91 q95) q96
     have q98 := Cash.Proof.normSub _ _ _ _ _ q62 q97 (@Cash.Proof.ajs ℝ q8 q55 q57)
     have q99 := fun (q59 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q5) => Cash.Proof.certify _ _ _ _ q98 q59
     have q101 := @Cash.Proof.cLeaf ℝ q8 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q102 := Cash.Proof.leaf ⟨0, 1, 0⟩ q53
     have q103 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q78 q91 q95) (@Cash.Proof.normNeg ℝ _ q5 q55 q102 q62 q101) (@Cash.Proof.aj ℝ q8 q94 q102)
     have q104 := fun (q100 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q3) => Cash.Proof.certify _ _ _ _ q103 q100
     let q106 := Cash.Proof.node q57 q55
     have q107 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q56) (@Eq.refl Bool true)
     have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q53) (@Eq.refl Bool true)
     have q109 := @Cash.Proof.mulL ℝ _ q57 q55 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q94 q102 (Cash.Proof.node q94 q102) q107 q108 (@Cash.Proof.aj ℝ q8 q94 q102)
     have q110 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q48 q58) q109
     have q111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q56) rfl
     have q112 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q53) rfl
     have q113 := @Cash.Proof.mulL ℝ _ q94 q102 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q57 q55 q106 q111 q112 (@Cash.Proof.aj ℝ q8 q57 q55)
     have q114 := @Cash.Proof.heqMul ℝ _ (Cash.Proof.node q94 q102) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q106 q110 q113
     have q115 := @Cash.Proof.cLeaf ℝ q8 q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q116 := Cash.Proof.both _ _ _ _ _ _ _ q115 q101 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q118 := fun (q105 : Cash.Proof.Holds Cash.Proof.Kind.gt q106) => have q117 := (Cash.Proof.hadd _ _ _ _ _ q105 (Cash.Proof.heqMul _ _ _ q114 q109) q116 :); (Cash.Proof.hfalse q117 :)
     have q121 := fun (q1 : ¬q3 = q5) => have q119 := (Or.resolve_left (Or.imp q99 q104 (Cash.Proof.neCases _ _ _ q1)) q118 :); have q120 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q48 q58) q119 q116 :);
       (Cash.Proof.hfalse q120 :)
     exact Classical.byContradiction q121)

variable {M L : ℝ} {t : Finset ℝ} {m : ℕ} {f : ℝ → ℝ}

def chooseStock (n : ℝ → Bool → ℕ) (x : ℝ → Bool) (i : ℝ) := n i (x i)

lemma interpolation (g : Gaps L t) (h : Amount M t m f) :
    ∃ (n : ℝ → Bool → ℕ) (p : ℝ → Prob Bool),
    (∀ i ∈ insert 0 t, (p i).avg (fun b => gain i (n i b)) = f i) ∧
    (∀ i ∉ t, ∀ b, n i b = m) ∧
    ∀ x : ℝ → Bool,
      Stock (2*M) t (chooseStock n x) ∧
      energyFee t (amp (chooseStock n x)) ≤ 4 * energyFee t f := by
  have sel (i : ℝ) :
      ∃ (n : Bool → ℕ) (p : Prob Bool),
        (i ∈ insert 0 t → p.avg (fun b => gain i (n b)) = f i) ∧
        (i ∉ t → ∀ b, n b = m) ∧
        (i ∈ t → ∀ b, Dyad i (n b)) ∧
        (i ∈ insert 0 t → ∀ b, gain i (n b) ≤ 2 * f i) := by
    by_cases hi : i ∈ t
    · obtain ⟨n,p,h1,h2,h3⟩ := interpolate_one (g.pos i hi) (h.high i hi)
      exact ⟨n,p,fun _ => h3,fun k => (k hi).elim,fun _ => h1,fun _ => h2⟩

    · refine ⟨fun _ => m, spinner 0 ⟨le_rfl,zero_le_one⟩,?_,fun _ _ => rfl,
        fun k => (hi k).elim,?_⟩
      · intro i0
        rw [(Finset.mem_insert.mp i0).resolve_right hi]
        simp [gain,h.low]
      · intro i0 b
        rw [(Finset.mem_insert.mp i0).resolve_right hi,h.low,gain,zero_div,exp_zero,div_one]
        (set_option backward.isDefEq.respectTransparency false in
         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
         let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
         have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
         let q5 : ℝ := Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps
         have q6 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
         have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast m)) q4 q6
         have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (@Cash.Rules.natNonneg ℝ q3 m)
         have q9 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q5) rfl
         have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 (Nat.cast m)) q9
         have q11 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
         have q12 := @Cash.Proof.aLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
         have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast m)) (Cash.Proof.normNeg _ _ _ q10 q11) q12
         have q15 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q17 := fun (q1 : @Not (@LE.le ℝ _ (Nat.cast m) (2 * Nat.cast m))) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (Cash.Proof.negLE _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q8 q14 q15) :)
         exact Classical.byContradiction q17)
  choose n p avg low high small using sel
  refine ⟨n,p,avg,low,?_⟩
  intro x
  have fb (i) (hi : i ∈ insert 0 t) : amp (chooseStock n x) i ≤ 2 * f i := small i hi _
  refine ⟨⟨?_, fun i hi => high i hi _, ?_⟩, ?_⟩
  · rw [chooseStock,low 0 g.no]; exact h.pos
  · apply le_trans _ (mul_le_mul_of_nonneg_left h.total zero_le_two)
    (suffices q0 : ∀ i ∈ insert 0 t, amp (chooseStock n x) i ≤ 2 * f i from (by
        set_option backward.isDefEq.respectTransparency false in
        let q1 := insert 0 t
        have q2 := @Sums.self ℝ instField ℝ (Finset.sum q1) (sumSummator q1) (fun i => amp (chooseStock n x) i) True.intro
        have q3 := @Sums.self ℝ instField ℝ (Finset.sum q1) (sumSummator q1) (fun i => f i) True.intro
        have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        exact @Sums.along _ _ _ _ _ LE.le false (sumLe q1) _ _ _ _ q2 (Sums.mul_left _ 2 q3) True.intro q0))
    exact fb
  · unfold energyFee
    (suffices q0 : ∀ (i : ℝ), (i ∈ t) → @LE.le ℝ _ (amp (chooseStock n x) i ^ 2 * i) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) 4 (f i ^ 2 * i)) from (by
        set_option backward.isDefEq.respectTransparency false in
        exact @Sums.along _ _ _ _ _ LE.le false (sumLe t) _ _ _ _ (@Sums.self ℝ _ ℝ _ _ _ True.intro) (@Sums.mul_left ℝ _ ℝ _ _ _ _ _ (@Sums.self ℝ _ ℝ _ _ _ True.intro)) True.intro q0))
    intro i hi
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := amp (chooseStock n x) i
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q5 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
       (amp_nn (chooseStock n x) i)
     have q6 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (f i) 1 Cash.Proof.eps)
     have q7 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q6 rfl
     have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 (f i)) q7
     let q9 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q10 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q10
     have q12 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (f i) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
     have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q8 q11 q12) (fb _ (@Finset.mem_insert_of_mem _ _ _ _ 0 hi))
     have q14 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
     have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q14 rfl
     have q16 := Cash.Proof.preR (f i) _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q9)
     have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q16 rfl
     let q18 := Cash.Proof.pre q2 2 Cash.Proof.eps
     let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
     let q20 := Cash.Proof.pre (f i) 1 q9
     have q21 := @Cash.Proof.aj ℝ q4 q19 (Cash.Proof.leaf ⟨2, 0, 0⟩ q20)
     have q22 := Cash.Proof.hmul _ _ _ _ _ q5 q13 (Cash.Proof.mulR _ _ _ _ _ _ q15 q17 q21)
     have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q18) rfl
     have q24 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q20) (@Eq.refl Bool true)
     let q25 := Cash.Proof.leaf ⟨0, 2, 0⟩ q18
     have q26 := @Cash.Proof.aj ℝ q4 q25 (Cash.Proof.leaf ⟨4, 0, 0⟩ q20)
     have q27 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q22 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q23 q24 q26)
     have q28 := Cash.Proof.preL (f i) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q9)
     have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q28 rfl
     have q30 := Cash.Proof.preB (f i) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
     have q31 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) q30 rfl
     let q32 := Cash.Proof.leaf ⟨0, 2, 0⟩ q20
     let q33 := Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (f i) 2 Cash.Proof.eps)
     have q34 := Cash.Proof.mulR _ _ _ _ _ _ q29 q31 (@Cash.Proof.ajs ℝ q4 q32 q33)
     have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q16 rfl
     let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
     have q38 := Cash.Proof.mulR _ _ _ _ _ _ q35 q36 (@Cash.Proof.aj ℝ q4 q37 q32)
     have q39 := @Cash.Proof.aLeaf ℝ q4 q20 (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) rfl
     have q40 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q37 q33) (Cash.Proof.leaf ⟨0, 4, 0⟩ q20)
     have q41 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q37 q33) q39 q40
     have q42 := Cash.Proof.hsq _ _ (Cash.Proof.mulL _ _ _ _ _ _ q38 q34 q41)
     have q43 := @Cash.Proof.cLeaf ℝ q4 q20 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q44 := @Cash.Proof.aLeaf ℝ q4 q18 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q45 := Cash.Proof.node q19 q33
     have q46 := @Cash.Proof.right0 ℝ _ q37 q33 q25 q19 q45 q44 (@Cash.Proof.aj ℝ q4 q19 q33)
     have q47 := Cash.Proof.both _ _ _ _ _ _ _ q46 q43 (@Cash.Proof.azr ℝ q4 q45)
     have q48 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q27 q42 q47
     have q49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q50 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps))
     have q51 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 i) q49 q50
     have q52 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q51 (Gaps.pos g _ hi)
     have q53 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre i 1 Cash.Proof.eps)
     have q54 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (Cash.Proof.preL (f i) _ _ _ 2 q53) rfl
     have q55 := Cash.Proof.preR i _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q18)
     have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q55 rfl
     let q57 := Cash.Proof.pre i 1 q18
     let q58 := Cash.Proof.pre (f i) 2 (Cash.Proof.pre i 1 Cash.Proof.eps)
     have q59 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q57) (Cash.Proof.leaf ⟨4, 0, 0⟩ q58)
     have q60 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q48 q52 (Cash.Proof.mulL _ _ _ _ _ _ q56 q54 q59)
     have q61 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q58) rfl
     have q62 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q4 (f i))
     have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
     have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (f i) _ _ _ 2 q53) rfl
     have q65 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q62 q63) (@Cash.Proof.normAtom ℝ q4 i) q64
     have q66 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 4) q65 q61
     have q67 := @Cash.Proof.cLeaf ℝ q4 q58 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q55 rfl
     have q69 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ q2 _ (@Cash.Proof.normAtom ℝ q4 q2)) q35
     have q70 := Cash.Proof.normMul _ _ _ _ _ q69 (@Cash.Proof.normAtom ℝ q4 i) q68
     have q71 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q57) (Cash.Proof.leaf ⟨0, 4, 0⟩ q58)
     have q72 := Cash.Proof.normSub _ _ _ _ _ q70 (Cash.Proof.normNeg _ _ _ q66 q67) q71
     have q75 := fun (q1 : ¬q2 ^ 2 * i ≤ 4 * (f i ^ 2 * i)) => have q73 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q72 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q74 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q60 q73
       (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q67 (@Cash.Proof.cLeaf ℝ _ q57 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q74 :)
     exact Classical.byContradiction q75)

variable {n : ℝ → Bool → ℕ}

lemma uniform_stock (low : ∀ i ∉ t, ∀ b, n i b = m)
    (P : (ℝ → ℕ) → ℝ → Prop)
    (h : ∀ x : ℝ → Bool, ∀ᶠ w in atTop, P (chooseStock n x) w) :
    ∀ᶠ w in atTop, ∀ x : ℝ → Bool, P (chooseStock n x) w := by
  let extd (b : t → Bool) (i : ℝ) := if hi : i ∈ t then b ⟨i,hi⟩ else false
  have all : ∀ᶠ w in atTop, ∀ b, P (chooseStock n (extd b)) w :=
    eventually_all.mpr fun b => h _
  filter_upwards [all] with w a x
  have eq : chooseStock n x = chooseStock n (extd (fun i => x i)) := by
    funext i
    by_cases hi : i ∈ t
    · simp [chooseStock,extd,hi]
    · simp [chooseStock,low i hi]
  rw [eq]
  exact a (fun i => x i)

lemma pay_interp {p : ℝ → Prob Bool} (avg : ∀ i ∈ insert 0 t, (p i).avg (fun b => gain i (n i b)) = f i)
    (r : ℝ → ℝ → ℝ) (c : ℝ)
    (h : ∀ x : ℝ → Bool, c ≤ payPairs t (amp (chooseStock n x)) r) :
    c ≤ payPairs t f r := by
  refine (mix_pairs _ p (fun i j b d => gain i (n i b) * gain j (n j d) * r i j) h).trans_eq ?_
  unfold payPairs
  (suffices q0 : ∀ i ∈ pairs (insert 0 t), ((p i.1).avg fun a => (p i.2).avg fun d => gain i.1 (n i.1 a) * gain i.2 (n i.2 d) * r i.1 i.2) = f i.1 * f i.2 * r i.1 i.2 from (by
      set_option backward.isDefEq.respectTransparency false in
      exact @Sums.along _ _ _ _ _ Eq false (sumEq (pairs (insert 0 t))) _ _ _ _ (@Sums.self ℝ _ _ _ _ _ True.intro) (@Sums.self ℝ _ _ _ _ _ True.intro) True.intro q0))
  rintro ⟨i,j⟩ hp
  obtain ⟨hi,hj,_⟩ := mem_pairs.mp hp
  simp only [← Prob.avg_mul, ← Prob.mul_avg, avg i hi, avg j hj]

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
  {S : Scene}

/-- Two-color spectral inequality. -/
def Fade (P : Setup F S) (ι : K →+* F) :=
  ∀ D M η : ℝ, 10 ≤ D → 0 ≤ M → 0 < η →
    ∃ C L : ℝ, 0 ≤ C ∧ 1 ≤ L ∧
    ∀ {t m f}, Gaps L t → ReadyRH K t → Amount M t m f →
      ∀ᶠ w in atTop, Tested P ι D C η t m f w

variable {P : Setup F S} {ι : K →+* F}

theorem fade [IsGalois ℚ K] [Laws P] [Harvest P] [Rebates P] [Spectrum.WAPI]
    (h : Coarse P ι) : Fade P ι := by
  intro D M η hd hm he
  obtain ⟨C,L,hc,hl,H⟩ := ideal_master h D (2*M) η hd (by (set_option backward.isDefEq.respectTransparency false in
                                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                           let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                           have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                           let q5 := Cash.Proof.pre M 1 Cash.Proof.eps
                                                           have q6 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                                           have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 M) q4 q6
                                                           have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 hm
                                                           have q9 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q5) rfl
                                                           have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 M) q9
                                                           have q11 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                           have q12 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ q5)
                                                           have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q10 q11) q12
                                                           have q15 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                                                           have q17 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q19 := fun (q1 : ¬0 ≤ 2 * M) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (Cash.Proof.negLE _ _ _ q1) :); have q16 := (Cash.Proof.hmul _ _ _ _ _ q14
                                                             (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q15 :); have q18 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q16 q17 :); (Cash.Proof.hfalse q18 :)
                                                           exact Classical.byContradiction q19)) he
  refine ⟨4*C,L,by (set_option backward.isDefEq.respectTransparency false in
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                    let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                    have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                    let q5 := Cash.Proof.pre C 1 Cash.Proof.eps
                    have q6 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                    have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 C) q4 q6
                    have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 hc
                    have q9 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q5) rfl
                    have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 4) (@Cash.Proof.normAtom ℝ q3 C) q9
                    have q11 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                    have q12 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 4, 0⟩ q5)
                    have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q10 q11) q12
                    have q15 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                    have q17 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q19 := fun (q1 : ¬0 ≤ 4 * C) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (Cash.Proof.negLE _ _ _ q1) :); have q16 := (Cash.Proof.hmul _ _ _ _ _ q14 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 3⟩) rfl) q15 :);
                      have q18 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q16 q17 :); (Cash.Proof.hfalse q18 :)
                    exact Classical.byContradiction q19),hl,?_⟩
  intro t m f g r a
  obtain ⟨n,p,avg,low,s⟩ := interpolation g a
  filter_upwards [uniform_stock low (fun k => Tested P ι D C η t (k 0) (amp k))
    (fun x => H g r (s x).1)] with w hs A shelf z cube tag b hue
  rw [add_right_comm,← neg_le_iff_add_nonneg']
  apply pay_interp avg
  intro x
  specialize hs x
  rw [show chooseStock n x 0 = m from low 0 g.no _] at hs
  specialize hs A shelf z cube tag b hue
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 _ _ _ _ _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q3 := dev w z
   let q4 := payPairs t (amp (chooseStock n x)) (ideal K A b)
   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q7 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps))
   have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 C) q6 q7
   have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 hc
   have q10 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q10
   let q12 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q13 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q11 q13
   have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 (@dev_ge _ _ _ qi4 _ qi2 S P w z)
   have q16 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)
   have q17 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) q15 (Cash.Proof.right0 _ _ _ _ _ q10 q16)
   have q18 := Cash.Proof.preL C _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q12)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
   have q20 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q9 q17 q19
   let q21 := Cash.Proof.pre (energyFee t f) 1 Cash.Proof.eps
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q21) rfl
   have q23 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 4) (@Cash.Proof.normAtom ℝ q5 (energyFee t f)) q22
   have q24 := @Cash.Proof.normAtom ℝ q5 (energyFee t (amp (chooseStock n x)))
   let q25 := Cash.Proof.pre (energyFee t (amp (chooseStock n x))) 1 Cash.Proof.eps
   have q26 := @Cash.Proof.cLeaf ℝ q5 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q27 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨4, 0, 0⟩ q21) (Cash.Proof.leaf ⟨0, 1, 0⟩ q25)
   have q28 := Cash.Proof.normSub _ _ _ _ _ q23 (Cash.Proof.normNeg _ _ _ q24 q26) q27
   have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 (And.right (s x))
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q21) rfl
   have q31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q5 q25) (@Eq.refl Bool true)
   have q32 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q21) (Cash.Proof.leaf ⟨0, 1, 3⟩ q25)
   have q33 := Cash.Proof.hmul _ _ _ _ _ q29 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q30 q31 q32)
   have q34 := @Cash.Proof.preL ℝ _ q3 Cash.Proof.eps q25 q25 1 (@Cash.Proof.epsL ℝ q5 q25)
   let q35 := Cash.Proof.pre q3 1 q25
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.preL ℝ _ C q12 q25 q35 1 q34) (@Eq.refl Bool true)
   have q37 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q21)
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q37) (@Eq.refl Bool true)
   let q39 := Cash.Proof.pre C 1 (Cash.Proof.pre q3 1 q21)
   let q40 := Cash.Proof.pre C 1 q35
   have q41 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) (Cash.Proof.leaf ⟨0, 1, 3⟩ q40)
   have q42 := Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q20 q33 (Cash.Proof.mulR _ _ _ _ _ _ q38 q36 q41)
   have q43 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Batch.excess z A m) 1 Cash.Proof.eps)
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 q43) rfl
   have q45 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (d K)) (@Cash.Proof.normAtom ℝ q5 (Batch.excess z A m)) q44
   have q46 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre C 1 Cash.Proof.eps)
   have q47 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q46 rfl
   have q48 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 4) (@Cash.Proof.normAtom ℝ q5 C) q47
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q18 rfl
   have q50 := Cash.Proof.normMul _ _ _ _ _ q48 (@Cash.Proof.normAtom ℝ q5 q3) q49
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q37) rfl
   have q52 := @Cash.Proof.normMul ℝ _ (4 * C * q3) (energyFee t f) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre C 1 q12)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q21) (Cash.Proof.leaf ⟨4, 0, 0⟩ q39) q50 (@Cash.Proof.normAtom ℝ q5 (energyFee t f)) q51
   have q53 := Cash.Proof.normAdd _ _ _ _ _ q45 q52 (@Cash.Proof.ajs ℝ _ _ _)
   have q54 := Cash.Proof.normAdd _ _ _ _ _ q53 (@Cash.Proof.normAtom ℝ q5 η) (@Cash.Proof.aj ℝ _ _ _)
   let q55 := Cash.Proof.pre η 1 Cash.Proof.eps
   have q56 := @Cash.Proof.cLeaf ℝ q5 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q57 := @Cash.Proof.cLeaf ℝ q5 q39 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   let q58 := Cash.Proof.pre (d K) 1 (Cash.Proof.pre (Batch.excess z A m) 1 Cash.Proof.eps)
   have q59 := @Cash.Proof.cLeaf ℝ q5 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := Cash.Proof.both _ _ _ _ _ _ _ q57 q59 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q61 := Cash.Proof.both _ _ _ _ _ _ _ q60 q56 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   let q62 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q63 := @Cash.Proof.cLeaf ℝ q5 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q64 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q63
   let q65 := Cash.Proof.leaf ⟨0, 1, 0⟩ q62
   have q66 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q55) q65
   have q67 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ q39) (Cash.Proof.leaf ⟨0, 1, 0⟩ q58)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q55) q65)
   have q68 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q54 q61) q64 (Cash.Proof.left1 _ _ _ _ _ q66 q67)
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q39) (@Eq.refl Bool true)
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q5 q58) (@Eq.refl Bool true)
   let q72 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
   let q73 := Cash.Proof.leaf ⟨0, 1, 3⟩ q58
   have q74 := Cash.Proof.mulL _ _ _ _ _ _ q70 q71 (@Cash.Proof.aj ℝ q5 q72 q73)
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q5 q55) rfl
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q5 q62) (@Eq.refl Bool true)
   let q77 := Cash.Proof.leaf ⟨0, 1, 3⟩ q55
   let q78 := Cash.Proof.leaf ⟨0, 1, 3⟩ q62
   have q79 := Cash.Proof.mulL _ _ _ _ _ _ q75 q76 (@Cash.Proof.aj ℝ q5 q77 q78)
   have q80 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q72 q73) (Cash.Proof.node q77 q78)
   have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ C q12 q25 q35 1 q34) rfl
   have q83 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 C) (@Cash.Proof.normAtom ℝ q5 q3) q19
   let q84 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
   let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
   have q86 := Cash.Proof.normAdd _ _ _ _ _ q45 (Cash.Proof.normMul _ _ _ _ _ q83 q24 q82) (@Cash.Proof.aj ℝ q5 q84 q85)
   let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q62
   have q88 := @Cash.Proof.aj ℝ q5 q84 (Cash.Proof.node q85 q87)
   have q89 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q85 q87) q88
   have q90 := Cash.Proof.normAdd _ _ _ _ _ q86 (@Cash.Proof.normAtom ℝ q5 q4) q89
   have q91 := Cash.Proof.normAdd _ _ _ _ _ q90 (@Cash.Proof.normAtom ℝ q5 η) (@Cash.Proof.left1 ℝ _ q84 _ _ _ _ (@Cash.Proof.left0 ℝ _ q85 q87 _ _ _ (@Cash.Proof.aj ℝ _ q85 _) (@Cash.Proof.aj ℝ _ _ q87)) (@Cash.Proof.aj ℝ _ q84 _))
   have q92 := Cash.Proof.normSub _ _ _ _ _ q91 q6 (@Cash.Proof.azr ℝ _ _)
   have q93 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q92 hs
   have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q58) rfl
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q62) rfl
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q40) (@Eq.refl Bool true)
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q55) rfl
   let q98 := Cash.Proof.leaf ⟨1, 0, 3⟩ q40
   let q99 := Cash.Proof.leaf ⟨1, 0, 3⟩ q55
   have q100 := Cash.Proof.mulL _ _ _ _ _ _ q96 q97 (@Cash.Proof.aj ℝ q5 q98 q99)
   let q101 := Cash.Proof.node q98 q99
   let q102 := Cash.Proof.leaf ⟨1, 0, 3⟩ q62
   have q103 := Cash.Proof.mulL _ _ _ _ _ _ q100 q95 (@Cash.Proof.aj ℝ q5 q101 q102)
   let q104 := Cash.Proof.leaf ⟨1, 0, 3⟩ q58
   have q105 := @Cash.Proof.aj ℝ q5 q104 (Cash.Proof.node q101 q102)
   have q106 := Cash.Proof.hmul _ _ _ _ _ q93 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q94 q103 q105)
   have q107 := @Cash.Proof.cLeaf ℝ q5 q58 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
   have q108 := @Cash.Proof.left1 ℝ _ q72 q73 q104 Cash.Proof.z q72 q107 (@Cash.Proof.azr ℝ q5 q72)
   have q109 := @Cash.Proof.cLeaf ℝ q5 q55 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
   have q110 := @Cash.Proof.right1 ℝ _ q98 q99 q77 Cash.Proof.z q98 q109 (@Cash.Proof.azr ℝ q5 q98)
   have q111 := @Cash.Proof.cLeaf ℝ q5 q62 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
   have q112 := @Cash.Proof.both ℝ _ q77 q78 q101 q102 q98 Cash.Proof.z q98 q110 q111 (@Cash.Proof.azr ℝ q5 q98)
   have q113 := @Cash.Proof.both ℝ _ (Cash.Proof.node q72 q73) (Cash.Proof.node q77 q78) q104 (Cash.Proof.node q101 q102) q72 q98 (Cash.Proof.node q72 q98) q108 q112 (@Cash.Proof.aj ℝ q5 q72 q98)
   have q116 := fun (q1 : ¬-(d K * Batch.excess z A m + 4 * C * q3 * energyFee t f + η) ≤ q4) => have q69 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q68 (@Cash.Proof.negLE ℝ _ _ q4 q1) :); have q81 := (Cash.Proof.hmul _ _ _ _ _ q69
     (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q74 q79 q80) :); have q114 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q81 q106 q113 :);
     have q115 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q42 q114 (@Cash.Proof.both ℝ _ _ _ q72 q98 _ _ _ (@Cash.Proof.cLeaf ℝ _ q39 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q40 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q115 :)
   exact Classical.byContradiction q116)

end OAI.NumberTheory.RankCircuits.DES
