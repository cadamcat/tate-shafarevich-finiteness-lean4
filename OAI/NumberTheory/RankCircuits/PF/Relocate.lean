-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.PF.Cool

/-!
# Relocation inside charts

In nonarchimedean states we can insert a whole metric interval to
realize bounded core sites, very close to their hidden names if present.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]


open OAI.NumberTheory.ExtendedRiemannHypothesis WireGeometry Set
open scoped Classical

variable [Price.Geometry]

section
variable {D : Type} {W : Finset D → ℝ} {v : AbsoluteValue K ℝ} (p : Price W v)

def OnLine (a b z : D) (x : ℝ) : Prop := p.d a z = x ∧ p.d z b = p.d a b - x

lemma line_bound {a b z y : D} {x r s : ℝ}
    (hl : 0 < p.d a b) (hz : OnLine p a b z x)
    (ha : p.d a y ≤ r) (hb : p.d y b ≤ s) :
    p.d z y ^ 2 ≤
      (1-x/p.d a b)*(r^2-x^2) + (x/p.d a b)*(s^2 - (p.d a b-x)^2) := by
  let t := x/p.d a b
  have ht : t ∈ Icc 0 1 := by
    constructor <;> (first
                     | (set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1 _
                        let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                        have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                          (@Cash.Proof.azr ℝ _ _)) (@Price.d_nonneg D K qi1 v W p a z)
                        have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Price.d p a z) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Price.d p a z)) q4
                        have q6 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Price.d p a z) 1 Cash.Proof.eps))
                        have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q5 q6
                        have q8 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q7 (And.left hz)
                        have q9 := Cash.Proof.hadd _ _ _ _ _ q3 q8 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q4 (@Cash.Proof.azr ℝ _ _))
                        let q11 := Price.d p a b
                        have q13 := fun (q10 : 0 < q11⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                          (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q10
                        have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre q11 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 q11) q15
                        have q17 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q11 1 Cash.Proof.eps))
                        have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q16 q17
                        have q20 := fun (q14 : q11 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 q14
                        have q21 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 q11))
                        have q23 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q11 _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q11) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ _ _))
                          (@Cash.Proof.azr ℝ _ _)) hl
                        have q24 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre q11 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q26 := fun (q22 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q11 1 Cash.Proof.eps))) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q22 q23 q24)
                        have q27 := Or.resolve_right (Or.imp q13 q20 (And.left q21)) q26
                        have q28 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre q11⁻¹ 1 Cash.Proof.eps)
                        have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL x _ _ _ 1 q28) rfl
                        have q30 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q9 q27 q29
                        have q31 := Eq.trans (@Cash.Rules.div_rule ℝ q2 x q11) (@Cash.Proof.normMul ℝ _ x _ _ _ _ (@Cash.Proof.normAtom ℝ q2 x) (@Cash.Proof.normAtom ℝ _ _) q29)
                        have q32 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 (Cash.Proof.pre q11⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q31 q32) (@Cash.Proof.azl ℝ _ _)
                        have q36 := fun (q1 : ¬0 ≤ t) => have q34 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q33 (Cash.Proof.negLE _ _ _ q1) :); have q35 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q30 q34 q32 :);
                          (Cash.Proof.hfalse q35 :)
                        exact Classical.byContradiction q36)
                     | (set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1 _
                        let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                        have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                          (@Cash.Proof.azr ℝ _ _)) (@Price.d_nonneg D K qi1 v W p z b)
                        let q4 := Price.d p a b
                        have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q5
                        have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q4) q6 (@Cash.Proof.aj ℝ _ _ _)
                        let q8 := Cash.Proof.pre (Price.d p z b) 1 Cash.Proof.eps
                        have q9 := @Cash.Proof.cLeaf ℝ q2 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Price.d p z b)) q9
                        have q11 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                        let q12 := Cash.Proof.pre q4 1 Cash.Proof.eps
                        have q13 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8))
                        have q14 := Cash.Proof.normSub _ _ _ _ _ q7 q10 (Cash.Proof.left1 _ _ _ _ _ q11 q13)
                        have q15 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q14 (And.right hz)
                        have q16 := Cash.Proof.hadd _ _ _ _ _ q3 q15 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q9 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                        let q18 := q4⁻¹
                        have q20 := fun (q17 : 0 < q18) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q18 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q18) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                          (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q17
                        have q22 := @Cash.Proof.cLeaf ℝ q2 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 q4) q22
                        let q24 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                        have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q23 (@Cash.Proof.azl ℝ q2 q24)
                        have q27 := fun (q21 : q4 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 q21
                        have q28 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 q4))
                        have q30 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ _ _))
                          (@Cash.Proof.azr ℝ _ _)) hl
                        have q31 := @Cash.Proof.cLeaf ℝ q2 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q33 := fun (q29 : Cash.Proof.Holds Cash.Proof.Kind.ge q24) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q29 q30 q31)
                        have q34 := Or.resolve_right (Or.imp q20 q27 (And.left q28)) q33
                        let q35 := Cash.Proof.pre q18 1 Cash.Proof.eps
                        have q36 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q35)
                        have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                        have q38 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q35)
                        have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q38 rfl
                        let q40 := Cash.Proof.pre q4 1 q35
                        have q41 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q40) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 q35))
                        have q42 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q16 q34 (Cash.Proof.mulL _ _ _ _ _ _ q37 q39 q41)
                        have q45 := fun (q43 : q4 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q25 q43
                        have q47 := @Cash.Proof.cLeaf ℝ q2 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q48 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q4) (@Cash.Proof.normAtom ℝ q2 q18) q37
                        have q49 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
                        have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q48 q47) q49
                        have q52 := fun (q46 : q4 * q18 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q50 q46
                        have q55 := fun (q53 : Cash.Proof.Holds Cash.Proof.Kind.eq q24) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q24 _ _ q53 q30 q31)
                        have q56 := Or.resolve_left (Or.imp q45 q52 (And.right (And.right q28))) q55
                        have q57 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q58 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q57
                        have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
                        have q60 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 x) (@Cash.Proof.normAtom ℝ q2 q18) q59
                        have q61 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 q35)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                        have q62 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 x q4) q60) q58 q61
                        have q66 := fun (q1 : ¬t ≤ 1) => have q63 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q62 (Cash.Proof.negLE _ _ _ q1) :); have q64 := (Cash.Proof.hadd _ _ _ _ _ q56 q63 (@Cash.Proof.right0 ℝ _ _ _ _ _ _
                          (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q57 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q65 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q42 q64 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q47
                          (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q65 :)
                        exact Classical.byContradiction q66))
  have bet : Between p.d a b z t := by constructor <;> (first
                                                        | (set_option backward.isDefEq.respectTransparency false in
                                                           rename_i qi1 _
                                                           let q2 := Price.d p a b
                                                           let q3 := t * q2
                                                           let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                           let q6 := q2⁻¹
                                                           let q7 := Cash.Proof.pre q6 1 Cash.Proof.eps
                                                           have q8 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q7)
                                                           have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                                                           have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 x) (@Cash.Proof.normAtom ℝ q5 q6) q9
                                                           have q11 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q7)
                                                           have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL x _ _ _ 1 q11) (@Eq.refl Bool true)
                                                           have q13 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 x q2) q10) (@Cash.Proof.normAtom ℝ q5 q2) q12
                                                           let q14 := Cash.Proof.pre (Price.d p a z) 1 Cash.Proof.eps
                                                           have q15 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Price.d p a z)) q15
                                                           let q17 := Cash.Proof.pre q2 1 q7
                                                           let q18 := Cash.Proof.pre x 1 q17
                                                           let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
                                                           let q20 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
                                                           have q21 := Cash.Proof.normSub _ _ _ _ _ q13 q16 (@Cash.Proof.aj ℝ q5 q19 q20)
                                                           have q22 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt (Price.d p a z) q3) => Cash.Proof.certify _ _ _ _ q21 q4
                                                           have q24 := @Cash.Proof.cLeaf ℝ q5 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           let q25 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
                                                           have q26 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q14) q25
                                                           have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Price.d p a z)) (@Cash.Proof.normNeg ℝ _ q3 q19 q25 q13 q24) q26
                                                           have q28 := fun (q23 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 (Price.d p a z)) => Cash.Proof.certify _ _ _ _ q27 q23
                                                           let q30 := Cash.Proof.node q19 q20
                                                           let q32 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                           have q33 := @Cash.Proof.cLeaf ℝ q5 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q33
                                                           have q35 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q32)
                                                           have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q34 q35
                                                           have q38 := fun (q31 : q2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q36 q31
                                                           have q40 := @Cash.Proof.cLeaf ℝ q5 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q41 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q7)
                                                           have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
                                                           have q43 := @Cash.Proof.normMul ℝ _ q2 q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q32) (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (@Cash.Proof.normAtom ℝ q5 q2)
                                                             (@Cash.Proof.normAtom ℝ q5 q6) q42
                                                           have q44 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q43 q40) (@Cash.Proof.aj ℝ _ _ _)
                                                           have q46 := fun (q39 : q2 * q6 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q44 q39
                                                           have q47 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q2))
                                                           have q49 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q5)
                                                             (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) hl
                                                           have q50 := @Cash.Proof.cLeaf ℝ q5 q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           have q52 := fun (q48 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q32)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q48 q49 q50)
                                                           have q53 := Or.resolve_left (Or.imp q38 q46 (And.right (And.right q47))) q52
                                                           let q54 := Cash.Proof.pre x 1 Cash.Proof.eps
                                                           have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q54) rfl
                                                           have q56 := @Cash.Proof.preR ℝ _ x q17 Cash.Proof.eps q17 1 (@Cash.Proof.epsR ℝ q5 q17)
                                                           have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q56 (@Eq.refl Bool true)
                                                           let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q54
                                                           have q59 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q17) q58 q58 q25 (Cash.Proof.node q58 q25) q55 q57
                                                             (@Cash.Proof.aj ℝ q5 q58 q25)
                                                           have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q54) rfl
                                                           have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q18) (@Eq.refl Bool true)
                                                           let q62 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
                                                           have q63 := @Cash.Proof.mulL ℝ _ q58 q25 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q62 q19 (Cash.Proof.node q62 q19) q60 q61 (@Cash.Proof.aj ℝ q5 q62 q19)
                                                           have q64 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q53 q59) q63
                                                           have q65 := @Cash.Proof.cLeaf ℝ q5 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q66 := @Cash.Proof.both ℝ _ q58 q20 q62 q19 Cash.Proof.z q30 q30 q65 (@Cash.Proof.ajs ℝ q5 q20 q19) (@Cash.Proof.azl ℝ q5 q30)
                                                           have q67 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ x _ q58 q20 _ (@Cash.Proof.normAtom ℝ q5 x) q16 (@Cash.Proof.aj ℝ _ q58 q20)) (And.left hz)
                                                           have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q18) rfl
                                                           have q69 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q14) rfl
                                                           have q70 := @Cash.Proof.aj ℝ q5 q25 (Cash.Proof.leaf ⟨1, 0, 0⟩ q14)
                                                           have q71 := Cash.Proof.heqMul _ _ _ (Cash.Proof.hadd _ _ _ _ _ q67 q64 q66) (Cash.Proof.mulL _ _ _ _ _ _ q68 q69 q70)
                                                           have q73 := fun (q29 : Cash.Proof.Holds Cash.Proof.Kind.gt q30) => have q72 := (Cash.Proof.hadd _ _ _ _ _ q29 q71 (@Cash.Proof.both ℝ _ q19 q20 q25 _ _ _ _ q24
                                                             (@Cash.Proof.cLeaf ℝ _ q14 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q72 :)
                                                           have q76 := fun (q1 : ¬Price.d p a z = q3) => have q74 := (Or.resolve_left (Or.imp q22 q28 (Cash.Proof.neCases _ _ _ q1)) q73 :);
                                                             have q75 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q74 (Cash.Proof.hadd _ _ _ _ _ q67 q64 q66) (@Cash.Proof.both ℝ _ q25 _ q19 q20 _ _ _ (@Cash.Proof.cLeaf ℝ _ q18 _ _
                                                             (@Eq.refl Bool true)) q15 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q75 :)
                                                           exact Classical.byContradiction q76)
                                                        | (set_option backward.isDefEq.respectTransparency false in
                                                           rename_i qi1 _
                                                           let q2 := Price.d p a b
                                                           let q3 := (1 - t) * q2
                                                           let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                           let q6 := q2⁻¹
                                                           let q7 := Cash.Proof.pre q6 1 Cash.Proof.eps
                                                           have q8 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q7)
                                                           have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                                                           have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 x) (@Cash.Proof.normAtom ℝ q5 q6) q9
                                                           have q11 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre x 1 q7) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q12 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 x q2) q10) q11
                                                           have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q12 (@Cash.Proof.aj ℝ _ _ _)
                                                           let q14 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                           have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q14) rfl
                                                           have q16 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q7)
                                                           have q17 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL x _ _ _ 1 q16) (@Eq.refl Bool true)
                                                           have q18 := Cash.Proof.mulL _ _ _ _ _ _ q15 q17 (@Cash.Proof.aj ℝ _ _ _)
                                                           have q19 := Cash.Proof.normMul _ _ _ _ _ q13 (@Cash.Proof.normAtom ℝ q5 q2) q18
                                                           let q20 := Cash.Proof.pre (Price.d p z b) 1 Cash.Proof.eps
                                                           have q21 := @Cash.Proof.cLeaf ℝ q5 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Price.d p z b)) q21
                                                           let q23 := Cash.Proof.pre q2 1 q7
                                                           let q24 := Cash.Proof.pre x 1 q23
                                                           let q25 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
                                                           let q26 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
                                                           let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                                                           let q28 := Cash.Proof.node q25 q26
                                                           have q29 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q25 q26) (@Cash.Proof.aj ℝ q5 q27 q28)
                                                           have q31 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt (Price.d p z b) q3) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q19 q22 q29) q4
                                                           have q33 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q34 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           let q35 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
                                                           let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
                                                           have q37 := @Cash.Proof.both ℝ _ q27 q25 q35 q36 Cash.Proof.z Cash.Proof.z Cash.Proof.z q33 q34 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                           let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
                                                           let q39 := Cash.Proof.node q36 q38
                                                           have q40 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q38 q36) (@Cash.Proof.aj ℝ q5 q35 q39)
                                                           have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Price.d p z b)) (Cash.Proof.normNeg _ _ _ q19 q37) q40
                                                           have q42 := fun (q32 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 (Price.d p z b)) => Cash.Proof.certify _ _ _ _ q41 q32
                                                           let q44 := Cash.Proof.pre x 1 Cash.Proof.eps
                                                           have q45 := @Cash.Proof.cLeaf ℝ q5 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q46 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 x) q45
                                                           have q47 := @Cash.Proof.aj ℝ q5 q27 (Cash.Proof.leaf ⟨0, 1, 0⟩ q44)
                                                           have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q46 q47
                                                           have q49 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q27 (Cash.Proof.leaf ⟨0, 1, 0⟩ q44)) q26
                                                           have q50 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q48 q22 q49) (And.right hz)
                                                           have q52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q33
                                                           have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q52 (@Cash.Proof.azl ℝ q5 q35)
                                                           have q55 := fun (q51 : q2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q53 q51
                                                           have q57 := @Cash.Proof.cLeaf ℝ q5 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q58 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q7)
                                                           have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
                                                           have q60 := @Cash.Proof.normMul ℝ _ q2 q6 q27 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨1, 0, 0⟩ q23) (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 q6) q59
                                                           have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q60 q57) (@Cash.Proof.aj ℝ _ _ _)
                                                           have q63 := fun (q56 : q2 * q6 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q61 q56
                                                           have q64 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q2))
                                                           have q66 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                           have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q66 (@Cash.Proof.azr ℝ q5 q27)
                                                           have q68 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q67 hl
                                                           have q69 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           have q71 := fun (q65 : Cash.Proof.Holds Cash.Proof.Kind.eq q35) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q65 q68 q69)
                                                           have q72 := Or.resolve_left (Or.imp q55 q63 (And.right (And.right q64))) q71
                                                           have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q44) rfl
                                                           have q74 := @Cash.Proof.preR ℝ _ x q23 Cash.Proof.eps q23 1 (@Cash.Proof.epsR ℝ q5 q23)
                                                           have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q74 (@Eq.refl Bool true)
                                                           let q76 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
                                                           have q77 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q23) q76 q76 q25 (Cash.Proof.node q76 q25) q73 q75
                                                             (@Cash.Proof.aj ℝ q5 q76 q25)
                                                           have q78 := Cash.Proof.hadd _ _ _ _ _ q50 (Cash.Proof.heqMul _ _ _ q72 q77) (@Cash.Proof.both ℝ _ _ q26 q76 q25 q27 q28 _ (@Cash.Proof.left1 ℝ _ q27 _ q76 _ q27
                                                             (@Cash.Proof.cLeaf ℝ _ q44 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ q5 q27)) (@Cash.Proof.ajs ℝ _ q26 q25) (@Cash.Proof.aj ℝ q5 q27 q28))
                                                           have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q14) rfl
                                                           have q80 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q24) (@Eq.refl Bool true)
                                                           have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q20) rfl
                                                           have q82 := @Cash.Proof.mulL ℝ _ q25 q26 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q36 q38 q39 q80 q81 (@Cash.Proof.aj ℝ q5 q36 q38)
                                                           have q83 := @Cash.Proof.mulL ℝ _ q27 q28 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q35 q39 (Cash.Proof.node q35 q39) q79 q82 (@Cash.Proof.aj ℝ q5 q35 q39)
                                                           have q84 := @Cash.Proof.cLeaf ℝ q5 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           have q85 := Cash.Proof.both _ _ _ _ _ _ _ q34 q84 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                           have q86 := Cash.Proof.both _ _ _ _ _ _ _ q33 q85 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                           have q88 := fun (q43 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q27 q28)) => have q87 := (Cash.Proof.hadd _ _ _ _ _ q43 (Cash.Proof.heqMul _ _ _ q78 q83) q86 :);
                                                             (Cash.Proof.hfalse q87 :)
                                                           have q90 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q91 := Cash.Proof.both _ _ _ _ _ _ _ q90 q21 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                           have q92 := Cash.Proof.both _ _ _ _ _ _ _ q69 q91 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                           have q94 := fun (q1 : ¬Price.d p z b = q3) => have q89 := (Or.resolve_left (Or.imp q31 q42 (Cash.Proof.neCases _ _ _ q1)) q88 :);
                                                             have q93 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q89 q78 q92 :); (Cash.Proof.hfalse q93 :)
                                                           exact Classical.byContradiction q94))
  have h := Price.Geometry.cat p ht bet y
  rw [p.d_comm b y] at h
  apply h.trans

  have ee : (1-t)*r^2+t*s^2 - t*(1-t)*p.d a b^2 =
      (1-t)*(r^2-x^2) + t*(s^2 - (p.d a b-x)^2) := by
    unfold t; field_simp; ring
  rw [← ee]
  have ha' := pow_le_pow_left₀ (p.d_nonneg ..) ha 2
  have hb' := pow_le_pow_left₀ (p.d_nonneg ..) hb 2
  exact sub_le_sub
    (add_le_add (mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hb' ht.1)) le_rfl

lemma line_dist {a b z y : D} {x u : ℝ}
    (hl : 0 < p.d a b) (hz : OnLine p a b z x) (hy : OnLine p a b y u) :
    p.d z y = |x-u| := by
  apply le_antisymm
  · apply le_of_sq_le_sq _ (abs_nonneg _)
    apply (line_bound p hl hz hy.1.le hy.2.le).trans
    rw [sq_abs]
    apply le_of_eq; field_simp; ring
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   let q2 := x - u
   let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q5 := Cash.Proof.pre u 1 Cash.Proof.eps
   have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 u) q6
   let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)
   let q9 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 x) q7 (@Cash.Proof.aj ℝ q4 q8 q9)
   let q11 := Cash.Proof.pre |q2| 1 Cash.Proof.eps
   have q12 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q2|)) q12
   let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   let q15 := Cash.Proof.node q8 q14
   have q16 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q8 q14) (@Cash.Proof.aj ℝ q4 q15 q9)
   have q18 := fun (q3 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q10 q13 q16) q3
   have q20 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q21 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q22 := Cash.Proof.both _ _ _ _ _ _ _ q20 q21 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)
   let q24 := Cash.Proof.node q23 q14
   let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
   have q26 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q23 q14) (@Cash.Proof.aj ℝ q4 q24 q25)
   have q27 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q10 q22) q13 q26
   have q29 := fun (q19 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q27 q19
   have q30 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 q2))
   let q32 := Cash.Proof.pre (Price.d p a y) 1 Cash.Proof.eps
   have q33 := @Cash.Proof.cLeaf ℝ q4 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Price.d p a y)) q33
   let q35 := Cash.Proof.leaf ⟨0, 1, 0⟩ q32
   have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 u) q34 (@Cash.Proof.ajs ℝ q4 q25 q35)
   have q37 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q36 (And.left hy)
   let q38 := Cash.Proof.pre (Price.d p z y) 1 Cash.Proof.eps
   have q39 := @Cash.Proof.cLeaf ℝ q4 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q40 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Price.d p z y)) q39
   let q41 := Cash.Proof.pre (Price.d p y z) 1 Cash.Proof.eps
   let q42 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
   have q43 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q41) q42
   have q44 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Price.d p y z)) q40 q43
   have q45 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q44 (@Price.d_comm D K qi1 v W p z y)
   have q46 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q38) rfl
   have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q41) rfl
   have q48 := Cash.Proof.mulL _ _ _ _ _ _ q46 q47 (@Cash.Proof.aj ℝ _ _ _)
   have q50 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q51 := Cash.Proof.left1 _ _ _ _ _ q50 (@Cash.Proof.azr ℝ q4 q8)
   have q52 := Cash.Proof.both _ _ _ _ _ _ _ q51 (@Cash.Proof.aj ℝ q4 q9 q42) (@Cash.Proof.aj ℝ q4 q8 (Cash.Proof.node q9 q42))
   let q53 := Cash.Proof.leaf ⟨0, 1, 0⟩ q41
   have q54 := Cash.Proof.left0 _ _ _ _ _ q39 (@Cash.Proof.azl ℝ q4 q53)
   have q55 := Cash.Proof.right1 _ _ _ _ _ q54 (@Cash.Proof.aj ℝ q4 q9 q53)
   have q56 := Cash.Proof.right1 _ _ _ _ _ q55 (@Cash.Proof.aj ℝ q4 q8 (Cash.Proof.node q9 q53))
   let q58 := Cash.Proof.pre (Price.d p a z) 1 Cash.Proof.eps
   have q59 := @Cash.Proof.cLeaf ℝ q4 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Price.d p a z)) q59
   have q61 := @Cash.Proof.aj ℝ q4 q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q58)
   have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 x) q60 q61
   have q63 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q62 (And.left hz)
   have q64 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre x 1 Cash.Proof.eps)
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q64 rfl
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q58) rfl
   have q67 := Cash.Proof.mulL _ _ _ _ _ _ q65 q66 (@Cash.Proof.aj ℝ _ q23 _)
   have q68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Price.d p a y)) (@Cash.Proof.normAtom ℝ q4 (Price.d p y z))
     (@Cash.Proof.aj ℝ _ _ _)) q60 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))) (@Price.d_triangle D K qi1 v W p a y z)
   have q69 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q63 q67) q68 (@Cash.Proof.both ℝ _ q23 _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q23 _) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q59 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q32) rfl
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
   have q76 := Cash.Proof.mulL _ _ _ _ _ _ q74 q75 (@Cash.Proof.aj ℝ _ _ q9)
   have q77 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q35 _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Price.d p a z)) (@Cash.Proof.normAtom ℝ q4 (Price.d p z y))
     (@Cash.Proof.ajs ℝ _ _ _)) q34 (@Cash.Proof.ajs ℝ _ _ q35)) (@Price.d_triangle D K qi1 v W p a z y)
   let q79 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
   have q80 := Cash.Proof.left0 _ _ _ _ _ q39 (@Cash.Proof.azl ℝ q4 q79)
   have q81 := Cash.Proof.right1 _ _ _ _ _ q80 (@Cash.Proof.aj ℝ q4 q25 q79)
   have q82 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q35 q23) (Cash.Proof.node q25 q79)
   have q83 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q35 q23) q81 q82
   have q88 := fun (q1 : ¬|q2| ≤ Price.d p z y) => have q49 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q42 _ (@Cash.Proof.normAtom ℝ q4 (|q2|)) q40 (@Cash.Proof.aj ℝ _ _ q42))
     (Cash.Proof.negLE _ _ _ q1) :); have q72 := (fun (q31 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q15 q9)) => have q57 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q45 q48)
     (Cash.Proof.hadd _ _ _ _ _ q31 q49 q52) q56 :); have q70 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q57 q69 (@Cash.Proof.both ℝ _ q8 _ _ _ _ q9 _ (@Cash.Proof.right1 ℝ _ _ q23 q8 _ _ q20 (@Cash.Proof.azr ℝ _ _))
     (@Cash.Proof.left1 ℝ _ q9 q53 _ _ q9 (@Cash.Proof.cLeaf ℝ _ q41 _ _ rfl) (@Cash.Proof.azr ℝ _ q9)) (@Cash.Proof.aj ℝ _ _ q9)) :); have q71 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q37 q70 (@Cash.Proof.both ℝ _ q35 q25 _ q9 _ _ _
     (@Cash.Proof.cLeaf ℝ _ q32 _ _ rfl) q6 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q71 :) :); have q87 := (fun (q73 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q24 q25)) =>
     have q78 := (Cash.Proof.hadd _ _ _ _ _ q73 q49 (@Cash.Proof.both ℝ _ q24 q25 _ q42 q23 _ _ (@Cash.Proof.left1 ℝ _ q23 q14 _ _ q23 q50 (@Cash.Proof.azr ℝ _ q23)) (@Cash.Proof.aj ℝ _ q25 q42) (@Cash.Proof.aj ℝ _ q23 _)) :);
     have q84 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q77 q78 q83 :); have q85 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q84 q63 (@Cash.Proof.both ℝ _ _ _ q8 _ q35 q25 _ (@Cash.Proof.left1 ℝ _ q35 q23 q8 _ q35
     (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q35)) (@Cash.Proof.left1 ℝ _ q25 q79 _ _ q25 q59 (@Cash.Proof.azr ℝ _ q25)) (@Cash.Proof.aj ℝ _ q35 q25)) :); have q86 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
     (Cash.Proof.heqMul _ _ _ q37 q76) q85 (@Cash.Proof.both ℝ _ _ q9 q35 q25 _ _ _ q33 q21 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q86 :) :); (Or.elim (Or.imp q18 q29 (And.right q30)) q72 q87 :)
   exact Classical.byContradiction q88)


lemma line_stable {a b z y : D} {x r : ℝ}
    (hl : 0 < p.d a b) (hz : OnLine p a b z x) (hr : 0 ≤ r)
    (ha : p.d a y ≤ x+r) (hb : p.d y b ≤ p.d a b - x + r) :
    p.d z y ^ 2 ≤ (2*p.d a b + r) * r := by
  have h0 : 0 ≤ x := hz.1 ▸ p.d_nonneg ..
  have h1 : x ≤ p.d a b := by (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1 _
                               let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                               have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                                 (@Cash.Proof.azr ℝ _ _)) (@Price.d_nonneg D K qi1 v W p z b)
                               have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q4
                               have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Price.d p a b)) q5 (@Cash.Proof.ajs ℝ _ _ _)
                               have q7 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Price.d p z b) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Price.d p z b)) q7
                               have q9 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Price.d p z b) 1 Cash.Proof.eps))
                               have q10 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Price.d p z b) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))) (Cash.Proof.leaf
                                 ⟨1, 0, 0⟩ (Cash.Proof.pre (Price.d p a b) 1 Cash.Proof.eps))
                               have q11 := Cash.Proof.normSub _ _ _ _ _ q6 q8 (Cash.Proof.left0 _ _ _ _ _ q9 q10)
                               have q12 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q11 (And.right hz)
                               have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Price.d p a b) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Price.d p a b)) q13
                               have q15 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Price.d p a b) 1 Cash.Proof.eps))
                               have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q14 q15
                               have q20 := fun (q1 : ¬x ≤ Price.d p a b) => have q17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (Cash.Proof.negLE _ _ _ q1) :); have q18 := (Cash.Proof.hadd _ _ _ _ _ q12 q17
                                 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) q13 (@Cash.Proof.azr ℝ _ _)) :);
                                 have q19 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q3 q18 q7 :); (Cash.Proof.hfalse q19 :)
                               exact Classical.byContradiction q20)
  let t := x / p.d a b
  have ht : t ∈ Icc 0 1 := by constructor <;> (first
                                               | (set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qi1 _
                                                  let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                  have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                  have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                                                  have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q3 q4
                                                  have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 h0
                                                  let q8 := Price.d p a b
                                                  have q10 := fun (q7 : 0 < q8⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                    (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q7
                                                  have q12 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre q8 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 q8) q12
                                                  have q14 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q8 1 Cash.Proof.eps))
                                                  have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q13 q14
                                                  have q17 := fun (q11 : q8 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 q11
                                                  have q18 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 q8))
                                                  have q20 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre q8 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q21 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q8 _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q8) q3 (@Cash.Proof.azr ℝ _ _)) hl
                                                  have q23 := fun (q19 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q8 1 Cash.Proof.eps))) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q19 q21 q20)
                                                  have q24 := Or.resolve_right (Or.imp q10 q17 (And.left q18)) q23
                                                  have q25 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre q8⁻¹ 1 Cash.Proof.eps)
                                                  have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL x _ _ _ 1 q25) rfl
                                                  have q27 := Eq.trans (@Cash.Rules.div_rule ℝ q2 x q8) (@Cash.Proof.normMul ℝ _ x _ _ _ _ (@Cash.Proof.normAtom ℝ q2 x) (@Cash.Proof.normAtom ℝ _ _) q26)
                                                  have q28 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 (Cash.Proof.pre q8⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q27 q28) (@Cash.Proof.azl ℝ _ _)
                                                  have q32 := fun (q1 : ¬0 ≤ t) => have q30 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q29 (Cash.Proof.negLE _ _ _ q1) :); have q31 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
                                                    (Cash.Proof.hmul _ _ _ _ _ q6 q24 q26) q30 q28 :); (Cash.Proof.hfalse q31 :)
                                                  exact Classical.byContradiction q32)
                                               | (set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qi1 _
                                                  let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                  let q3 := Price.d p a b
                                                  have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q4
                                                  have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q3) q5 (@Cash.Proof.aj ℝ _ _ _)
                                                  have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 h1
                                                  let q9 := q3⁻¹
                                                  have q11 := fun (q8 : 0 < q9) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q9 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q9) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                    (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q8
                                                  let q13 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                  have q14 := @Cash.Proof.cLeaf ℝ q2 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 q3) q14
                                                  let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
                                                  have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q15 (@Cash.Proof.azl ℝ q2 q16)
                                                  have q19 := fun (q12 : q3 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 q12
                                                  have q20 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 q3))
                                                  have q22 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q2)
                                                    (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) hl
                                                  have q23 := @Cash.Proof.cLeaf ℝ q2 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q25 := fun (q21 : Cash.Proof.Holds Cash.Proof.Kind.ge q16) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q21 q22 q23)
                                                  have q26 := Or.resolve_right (Or.imp q11 q19 (And.left q20)) q25
                                                  let q27 := Cash.Proof.pre q9 1 Cash.Proof.eps
                                                  have q28 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q27)
                                                  have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                                  have q30 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q27)
                                                  have q31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q30 rfl
                                                  let q32 := Cash.Proof.pre q3 1 q27
                                                  have q33 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q32) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 q27))
                                                  have q34 := Cash.Proof.hmul _ _ _ _ _ q7 q26 (Cash.Proof.mulL _ _ _ _ _ _ q29 q31 q33)
                                                  have q37 := fun (q35 : q3 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q17 q35
                                                  have q39 := @Cash.Proof.cLeaf ℝ q2 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q40 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q3) (@Cash.Proof.normAtom ℝ q2 q9) q29
                                                  have q41 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q32)
                                                  have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q40 q39) q41
                                                  have q44 := fun (q38 : q3 * q9 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q42 q38
                                                  have q47 := fun (q45 : Cash.Proof.Holds Cash.Proof.Kind.eq q16) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q16 _ _ q45 q22 q23)
                                                  have q48 := Or.resolve_left (Or.imp q37 q44 (And.right (And.right q20))) q47
                                                  have q49 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q49
                                                  have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
                                                  have q52 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 x) (@Cash.Proof.normAtom ℝ q2 q9) q51
                                                  have q53 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 q27)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                  have q54 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 x q3) q52) q50 q53
                                                  have q58 := fun (q1 : ¬t ≤ 1) => have q55 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q54 (Cash.Proof.negLE _ _ _ q1) :); have q56 := (Cash.Proof.hadd _ _ _ _ _ q48 q55
                                                    (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q49 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                    have q57 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q34 q56 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q39 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :);
                                                    (Cash.Proof.hfalse q57 :)
                                                  exact Classical.byContradiction q58))
  let k := (2*p.d a b + r) * r
  have cap (s) (hs : s ≤ p.d a b) : (s+r)^2 - s^2 ≤ k := by (set_option backward.isDefEq.respectTransparency false in
                                                             rename_i qi1 _
                                                             let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                             have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                             let q4 := Cash.Proof.pre r 1 Cash.Proof.eps
                                                             have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                             have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 r) q3 q5
                                                             have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 hr
                                                             let q8 := Price.d p a b
                                                             let q9 := Cash.Proof.pre s 1 Cash.Proof.eps
                                                             have q10 := @Cash.Proof.cLeaf ℝ q2 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 s) q10
                                                             have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q8) q11 (@Cash.Proof.ajs ℝ _ _ _)
                                                             have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 hs
                                                             have q14 := Cash.Proof.preL r _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q9)
                                                             have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q14 rfl
                                                             have q16 := Cash.Proof.preR q8 _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q4)
                                                             have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                                                             have q18 := Cash.Proof.mulR _ _ _ _ _ _ q15 q17 (@Cash.Proof.aj ℝ _ _ _)
                                                             have q19 := Cash.Proof.preB s _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                                                             have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                                                             have q21 := Cash.Proof.preR r _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q9)
                                                             have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
                                                             have q23 := Cash.Proof.mulR _ _ _ _ _ _ q20 q22 (@Cash.Proof.aj ℝ _ _ _)
                                                             have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                                                             have q25 := Cash.Proof.preB r _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                                                             have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                                                             have q27 := Cash.Proof.mulR _ _ _ _ _ _ q24 q26 (@Cash.Proof.ajs ℝ _ _ _)
                                                             have q28 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 2 Cash.Proof.eps))
                                                             have q29 := @Cash.Proof.aLeaf ℝ q2 (Cash.Proof.pre r 1 q9) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                             have q30 := Cash.Proof.both _ _ _ _ _ _ _ q28 q29 (@Cash.Proof.aj ℝ _ _ _)
                                                             have q31 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ _ _ (@Cash.Proof.normAdd ℝ _ s r _ _ _ (@Cash.Proof.normAtom ℝ q2 s) (@Cash.Proof.normAtom ℝ q2 r)
                                                               (@Cash.Proof.aj ℝ _ _ _))) (Cash.Proof.mulL _ _ _ _ _ _ q23 q27 q30)
                                                             have q32 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q2 s)
                                                             have q33 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre s 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q34 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q32 q20) q33
                                                             have q35 := Cash.Proof.normSub _ _ _ _ _ q31 q34 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q33 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                             have q36 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre q8 1 Cash.Proof.eps)
                                                             have q37 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q36 rfl
                                                             have q38 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 2) (@Cash.Proof.normAtom ℝ q2 q8) q37
                                                             have q39 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre q8 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                             have q40 := Cash.Proof.normAdd _ _ _ _ _ q38 (@Cash.Proof.normAtom ℝ q2 r) q39
                                                             have q41 := Cash.Proof.preL q8 _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q4)
                                                             have q42 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q41 rfl
                                                             have q43 := Cash.Proof.mulL _ _ _ _ _ _ q26 q42 (@Cash.Proof.aj ℝ _ _ _)
                                                             have q44 := Cash.Proof.normMul _ _ _ _ _ q40 (@Cash.Proof.normAtom ℝ q2 r) q43
                                                             have q45 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre r 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q46 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre q8 1 q4) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                             have q47 := Cash.Proof.both _ _ _ _ _ _ _ q45 q46 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                             have q48 := Cash.Proof.normSub _ _ _ _ _ q35 (Cash.Proof.normNeg _ _ _ q44 q47) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q45 (@Cash.Proof.azl ℝ _ _))
                                                               (@Cash.Proof.aj ℝ _ _ _))
                                                             have q50 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 (Cash.Proof.pre r 1 q9)) rfl
                                                             have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 (Cash.Proof.pre q8 1 q4)) rfl
                                                             have q52 := Cash.Proof.mulL _ _ _ _ _ _ q50 q51 (@Cash.Proof.aj ℝ _ _ _)
                                                             have q55 := fun (q1 : ¬(s + r) ^ 2 - s ^ 2 ≤ k) => have q49 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q48 (@Cash.Proof.negLE ℝ _ _ k q1) :);
                                                               have q53 := (Cash.Proof.hmul _ _ _ _ _ q49 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) q52 :); have q54 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
                                                               (Cash.Proof.hmul _ _ _ _ _ q7 q13 q18) q53 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                               (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q54 :)
                                                             exact Classical.byContradiction q55)
  apply (line_bound p hl hz ha hb).trans
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (cap x h1) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (cap _ (by (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1 _
                                           let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                           have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                           have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                                           have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q3 q4
                                           have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 h0
                                           have q7 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q7
                                           have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Price.d p a b)) q8 (@Cash.Proof.ajs ℝ _ _ _)
                                           have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Price.d p a b) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Price.d p a b)) q10
                                           have q12 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                                           have q13 := Cash.Proof.normSub _ _ _ _ _ q9 q11 (Cash.Proof.left1 _ _ _ _ _ q10 q12)
                                           have q16 := fun (q1 : ¬Price.d p a b - x ≤ Price.d p a b) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (Cash.Proof.negLE _ _ _ q1) :);
                                             (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q6 q14 q7) :)
                                           exact Classical.byContradiction q16))) ht.1))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := Price.d p a b
   let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q5 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps)
   have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL x _ _ _ 1 q5) rfl
   have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 x) (@Cash.Proof.normAtom ℝ q4 (q3⁻¹)) q6
   let q8 := Cash.Proof.pre x 1 (Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps)
   have q9 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q10 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 x q3) q7) q9
   have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q10 (@Cash.Proof.aj ℝ _ _ _)
   have q12 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q3 1 Cash.Proof.eps)
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q12 rfl
   have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 q3) q13
   have q15 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))
   have q16 := Cash.Proof.normAdd _ _ _ _ _ q14 (@Cash.Proof.normAtom ℝ q4 r) q15
   have q17 := Cash.Proof.preB r _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
   have q19 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre r 1 Cash.Proof.eps)
   have q20 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q19) rfl
   have q21 := Cash.Proof.mulL _ _ _ _ _ _ q18 q20 (@Cash.Proof.aj ℝ _ _ _)
   have q22 := Cash.Proof.normMul _ _ _ _ _ q16 (@Cash.Proof.normAtom ℝ q4 r) q21
   have q23 := @Cash.Proof.preR ℝ _ r q8 Cash.Proof.eps q8 1 (@Cash.Proof.epsR ℝ q4 q8)
   let q24 := Cash.Proof.pre r 1 q8
   have q25 := @Cash.Proof.preR ℝ _ q3 q8 (Cash.Proof.pre r 1 Cash.Proof.eps) q24 1 q23
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q25 (@Eq.refl Bool true)
   have q27 := Cash.Proof.preR r _ _ _ 2 (@Cash.Proof.epsR ℝ q4 q8)
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q27 rfl
   let q29 := Cash.Proof.pre r 2 q8
   let q30 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
   let q31 := Cash.Proof.pre q3 1 q24
   let q32 := Cash.Proof.leaf ⟨0, 2, 0⟩ q31
   have q33 := Cash.Proof.mulR _ _ _ _ _ _ q28 q26 (@Cash.Proof.ajs ℝ q4 q30 q32)
   have q34 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre r 2 Cash.Proof.eps)
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
   let q36 := Cash.Proof.pre q3 1 (Cash.Proof.pre r 1 Cash.Proof.eps)
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q36) rfl
   have q38 := Cash.Proof.mulR _ _ _ _ _ _ q35 q37 (@Cash.Proof.aj ℝ _ _ _)
   let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 2 Cash.Proof.eps)
   let q40 := Cash.Proof.leaf ⟨2, 0, 0⟩ q36
   have q41 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q32 q39) (Cash.Proof.node q40 q30)
   have q42 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q39 q32) (@Cash.Proof.aj ℝ q4 q40 q30) q41
   have q43 := Cash.Proof.normMul _ _ _ _ _ q11 q22 (Cash.Proof.mulL _ _ _ _ _ _ q38 q33 q42)
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q25 rfl
   have q46 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) (Cash.Proof.leaf ⟨2, 0, 0⟩ q31)
   have q47 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 x q3) q7) q22 (Cash.Proof.mulR _ _ _ _ _ _ q44 q45 q46)
   have q48 := @Cash.Proof.cLeaf ℝ q4 q31 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q49 := Cash.Proof.left0 _ _ _ _ _ q48 (@Cash.Proof.azl ℝ q4 q39)
   have q50 := @Cash.Proof.cLeaf ℝ q4 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q51 := Cash.Proof.left1 _ _ _ _ _ q50 (@Cash.Proof.azr ℝ q4 q40)
   have q52 := Cash.Proof.both _ _ _ _ _ _ _ q49 q51 (@Cash.Proof.aj ℝ q4 q39 q40)
   have q53 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre r 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q54 := @Cash.Proof.cLeaf ℝ q4 q36 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q55 := Cash.Proof.both _ _ _ _ _ _ _ q53 q54 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q56 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q43 q47 q52) (Cash.Proof.normNeg _ _ _ q22 q55) q55
   have q59 := fun (q1 : ¬(1 - t) * k + t * k ≤ (2 * q3 + r) * r) => have q57 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q56 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q58 := (Cash.Proof.hadd _ _ _ _ _ q57 (@Cash.Proof.hz ℝ q4)
     (@Cash.Proof.azl ℝ q4 Cash.Proof.z) :); (Cash.Proof.hfalse q58 :)
   exact Classical.byContradiction q59)

end


omit [Price.Geometry] in
lemma pair_diff {D : Type} (d : D → D → ℝ) (comm : ∀ x y, d x y = d y x)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) (x y z w) :
    |d x y - d z w| ≤ d x z + d y w := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := d x y - d z w
   let q3 := |q2|
   let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q6 := Cash.Proof.pre (d z w) 1 Cash.Proof.eps
   have q7 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (d z w)) q7
   let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d x y) 1 Cash.Proof.eps)
   let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
   have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (d x y)) q8 (@Cash.Proof.aj ℝ q5 q9 q10)
   let q12 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q13 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q13
   let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
   let q16 := Cash.Proof.node q15 q9
   have q17 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q9 q15) (@Cash.Proof.aj ℝ q5 q16 q10)
   have q19 := fun (q4 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q11 q14 q17) q4
   have q21 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (d x y) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q23 := Cash.Proof.both _ _ _ _ _ _ _ q21 q22 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   let q24 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (d x y) 1 Cash.Proof.eps)
   let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
   have q26 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q15 q24) q25
   have q27 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q24 q15) q26
   have q28 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q11 q23) q14 q27
   have q30 := fun (q20 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q28 q20
   have q31 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 q2))
   let q33 := Cash.Proof.pre (d y w) 1 Cash.Proof.eps
   have q34 := @Cash.Proof.cLeaf ℝ q5 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q35 := Cash.Proof.pre (d x z) 1 Cash.Proof.eps
   have q36 := @Cash.Proof.cLeaf ℝ q5 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q37 := Cash.Proof.both _ _ _ _ _ _ _ q34 q36 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.ajs ℝ _ _ _)) q37
   let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
   let q41 := Cash.Proof.leaf ⟨0, 1, 0⟩ q35
   have q42 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q39 q40) q41
   have q43 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q39 q40) q42
   have q44 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q38 q43
   let q46 := Cash.Proof.pre (d z y) 1 Cash.Proof.eps
   have q47 := @Cash.Proof.cLeaf ℝ q5 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (d z y)) q47
   let q49 := Cash.Proof.pre (d w y) 1 Cash.Proof.eps
   let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
   have q51 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (d z w)) (@Cash.Proof.normAtom ℝ q5 (d w y)) (@Cash.Proof.aj ℝ q5 q25 q50)
   have q52 := @Cash.Proof.ajs ℝ q5 q50 (Cash.Proof.leaf ⟨0, 1, 0⟩ q46)
   have q53 := @Cash.Proof.aj ℝ q5 q25 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q46) q50)
   have q54 := Cash.Proof.normSub _ _ _ _ _ q51 q48 (Cash.Proof.left1 _ _ _ _ _ q52 q53)
   have q55 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q54 (tri z w y)
   have q56 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q24 _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q5 (d z y)) (@Cash.Proof.ajs ℝ _ _ _))
     (@Cash.Proof.normNeg ℝ _ _ q9 q24 (@Cash.Proof.normAtom ℝ q5 (d x y)) q21) (@Cash.Proof.ajs ℝ _ _ q24)) (tri x z y)
   have q57 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q50 q40 _ (@Cash.Proof.normAtom ℝ q5 (d w y)) (@Cash.Proof.normNeg ℝ _ _ _ q40 (@Cash.Proof.normAtom ℝ _ _) q34) (@Cash.Proof.ajs ℝ _ q50 q40))
     (comm y w)
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q33) rfl
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q49) rfl
   let q60 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
   have q61 := @Cash.Proof.aj ℝ q5 q60 (Cash.Proof.leaf ⟨0, 1, 0⟩ q49)
   have q62 := Cash.Proof.heqMul _ _ _ q57 (Cash.Proof.mulL _ _ _ _ _ _ q58 q59 q61)
   have q63 := Cash.Proof.hadd _ _ _ _ _ q56 q62 (@Cash.Proof.both ℝ _ q24 _ q60 _ _ _ _ (@Cash.Proof.aj ℝ _ q24 q60) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
   have q65 := @Cash.Proof.cLeaf ℝ q5 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q66 := @Cash.Proof.cLeaf ℝ q5 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q67 := Cash.Proof.right1 _ _ _ _ _ q66 (@Cash.Proof.azr ℝ q5 q64)
   have q68 := Cash.Proof.both _ _ _ _ _ _ _ q65 q67 (@Cash.Proof.azl ℝ q5 q64)
   have q69 := Cash.Proof.left1 _ _ _ _ _ q68 (@Cash.Proof.aj ℝ q5 q25 q64)
   let q70 := Cash.Proof.node q24 q60
   have q71 := @Cash.Proof.aj ℝ q5 q70 (Cash.Proof.node q25 q64)
   have q72 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q55 q63 (Cash.Proof.right1 _ _ _ _ _ q69 q71)
   have q73 := @Cash.Proof.cLeaf ℝ q5 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q74 := Cash.Proof.right1 _ _ _ _ _ q73 (@Cash.Proof.azr ℝ q5 q25)
   have q75 := @Cash.Proof.cLeaf ℝ q5 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q76 := Cash.Proof.right1 _ _ _ _ _ q75 (@Cash.Proof.azr ℝ q5 q24)
   let q77 := Cash.Proof.node q39 q24
   have q78 := @Cash.Proof.left1 ℝ _ q39 q40 q70 q24 q77 q76 (@Cash.Proof.aj ℝ q5 q39 q24)
   have q79 := Cash.Proof.both _ _ _ _ _ _ _ q78 q74 (@Cash.Proof.aj ℝ q5 q77 q25)
   have q81 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q82 := Cash.Proof.both _ _ _ _ _ _ _ q81 q21 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q83 := Cash.Proof.both _ _ _ _ _ _ _ q82 q22 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q87 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (d x w) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q88 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (d x w)) q87
   have q89 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (d x y)) (@Cash.Proof.normAtom ℝ q5 (d y w)) (@Cash.Proof.aj ℝ q5 q9 q60)
   let q90 := Cash.Proof.node q9 q60
   have q91 := @Cash.Proof.aj ℝ q5 q90 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (d x w) 1 Cash.Proof.eps))
   have q92 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q89 q88 q91) (tri x y w)
   have q93 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q10 _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q5 (d x w)) (@Cash.Proof.ajs ℝ _ _ _)) q8
     (@Cash.Proof.left0 ℝ _ _ _ q10 _ _ (@Cash.Proof.ajs ℝ _ _ q10) (@Cash.Proof.aj ℝ _ _ _))) (tri z x w)
   have q95 := Cash.Proof.left1 _ _ _ _ _ q34 (@Cash.Proof.azr ℝ q5 q9)
   let q96 := Cash.Proof.node q39 q9
   have q97 := @Cash.Proof.right1 ℝ _ q39 q40 q90 q9 q96 q95 (@Cash.Proof.aj ℝ q5 q39 q9)
   have q98 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (d x w) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q99 := Cash.Proof.right1 _ _ _ _ _ q98 (@Cash.Proof.azr ℝ q5 q10)
   let q100 := Cash.Proof.pre (d z x) 1 Cash.Proof.eps
   let q101 := Cash.Proof.node q41 (Cash.Proof.leaf ⟨1, 0, 0⟩ q100)
   have q102 := Cash.Proof.right0 _ _ _ _ _ q99 (@Cash.Proof.aj ℝ q5 q10 q101)
   have q103 := @Cash.Proof.aj ℝ q5 q96 (Cash.Proof.node q10 q101)
   have q105 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (d x z)) q36
   have q106 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q100) q41
   have q107 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (d z x)) q105 q106
   have q108 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q107 (comm x z)
   have q109 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q35) rfl
   have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q100) rfl
   have q111 := @Cash.Proof.aj ℝ q5 q64 (Cash.Proof.leaf ⟨0, 1, 0⟩ q100)
   have q112 := Cash.Proof.heqMul _ _ _ q108 (Cash.Proof.mulL _ _ _ _ _ _ q109 q110 q111)
   have q113 := @Cash.Proof.cLeaf ℝ q5 q100 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q114 := Cash.Proof.both _ _ _ _ _ _ _ q73 q113 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q115 := Cash.Proof.left1 _ _ _ _ _ q114 (@Cash.Proof.azr ℝ q5 q10)
   have q116 := Cash.Proof.left1 _ _ _ _ _ q115 (@Cash.Proof.aj ℝ q5 q96 q10)
   have q119 := fun (q1 : ¬q3 ≤ d x z + d y w) => have q45 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q44 (Cash.Proof.negLE _ _ _ q1) :); have q80 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q45 q72 q79 :); have q85 := (fun
     (q32 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q16 q10)) => have q84 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q32 q80 q83 :); (Cash.Proof.hfalse q84 :) :); have q86 := (Or.resolve_left (Or.imp q19 q30
     (And.right q31)) q85 :); have q94 := (Cash.Proof.hadd _ _ _ _ _ q93 q45 (@Cash.Proof.right1 ℝ _ _ q41 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q41 _ _ (@Cash.Proof.ajs ℝ _ _ q41) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q104 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q92 q94 (Cash.Proof.both _ _ _ _ _ _ _ q97 q102 q103) :); have q117 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q104 q112 q116 :);
     have q118 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q86 q117 (@Cash.Proof.both ℝ _ _ q25 q96 q10 _ _ _ (@Cash.Proof.both ℝ _ q15 q24 q39 q9 _ _ _ q81 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q7
     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q118 :)
   exact Classical.byContradiction q119)

namespace Chart

variable (C : Chart S) (n : ℕ) {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}

def Ready (x : S.Site) := x ∈ range S.core → x.1 ∈ C.H

def shift := 10*C.R / N n ^ 2

omit [Price.Geometry] in
lemma shift_pos : 0 < C.shift n := by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                       let q4 := N n ^ 2
                                       have q5 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre C.R 1 Cash.Proof.eps)
                                       have q6 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q5 rfl
                                       have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 10) (@Cash.Proof.normAtom ℝ q2 C.R) q6
                                       have q8 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps)
                                       have q9 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (Cash.Proof.preL C.R _ _ _ 1 q8) (@Eq.refl Bool true)
                                       have q10 := Cash.Proof.normMul _ _ _ _ _ q7 (@Cash.Proof.normAtom ℝ q2 (q4⁻¹)) q9
                                       have q11 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (10 * C.R) q4) q10
                                       have q12 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre C.R 1 (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps)) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                       have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q11 q12) (@Cash.Proof.azl ℝ _ _)
                                       have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                       have q16 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q15
                                       have q17 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                       have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 2) q17
                                       have q19 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C.R 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                       have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 C.R) q18 q19
                                       have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 (@big S C)
                                       have q22 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C.R 1 Cash.Proof.eps))
                                       have q23 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q16 q21 (Cash.Proof.right0 _ _ _ _ _ q17 q22)
                                       have q26 := fun (q24 : 0 < q4⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (q4⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _
                                         (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q24
                                       have q28 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q2 (N n))
                                       have q29 := Cash.Proof.preB (N n) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                                       have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                                       let q31 := Cash.Proof.pre (N n) 2 Cash.Proof.eps
                                       have q32 := @Cash.Proof.cLeaf ℝ q2 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q33 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q28 q30) q32
                                       have q34 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q31)
                                       have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q33 q34
                                       have q37 := fun (q27 : q4 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q35 q27
                                       have q38 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 q4))
                                       have q40 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                       have q41 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (N n) 1 Cash.Proof.eps))
                                       have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (N n)) q40 q41
                                       have q43 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q42 (Npos n)
                                       have q44 := @Cash.Proof.cLeaf ℝ q2 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q46 := fun (q39 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q31)) => have q45 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q39
                                         (Cash.Proof.hmul _ _ _ _ _ q43 q43 q30) q44 :); (Cash.Proof.hfalse q45 :)
                                       have q47 := Or.resolve_right (Or.imp q26 q37 (And.left q38)) q46
                                       have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C.R _ _ _ 1 q8) rfl
                                       have q49 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q23 q47 q48
                                       have q50 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre C.R 1 (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps))
                                       have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) q50 (@Eq.refl Bool true)
                                       have q52 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q49 (@Cash.Proof.hpos ℝ q2 (⟨10, 0, 0⟩) rfl) q51
                                       have q54 := fun (q1 : ¬0 < shift C n) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (Cash.Proof.negLT _ _ _ q1) :); have q53 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q14 q52
                                         (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) :); (Cash.Proof.hfalse q53 :)
                                       exact Classical.byContradiction q54)

structure Close (p : QPrice C.Site v na k) (q : QPrice S.Site v na k) : Prop where
  dist {x y} (hx : C.Ready x) (hy : C.Ready y) :
    |q.dist x y - p.dist (C.name x) (C.name y)| ≤ 2*C.shift n
  real {D X : Type} [Finite X] (L : Layout D X) (T : X → K)
      (f : D → S.Site) (hf : ∀ d, C.Ready (f d)) :
    |q.real (L.map f) T - (p.pull C.name).real (L.map f) T| ≤ C.shift n * fmt X
  core : na = true → ∀ x ∈ Icc (-C.R) (C.R-1), ∀ y ∈ Icc (-C.R) (C.R-1),
    q.dist (S.core x) (S.core y) = Dist.dist x y

def l : C.Site := .inl C.L
def r : C.Site := .inl C.U

omit [Price.Geometry] in
lemma Sound.length {C : Chart S} {d} {e} (h : C.Sound d e) :
    C.A ≤ d C.l C.r ∧ d C.l C.r ≤ 3*C.R := by
  have := h.visible C.L C.U
  rw [C.length] at this
  unfold l r
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      have q4 := @Cash.Proof.normAtom ℝ q2 (|d (Sum.inl (L C)) (Sum.inl (U C)) - 2 * C.R|)
                      have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |d (Sum.inl (L C)) (Sum.inl (U C)) - 2 * C.R| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q6 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C.ε 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |d (Sum.inl (L C)) (Sum.inl (U C)) - 2 * C.R| 1 Cash.Proof.eps))
                      have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 C.ε) (Cash.Proof.normNeg _ _ _ q4 q5) q6
                      have q8 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q7 this
                      have q9 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre C.R 1 Cash.Proof.eps)
                      have q10 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q9 rfl
                      have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 2) (@Cash.Proof.normAtom ℝ q2 C.R) q10
                      have q12 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre C.ε 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 C.ε) q12
                      have q14 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre C.R 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre C.ε 1 Cash.Proof.eps))
                      have q15 := @Cash.Proof.normAtom ℝ q2 (d (Sum.inl (L C)) (Sum.inl (U C)))
                      have q16 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (d (Sum.inl (L C)) (Sum.inl (U C))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q17 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre C.ε 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre C.R 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩
                        (Cash.Proof.pre (d (Sum.inl (L C)) (Sum.inl (U C))) 1 Cash.Proof.eps))
                      have q18 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q11 q13 q14) (Cash.Proof.normNeg _ _ _ q15 q16) q17
                      have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 2) (@Cash.Proof.normAtom ℝ q2 C.R) q10
                      have q21 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre C.R 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                      have q22 := Cash.Proof.normSub _ _ _ _ _ q15 (Cash.Proof.normNeg _ _ _ q20 q21) (@Cash.Proof.ajs ℝ _ _ _)
                      have q23 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre C.R 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q24 := Cash.Proof.both _ _ _ _ _ _ _ q23 q16 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                      have q25 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (d (Sum.inl (L C)) (Sum.inl (U C))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q26 := Cash.Proof.both _ _ _ _ _ _ _ q21 q25 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                      have q27 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q22 q24) q26
                      have q28 := Cash.Proof.normSub _ _ _ _ _ q4 q27 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                      have q29 := @Cash.Rules.abs_rule ℝ q2 (d (Sum.inl (L C)) (Sum.inl (U C)) - 2 * C.R)
                      have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 (And.left (And.right (And.right q29)))
                      have q33 := fun (q1 : ¬A C ≤ d (Sum.inl (L C)) (Sum.inl (U C))) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 (Cash.Proof.negLE _ _ _ q1) :); have q31 := (Cash.Proof.hadd _ _ _ _ _ q19 q30
                        (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q21 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q25 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                        have q32 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q31 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q12 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q32 :)
                      exact Classical.byContradiction q33)
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 := d (Sum.inl (L C)) (Sum.inl (U C))
                      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                      let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                      let q5 := Cash.Proof.pre C.ε 1 Cash.Proof.eps
                      have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 C.ε) q6
                      have q8 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                      have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q7 q8
                      have q10 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.gt _ _ _ q9 (@small S C)
                      have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q12 := q2 - 2 * C.R
                      let q13 := |q12|
                      let q14 := Cash.Proof.pre q13 1 Cash.Proof.eps
                      have q15 := @Cash.Proof.cLeaf ℝ q4 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q13) q15
                      let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                      let q18 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
                      have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 C.ε) q16 (@Cash.Proof.aj ℝ q4 q17 q18)
                      have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 this
                      have q21 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) q20 (@Cash.Proof.right0 ℝ _ q17 q18 _ _ _ (@Cash.Proof.aj ℝ _ _ q17) (@Cash.Proof.aj ℝ _ _ q18))
                      let q22 := Cash.Proof.pre C.R 1 Cash.Proof.eps
                      have q23 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q22) rfl
                      have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 3) (@Cash.Proof.normAtom ℝ q4 C.R) q23
                      have q25 := @Cash.Proof.cLeaf ℝ q4 q22 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                      have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (Cash.Proof.normNeg _ _ _ q24 q25) (@Cash.Proof.aj ℝ _ _ _)
                      have q29 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                      have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 2) q29
                      have q31 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q22) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                      have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 C.R) q30 q31
                      have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 (@big S C)
                      have q34 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q22) rfl
                      have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 C.R) q34
                      have q36 := @Cash.Proof.cLeaf ℝ q4 q22 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                      have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (Cash.Proof.normNeg _ _ _ q35 q36) (@Cash.Proof.aj ℝ _ _ _)
                      have q38 := @Cash.Proof.cLeaf ℝ q4 q22 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q39 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q40 := Cash.Proof.both _ _ _ _ _ _ _ q39 q38 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q13) (Cash.Proof.normNeg _ _ _ q37 q40) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                      let q42 := |q12|
                      let q43 := -q12
                      have q44 := @And.right (0 ≤ q42) (q12 ≤ q42 ∧ q43 ≤ q42 ∧ (q42 = q12 ∨ q42 = q43)) (@Cash.Rules.abs_rule ℝ q4 q12)
                      have q45 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q41 (And.left q44)
                      let q46 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)
                      have q47 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q46
                      have q48 := @Cash.Proof.aLeaf ℝ q4 q22 (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                      let q49 := Cash.Proof.leaf ⟨3, 0, 0⟩ q22
                      let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                      have q51 := Cash.Proof.right0 _ _ _ _ _ q48 (@Cash.Proof.aj ℝ q4 q49 q50)
                      have q52 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q46) (Cash.Proof.node q49 q50)
                      have q53 := Cash.Proof.hadd _ _ _ _ _ q33 q45 (Cash.Proof.both _ _ _ _ _ _ _ q47 q51 q52)
                      have q54 := @Cash.Proof.cLeaf ℝ q4 q22 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                      have q55 := @Cash.Proof.cLeaf ℝ q4 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q56 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 3, 0⟩ q22) q18 q49 q50 Cash.Proof.z Cash.Proof.z Cash.Proof.z q54 q55 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q57 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q58 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q17
                      have q59 := @Cash.Proof.azr ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q17)
                      have q60 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q57 q58) q39 q59
                      have q62 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q63 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q64 := Cash.Proof.both _ _ _ _ _ _ _ q62 q63 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q66 := fun (q1 : ¬q2 ≤ 3 * C.R) => have q27 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q26 (Cash.Proof.negLE _ _ _ q1) :); have q28 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q21 q27
                        (@Cash.Proof.both ℝ _ _ q18 _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ q18 _) (@Cash.Proof.aj ℝ _ _ _)) :); have q61 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q28 q53
                        (Cash.Proof.both _ _ _ _ _ _ _ q60 q56 q59) :); have q65 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q10 q61 q64 :); (Cash.Proof.hfalse q65 :)
                      exact Classical.byContradiction q66))


lemma relocate (p : QPrice C.Site v na k) (hp : C.Sound p.dist (η n))
    (hv : na = true → IsNonarchimedean v) (hk : 0 ≤ k) :
    ∃ q, C.Close n p q := by
  have hs := (C.shift_pos n).le
  cases na
  · refine ⟨p.pull C.name, ?_, ?_, by simp⟩
    · intro x y hx hy
      rw [QPrice.pull_dist]
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 _
       let q2 := QPrice.dist p (name C x) (name C y) - QPrice.dist p (name C x) (name C y)
       let q3 := |q2|
       have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       let q7 := |q2|
       have q8 := @Cash.Proof.normAtom ℝ q6 (QPrice.dist p (name C x) (name C y))
       have q9 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (QPrice.dist p (name C x) (name C y)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q10 := Cash.Proof.normSub _ _ _ _ _ q8 (Cash.Proof.normNeg _ _ _ q8 q9) q9
       have q11 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q11
       have q13 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
       have q15 := fun (q5 : q7 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q10 q12 q13) q5
       have q18 := fun (q16 : q7 = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q3 _ _ _ (@Cash.Proof.normNeg ℝ _ q2 _ _ q10 (@Cash.Proof.azl ℝ _ _)) q12 q13) q16
       have q19 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q2))
       have q21 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (shift C n) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl)) q21
       have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q22 (@Cash.Proof.aj ℝ _ _ _)
       have q25 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
         (@shift_pos S C n)
       have q26 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (shift C n) 1 Cash.Proof.eps)
       have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q26 rfl
       have q28 := Cash.Proof.hmul _ _ _ _ _ q25 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q27
       have q34 := fun (q1 : ¬q3 ≤ 2 * shift C n) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23 (Cash.Proof.negLE _ _ _ q1) :); have q29 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q28
         (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :); have q31 := (fun (q20 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))) =>
         have q30 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q20 q29 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) :); (Cash.Proof.hfalse q30 :) :); have q32 := (Or.resolve_left (Or.imp q15 q18 (And.right q19)) q31 :);
         have q33 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q32 q29 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) :); (Cash.Proof.hfalse q33 :)
       exact Classical.byContradiction q34)
    · intros; (set_option backward.isDefEq.respectTransparency false in
               rename_i qi1 _ qi2 qi3 qi4 qi5 qi6 qi7 _
               let q2 := QPrice.real (QPrice.pull p (name C)) (Layout.map qi5 qi7) qi6 - QPrice.real (QPrice.pull p (name C)) (Layout.map qi5 qi7) qi6
               let q3 := |q2|
               let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
               let q6 := |q2|
               have q7 := @Cash.Proof.normAtom ℝ q5 (QPrice.real (QPrice.pull p (name C)) (Layout.map qi5 qi7) qi6)
               have q8 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (QPrice.real (QPrice.pull p (name C)) (Layout.map qi5 qi7) qi6) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q9 := Cash.Proof.normSub _ _ _ _ _ q7 (Cash.Proof.normNeg _ _ _ q7 q8) q8
               have q10 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q10
               have q12 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
               have q14 := fun (q4 : q6 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q9 q11 q12) q4
               have q17 := fun (q15 : q6 = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q3 _ _ _ (@Cash.Proof.normNeg ℝ _ q2 _ _ q9 (@Cash.Proof.azl ℝ _ _)) q11 q12) q15
               have q18 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 q2))
               have q20 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                 (@Cash.Proof.azr ℝ _ _)) (@shift_pos S C n)
               have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
               have q22 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (fmt qi3) 1 Cash.Proof.eps))
               have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (fmt qi3)) q21 q22
               have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 (fmt_nonneg qi3)
               have q25 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (fmt qi3) 1 Cash.Proof.eps)
               have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (shift C n) _ _ _ 1 q25) rfl
               have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (shift C n)) (@Cash.Proof.normAtom ℝ q5 (fmt qi3)) q26
               have q28 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (shift C n) 1 (Cash.Proof.pre (fmt qi3) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q29 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (shift C n) 1 (Cash.Proof.pre (fmt qi3) 1 Cash.Proof.eps)))
               have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (Cash.Proof.normNeg _ _ _ q27 q28) q29
               have q37 := fun (q1 : ¬q3 ≤ shift C n * fmt qi3) => have q31 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q30 (Cash.Proof.negLE _ _ _ q1) :); have q32 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
                 (Cash.Proof.hmul _ _ _ _ _ q20 q24 q26) q31 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q28 (@Cash.Proof.azr ℝ _ _)) :); have q34 := (fun (q19 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩
                 (Cash.Proof.pre q3 1 Cash.Proof.eps))) => have q33 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q19 q32 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) :); (Cash.Proof.hfalse q33 :) :); have q35 := (Or.resolve_left (Or.imp q14 q17
                 (And.right q18)) q34 :); have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q35 q32 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) :); (Cash.Proof.hfalse q36 :)
               exact Classical.byContradiction q37)
  obtain ⟨w,hw,ew⟩ := QPrice.exists_target (hv rfl) hk
  let p₀ := p.toPrice hw ew
  let d := p.dist C.l C.r
  have low : C.A ≤ d := hp.length.1
  have pos : 0 < d := C.Apos.trans_le low
  have high : d ≤ 3*C.R := hp.length.2
  let t (x : ℝ) := min 1 (max 0 ((x+C.R)/d))
  obtain ⟨W,Q,e,b⟩ := Price.Geometry.insert_many p₀ (fun _ => C.l) (fun _ => C.r) t
    (fun _ => ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩)
  let q := QPrice.ofPrice Q hk ew
  have eqd : q.dist = Q.d := by
    funext x y
    exact QPrice.ofPrice_width _ _ _ (by simp)
  have ext (x y) : Q.d (.inl x) (.inl y) = p.dist x y := e.d ..
  have len : Q.d (.inl C.l) (.inl C.r) = d := ext ..
  have hl : 0 < Q.d (.inl C.l) (.inl C.r) := len.symm ▸ pos


  let f (x : S.Site) : C.Site ⊕ ℝ :=
    if x ∈ range S.core then .inr x.1 else .inl (C.name x)
  have fc (x : ℝ) : f (S.core x) = .inr x := by
    unfold f; rw [if_pos (mem_range_self x)]; rfl
  have line x (hx : x ∈ Icc (-C.R) (C.R-1)) :
      OnLine Q (.inl C.l) (.inl C.r) (f (S.core x)) (x+C.R) := by
    have td : t x = (x+C.R)/d := by
      unfold t
      rw [max_eq_right (by (set_option backward.isDefEq.respectTransparency false in
                            rename_i qqi1 _
                            let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                            have qq3 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre C.R 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 C.R) qq3
                            have qq5 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre C.R 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have qq6 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C.R 1 Cash.Proof.eps))
                            have qq7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 x) (Cash.Proof.normNeg _ _ _ qq4 qq5) qq6
                            have qq8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq7 (And.left hx)
                            let qq10 := QPrice.dist p (l C) (r C)
                            have qq12 := fun (qq9 : 0 < qq10⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                              (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) qq9
                            have qq14 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre qq10 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 qq10) qq14
                            have qq16 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq10 1 Cash.Proof.eps))
                            have qq17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) qq15 qq16
                            have qq19 := fun (qq13 : qq10 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq17 qq13
                            have qq20 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq2 qq10))
                            have qq22 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq10 _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 qq10) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq2)
                              (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) pos
                            have qq24 := fun (qq21 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq10 1 Cash.Proof.eps))) => have qq23 := (Cash.Proof.hadd _ _ _ _ _ qq21 qq22
                              (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) :); (Cash.Proof.hfalse qq23 :)
                            have qq25 := Or.resolve_right (Or.imp qq12 qq19 (And.left qq20)) qq24
                            have qq26 := @Cash.Proof.epsL ℝ qq2 (Cash.Proof.pre qq10⁻¹ 1 Cash.Proof.eps)
                            have qq27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C.R _ _ _ 1 qq26) (@Eq.refl Bool true)
                            have qq28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ x _ _ _ 1 qq26) rfl
                            have qq29 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C.R 1 (Cash.Proof.pre qq10⁻¹ 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1
                              (Cash.Proof.pre qq10⁻¹ 1 Cash.Proof.eps)))
                            have qq30 := Cash.Proof.hmul _ _ _ _ _ qq8 qq25 (Cash.Proof.mulL _ _ _ _ _ _ qq27 qq28 qq29)
                            have qq31 := Eq.trans (@Cash.Rules.div_rule ℝ qq2 (x + C.R) qq10) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ x _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 x) (@Cash.Proof.normAtom ℝ qq2 C.R) qq6)
                              (@Cash.Proof.normAtom ℝ _ _) (Cash.Proof.mulL _ _ _ _ _ _ qq27 qq28 qq29))
                            have qq32 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre x 1 (Cash.Proof.pre qq10⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq33 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre C.R 1 (Cash.Proof.pre qq10⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq34 := Cash.Proof.both _ _ _ _ _ _ _ qq32 qq33 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                            have qq35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) (Cash.Proof.normNeg _ _ _ qq31 qq34) (@Cash.Proof.azl ℝ _ _)
                            have qq38 := fun (qq1 : ¬0 ≤ (x + C.R) / d) => have qq36 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq35 (Cash.Proof.negLE _ _ _ qq1) :);
                              have qq37 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq30 qq36 qq34 :); (Cash.Proof.hfalse qq37 :)
                            exact Classical.byContradiction qq38)),min_eq_right (by (set_option backward.isDefEq.respectTransparency false in
                                                                                     rename_i qqi1 _
                                                                                     let qq3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                     let qq4 := QPrice.dist p (l C) (r C)
                                                                                     let qq5 := qq4⁻¹
                                                                                     have qq7 := fun (qq2 : 0 < qq5) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq5 _ _ _ _ (@Cash.Proof.normAtom ℝ _ qq5)
                                                                                       (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) qq2
                                                                                     have qq9 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre qq4 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have qq10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq4) qq9
                                                                                     let qq11 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq4 1 Cash.Proof.eps)
                                                                                     have qq12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq3) qq10 (@Cash.Proof.azl ℝ qq3 qq11)
                                                                                     have qq14 := fun (qq8 : qq4 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq12 qq8
                                                                                     have qq15 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq3 qq4))
                                                                                     have qq17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq4 _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq4)
                                                                                       (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq3) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) pos
                                                                                     have qq19 := fun (qq16 : Cash.Proof.Holds Cash.Proof.Kind.ge qq11) => have qq18 := (Cash.Proof.hadd _ _ _ _ _ qq16 qq17
                                                                                       (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) :); (Cash.Proof.hfalse qq18 :)
                                                                                     have qq20 := Or.resolve_right (Or.imp qq7 qq14 (And.left qq15)) qq19
                                                                                     let qq21 := Cash.Proof.pre C.ε 1 Cash.Proof.eps
                                                                                     have qq22 := @Cash.Proof.cLeaf ℝ qq3 qq21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have qq23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 C.ε) qq22
                                                                                     have qq24 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq21)
                                                                                     have qq25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq3) qq23 qq24
                                                                                     have qq26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq25 (@small S C)
                                                                                     let qq27 := Cash.Proof.pre qq5 1 Cash.Proof.eps
                                                                                     have qq28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq27) (@Eq.refl Bool true)
                                                                                     have qq29 := Cash.Proof.preL qq5 _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq21)
                                                                                     have qq30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq29 rfl
                                                                                     let qq31 := Cash.Proof.pre qq5 1 qq21
                                                                                     have qq32 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq27) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq31)
                                                                                     have qq33 := Cash.Proof.hmul _ _ _ _ _ qq20 qq26 (Cash.Proof.mulR _ _ _ _ _ _ qq28 qq30 qq32)
                                                                                     let qq34 := Cash.Proof.pre C.R 1 Cash.Proof.eps
                                                                                     have qq35 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq34) rfl
                                                                                     have qq36 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 2) (@Cash.Proof.normAtom ℝ qq3 C.R) qq35
                                                                                     have qq37 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq34) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq21)
                                                                                     have qq38 := @Cash.Proof.cLeaf ℝ qq3 qq34 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                     have qq39 := @Cash.Proof.cLeaf ℝ qq3 qq21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have qq40 := Cash.Proof.both _ _ _ _ _ _ _ qq38 qq39 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                                                                     have qq41 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq36 qq23 qq37) qq40
                                                                                     have qq42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq4) qq41 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                                                       (@Cash.Proof.aj ℝ _ _ _))
                                                                                     have qq43 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq42 low
                                                                                     have qq44 := @Cash.Proof.preL ℝ _ qq4 Cash.Proof.eps qq27 qq27 1 (@Cash.Proof.epsL ℝ qq3 qq27)
                                                                                     have qq45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq44 (@Eq.refl Bool true)
                                                                                     have qq46 := Cash.Proof.preL C.R _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq27)
                                                                                     have qq47 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) qq46 (@Eq.refl Bool true)
                                                                                     let qq48 := Cash.Proof.pre qq4 1 qq27
                                                                                     let qq49 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq48
                                                                                     let qq50 := Cash.Proof.pre C.R 1 qq27
                                                                                     let qq51 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq50
                                                                                     have qq52 := Cash.Proof.mulL _ _ _ _ _ _ qq45 qq47 (@Cash.Proof.ajs ℝ qq3 qq49 qq51)
                                                                                     have qq53 := Cash.Proof.preR qq5 _ _ _ 1 (@Cash.Proof.epsR ℝ qq3 qq21)
                                                                                     have qq54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq53 rfl
                                                                                     let qq55 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq31
                                                                                     have qq56 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.node qq51 qq49) qq55
                                                                                     have qq57 := Cash.Proof.hmul _ _ _ _ _ qq43 qq20 (Cash.Proof.mulL _ _ _ _ _ _ qq52 qq54 qq56)
                                                                                     have qq58 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq34)
                                                                                     have qq59 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 x) (@Cash.Proof.normAtom ℝ qq3 C.R) qq58
                                                                                     have qq60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq46 rfl
                                                                                     have qq61 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq27)
                                                                                     have qq62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq61 rfl
                                                                                     let qq63 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq50
                                                                                     let qq64 := Cash.Proof.pre x 1 qq27
                                                                                     let qq65 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq64
                                                                                     have qq66 := Cash.Proof.mulL _ _ _ _ _ _ qq60 qq62 (@Cash.Proof.ajs ℝ qq3 qq63 qq65)
                                                                                     have qq67 := Cash.Proof.normMul _ _ _ _ _ qq59 (@Cash.Proof.normAtom ℝ qq3 qq5) qq66
                                                                                     have qq68 := Eq.trans (@Cash.Rules.div_rule ℝ qq3 (x + C.R) qq4) qq67
                                                                                     have qq69 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have qq70 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq3) qq69
                                                                                     have qq71 := Cash.Proof.normSub _ _ _ _ _ qq68 qq70 (@Cash.Proof.left0 ℝ _ qq65 qq63 _ _ _ (@Cash.Proof.ajs ℝ _ qq65 _) (@Cash.Proof.aj ℝ _ _ qq63))
                                                                                     let qq73 := Cash.Proof.node qq55 qq65
                                                                                     have qq74 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq73
                                                                                     have qq75 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq3 qq55 qq65) qq74
                                                                                     have qq76 := @Cash.Proof.aLeaf ℝ qq3 qq50 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     let qq77 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq50
                                                                                     have qq78 := Cash.Proof.left0 _ _ _ _ _ qq76 (@Cash.Proof.aj ℝ qq3 qq77 qq49)
                                                                                     have qq79 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq73) (Cash.Proof.node qq77 qq49)
                                                                                     have qq81 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have qq82 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 x) qq81
                                                                                     have qq83 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 C.R) qq70 (@Cash.Proof.ajs ℝ _ _ _)) qq82
                                                                                       (@Cash.Proof.aj ℝ _ _ _)
                                                                                     have qq84 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq83 (And.right hx)
                                                                                     have qq85 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq61 rfl
                                                                                     have qq86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq27) rfl
                                                                                     let qq87 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq27
                                                                                     have qq88 := Cash.Proof.mulL _ _ _ _ _ _ qq86 qq60 (@Cash.Proof.ajs ℝ qq3 qq87 qq63)
                                                                                     have qq89 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.node qq63 qq87) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq64)
                                                                                     have qq90 := Cash.Proof.hmul _ _ _ _ _ qq84 qq20 (Cash.Proof.mulL _ _ _ _ _ _ qq88 qq85 qq89)
                                                                                     have qq93 := fun (qq91 : qq4 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq12 qq91
                                                                                     have qq95 := @Cash.Proof.cLeaf ℝ qq3 qq48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have qq96 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq4) (@Cash.Proof.normAtom ℝ qq3 qq5) qq45
                                                                                     have qq97 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq48)
                                                                                     have qq98 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq3) (Cash.Proof.normNeg _ _ _ qq96 qq95) qq97
                                                                                     have qq100 := fun (qq94 : qq4 * qq5 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq98 qq94
                                                                                     have qq103 := fun (qq101 : Cash.Proof.Holds Cash.Proof.Kind.eq qq11) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ qq11 _ _ qq101 qq17
                                                                                       (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)))
                                                                                     have qq104 := Or.resolve_left (Or.imp qq93 qq100 (And.right (And.right qq15))) qq103
                                                                                     have qq105 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq90 qq104 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                                                                       (@Cash.Proof.left1 ℝ _ qq63 qq87 _ _ _ (@Cash.Proof.ajs ℝ _ qq87 _) (@Cash.Proof.aj ℝ _ qq63 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                                     have qq106 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have qq107 := @Cash.Proof.cLeaf ℝ qq3 qq64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have qq108 := @Cash.Proof.left1 ℝ _ qq55 qq65 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq64) Cash.Proof.z qq55 qq107 (@Cash.Proof.azr ℝ qq3 qq55)
                                                                                     have qq109 := Cash.Proof.both _ _ _ _ _ _ _ qq106 qq108 (@Cash.Proof.azl ℝ qq3 qq55)
                                                                                     have qq110 := @Cash.Proof.cLeaf ℝ qq3 qq50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have qq111 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq48) qq87 qq49 Cash.Proof.z qq87 qq95 (@Cash.Proof.azl ℝ qq3 qq87)
                                                                                     have qq112 := Cash.Proof.both _ _ _ _ _ _ _ qq110 qq111 (@Cash.Proof.azl ℝ qq3 qq87)
                                                                                     have qq113 := Cash.Proof.both _ _ _ _ _ _ _ qq109 qq112 (@Cash.Proof.aj ℝ qq3 qq55 qq87)
                                                                                     have qq116 := fun (qq1 : ¬(x + C.R) / d ≤ 1) => have qq72 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq71 (Cash.Proof.negLE _ _ _ qq1) :);
                                                                                       have qq80 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq57 qq72 (Cash.Proof.both _ _ _ _ _ _ _ qq75 qq78 qq79) :);
                                                                                       have qq114 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq80 qq105 qq113 :);
                                                                                       have qq115 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq33 qq114 (@Cash.Proof.both ℝ _ _ _ qq55 qq87 _ _ _
                                                                                       (@Cash.Proof.cLeaf ℝ _ qq31 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ qq27 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) :);
                                                                                       (Cash.Proof.hfalse qq115 :)
                                                                                     exact Classical.byContradiction qq116))]
    rw [fc]
    obtain ⟨h1,h2⟩ := b x
    constructor
    · rw [h1,len,td]; (set_option backward.isDefEq.respectTransparency false in
                       rename_i qqi1 _
                       let qq2 := x + C.R
                       let qq3 := qq2 / d * d
                       let qq5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                       let qq6 := QPrice.dist p (l C) (r C)
                       let qq7 := qq6⁻¹
                       let qq8 := Cash.Proof.pre qq7 1 Cash.Proof.eps
                       have qq9 := Cash.Proof.preL C.R _ _ _ 1 (@Cash.Proof.epsL ℝ qq5 qq8)
                       have qq10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq9 (@Eq.refl Bool true)
                       have qq11 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ qq5 qq8)
                       have qq12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq11 rfl
                       have qq13 := @Cash.Proof.ajs ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C.R 1 qq8)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 qq8))
                       have qq14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ x _ _ _ _ (@Cash.Proof.normAtom ℝ _ x) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ qq5 qq7)
                         (Cash.Proof.mulL _ _ _ _ _ _ qq10 qq12 qq13)
                       have qq15 := Eq.trans (@Cash.Rules.div_rule ℝ qq5 qq2 qq6) qq14
                       have qq16 := @Cash.Proof.preR ℝ _ qq6 qq8 Cash.Proof.eps qq8 1 (@Cash.Proof.epsR ℝ qq5 qq8)
                       let qq17 := Cash.Proof.pre qq6 1 Cash.Proof.eps
                       let qq18 := Cash.Proof.pre qq6 1 qq8
                       have qq19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ x qq8 qq17 qq18 1 qq16) (@Eq.refl Bool true)
                       have qq20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C.R _ _ _ 1 qq16) (@Eq.refl Bool true)
                       let qq21 := Cash.Proof.pre x 1 qq18
                       let qq22 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq21
                       let qq23 := Cash.Proof.pre C.R 1 qq18
                       let qq24 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq23
                       have qq25 := Cash.Proof.mulL _ _ _ _ _ _ qq19 qq20 (@Cash.Proof.aj ℝ qq5 qq22 qq24)
                       have qq26 := Cash.Proof.normMul _ _ _ _ _ qq15 (@Cash.Proof.normAtom ℝ qq5 qq6) qq25
                       have qq27 := @Cash.Proof.cLeaf ℝ qq5 qq21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have qq28 := @Cash.Proof.cLeaf ℝ qq5 qq23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       let qq29 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq21
                       let qq30 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq23
                       have qq31 := @Cash.Proof.both ℝ _ qq22 qq24 qq29 qq30 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq27 qq28 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                       let qq32 := Cash.Proof.pre x 1 Cash.Proof.eps
                       let qq33 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq32
                       let qq34 := Cash.Proof.pre C.R 1 Cash.Proof.eps
                       let qq35 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq34
                       have qq36 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 x) (@Cash.Proof.normAtom ℝ qq5 C.R) (@Cash.Proof.ajs ℝ qq5 qq33 qq35)
                       let qq37 := Cash.Proof.node qq29 qq35
                       let qq38 := Cash.Proof.node qq30 qq33
                       have qq39 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq35 qq29) (@Cash.Proof.ajs ℝ qq5 qq33 qq30) (@Cash.Proof.aj ℝ qq5 qq37 qq38)
                       have qq40 := Cash.Proof.normSub _ _ _ _ _ qq36 (Cash.Proof.normNeg _ _ _ qq26 qq31) qq39
                       have qq41 := fun (qq4 : Cash.Proof.cmp Cash.Proof.Kind.gt qq3 qq2) => Cash.Proof.certify _ _ _ _ qq40 qq4
                       have qq43 := @Cash.Proof.cLeaf ℝ qq5 qq34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have qq44 := @Cash.Proof.cLeaf ℝ qq5 qq32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have qq45 := Cash.Proof.both _ _ _ _ _ _ _ qq43 qq44 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                       have qq46 := @Cash.Proof.aj ℝ qq5 qq22 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq34)
                       have qq47 := @Cash.Proof.aj ℝ qq5 qq24 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq32)
                       have qq48 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq22 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq34)) (Cash.Proof.node qq24 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq32))
                       have qq49 := Cash.Proof.normSub _ _ _ _ _ qq26 (Cash.Proof.normNeg _ _ _ qq36 qq45) (Cash.Proof.both _ _ _ _ _ _ _ qq46 qq47 qq48)
                       have qq50 := fun (qq42 : Cash.Proof.cmp Cash.Proof.Kind.gt qq2 qq3) => Cash.Proof.certify _ _ _ _ qq49 qq42
                       have qq53 := @Cash.Proof.cLeaf ℝ qq5 qq17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       let qq54 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq17
                       have qq55 := @Cash.Proof.normNeg ℝ _ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq17) qq54 (@Cash.Proof.normAtom ℝ qq5 qq6) qq53
                       have qq56 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq5) qq55 (@Cash.Proof.azl ℝ qq5 qq54)
                       have qq58 := fun (qq52 : qq6 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq56 qq52
                       have qq60 := @Cash.Proof.cLeaf ℝ qq5 qq18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have qq61 := Cash.Proof.preL qq6 _ _ _ 1 (@Cash.Proof.epsL ℝ qq5 qq8)
                       have qq62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq61 rfl
                       have qq63 := @Cash.Proof.normMul ℝ _ qq6 qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq17) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq8) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq18) (@Cash.Proof.normAtom ℝ qq5 qq6) (@Cash.Proof.normAtom ℝ qq5 qq7) qq62
                       have qq64 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq5) (Cash.Proof.normNeg _ _ _ qq63 qq60) (@Cash.Proof.aj ℝ _ _ _)
                       have qq66 := fun (qq59 : qq6 * qq7 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq64 qq59
                       have qq67 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq5 qq6))
                       have qq69 := @Cash.Proof.cLeaf ℝ qq5 qq17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have qq70 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq6 _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq6) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq5)
                         (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) pos
                       have qq72 := fun (qq68 : Cash.Proof.Holds Cash.Proof.Kind.eq qq54) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq68 qq70 qq69)
                       have qq73 := Or.resolve_left (Or.imp qq58 qq66 (And.right (And.right qq67))) qq72
                       have qq74 := Cash.Proof.preR C.R _ _ _ 1 (@Cash.Proof.epsR ℝ qq5 qq18)
                       have qq75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq74 rfl
                       have qq76 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR ℝ qq5 qq18)
                       have qq77 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq76 rfl
                       have qq78 := @Cash.Proof.mulR ℝ _ qq35 qq33 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq18) qq30 qq29 (Cash.Proof.node qq29 qq30) qq75 qq77 (@Cash.Proof.ajs ℝ qq5 qq30 qq29)
                       have qq79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 qq34) rfl
                       have qq80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 qq32) rfl
                       have qq81 := Cash.Proof.mulR _ _ _ _ _ _ qq79 qq80 (@Cash.Proof.aj ℝ qq5 qq35 qq33)
                       have qq82 := Cash.Proof.heqMul _ _ _ qq73 (Cash.Proof.mulL _ _ _ _ _ _ qq81 qq78 qq39)
                       have qq83 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq21) (@Eq.refl Bool true)
                       have qq84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq34) rfl
                       have qq85 := @Cash.Proof.mulL ℝ _ qq29 qq35 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq22 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq34) (Cash.Proof.node qq22 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq34)) qq83 qq84 qq46
                       have qq86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq23) (@Eq.refl Bool true)
                       have qq87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq32) rfl
                       have qq88 := @Cash.Proof.mulL ℝ _ qq30 qq33 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq24 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq32) (Cash.Proof.node qq24 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq32)) qq86 qq87 qq47
                       have qq89 := Cash.Proof.heqMul _ _ _ qq82 (Cash.Proof.mulL _ _ _ _ _ _ qq85 qq88 qq48)
                       have qq90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq21) rfl
                       have qq91 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq34) rfl
                       have qq92 := @Cash.Proof.mulL ℝ _ qq22 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq34) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq29 qq35 qq37 qq90 qq91 (@Cash.Proof.aj ℝ qq5 qq29 qq35)
                       have qq93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq23) rfl
                       have qq94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq32) rfl
                       have qq95 := @Cash.Proof.mulL ℝ _ qq24 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq32) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq30 qq33 qq38 qq93 qq94 (@Cash.Proof.aj ℝ qq5 qq30 qq33)
                       have qq96 := @Cash.Proof.mulL ℝ _ (Cash.Proof.node qq22 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq34)) (Cash.Proof.node qq24 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq32)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq37 qq38
                         (Cash.Proof.node qq37 qq38) qq92 qq95 (@Cash.Proof.aj ℝ qq5 qq37 qq38)
                       have qq97 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ qq89 qq96) (Cash.Proof.mulL _ _ _ _ _ _ qq85 qq88 qq48)
                       have qq99 := fun (qq51 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node qq37 qq38)) => have qq98 := (Cash.Proof.hadd _ _ _ _ _ qq51 qq97 (@Cash.Proof.both ℝ _ qq37 qq38 _ _ _ _ _
                         (@Cash.Proof.both ℝ _ qq29 qq35 qq22 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq21 _ _ (@Eq.refl Bool true)) qq43 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)) (@Cash.Proof.both ℝ _ qq30 qq33 qq24 _ _ _ _
                         (@Cash.Proof.cLeaf ℝ _ qq23 _ _ (@Eq.refl Bool true)) qq44 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)) (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)) :); (Cash.Proof.hfalse qq98 :)
                       have qq102 := fun (qq1 : ¬qq3 = qq2) => have qq100 := (Or.resolve_left (Or.imp qq41 qq50 (Cash.Proof.neCases _ _ _ qq1)) qq99 :); have qq101 := (Cash.Proof.hadd _ _ _ _ _ qq100 qq82
                         (@Cash.Proof.both ℝ _ _ _ qq37 qq38 _ _ _ (@Cash.Proof.both ℝ _ qq22 _ qq29 qq35 _ _ _ qq27 (@Cash.Proof.cLeaf ℝ _ qq34 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq5 Cash.Proof.z))
                         (@Cash.Proof.both ℝ _ qq24 _ qq30 qq33 _ _ _ qq28 (@Cash.Proof.cLeaf ℝ _ qq32 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)) (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)) :); (Cash.Proof.hfalse qq101 :)
                       exact Classical.byContradiction qq102)
    rw [h2,len,td]; (set_option backward.isDefEq.respectTransparency false in
                     rename_i qqi1 _
                     let qq2 := (1 - (x + C.R) / d) * d
                     let qq3 := d - (x + C.R)
                     let qq5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                     let qq6 := QPrice.dist p (l C) (r C)
                     let qq7 := Cash.Proof.pre C.R 1 Cash.Proof.eps
                     have qq8 := @Cash.Proof.cLeaf ℝ qq5 qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     let qq9 := Cash.Proof.pre x 1 Cash.Proof.eps
                     have qq10 := @Cash.Proof.cLeaf ℝ qq5 qq9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have qq11 := Cash.Proof.both _ _ _ _ _ _ _ qq8 qq10 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                     have qq12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ x _ _ _ _ (@Cash.Proof.normAtom ℝ _ x) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.ajs ℝ _ _ _)) qq11
                     let qq13 := Cash.Proof.pre qq6 1 Cash.Proof.eps
                     let qq14 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq13
                     let qq15 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq7
                     let qq16 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq9
                     have qq17 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq14 qq15) qq16
                     have qq18 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq14 qq15) qq17
                     have qq19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq6) qq12 qq18
                     let qq20 := qq6⁻¹
                     let qq21 := Cash.Proof.pre qq20 1 Cash.Proof.eps
                     have qq22 := Cash.Proof.preL C.R _ _ _ 1 (@Cash.Proof.epsL ℝ qq5 qq21)
                     have qq23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq22 (@Eq.refl Bool true)
                     have qq24 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ qq5 qq21)
                     have qq25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq24 rfl
                     let qq26 := Cash.Proof.pre C.R 1 qq21
                     let qq27 := Cash.Proof.pre x 1 qq21
                     have qq28 := @Cash.Proof.ajs ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq26) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq27)
                     have qq29 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ x _ _ _ _ (@Cash.Proof.normAtom ℝ _ x) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ qq5 qq20)
                       (Cash.Proof.mulL _ _ _ _ _ _ qq23 qq25 qq28)
                     have qq30 := Eq.trans (@Cash.Rules.div_rule ℝ qq5 (x + C.R) qq6) qq29
                     have qq31 := @Cash.Proof.cLeaf ℝ qq5 qq27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have qq32 := @Cash.Proof.cLeaf ℝ qq5 qq26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have qq33 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ qq27) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq26) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq27) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq26) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq31 qq32
                       (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                     have qq34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq5) (Cash.Proof.normNeg _ _ _ qq30 qq33) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                     have qq35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 qq13) (@Eq.refl Bool true)
                     have qq36 := @Cash.Proof.preR ℝ _ qq6 qq21 Cash.Proof.eps qq21 1 (@Cash.Proof.epsR ℝ qq5 qq21)
                     let qq37 := Cash.Proof.pre qq6 1 qq21
                     have qq38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ x qq21 qq13 qq37 1 qq36) (@Eq.refl Bool true)
                     let qq39 := Cash.Proof.pre x 1 qq37
                     let qq40 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq39
                     have qq41 := Cash.Proof.mulL _ _ _ _ _ _ qq35 qq38 (@Cash.Proof.aj ℝ qq5 qq14 qq40)
                     have qq42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL C.R _ _ _ 1 qq36) (@Eq.refl Bool true)
                     let qq43 := Cash.Proof.pre C.R 1 qq37
                     let qq44 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq43
                     have qq45 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq14 qq40) qq44
                     have qq46 := Cash.Proof.normMul _ _ _ _ _ qq34 (@Cash.Proof.normAtom ℝ qq5 qq6) (Cash.Proof.mulL _ _ _ _ _ _ qq41 qq42 qq45)
                     have qq47 := @Cash.Proof.cLeaf ℝ qq5 qq43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have qq48 := @Cash.Proof.cLeaf ℝ qq5 qq13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have qq49 := @Cash.Proof.cLeaf ℝ qq5 qq39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     let qq50 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq39
                     have qq51 := @Cash.Proof.both ℝ _ qq14 qq40 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq13) qq50 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq48 qq49 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                     have qq52 := Cash.Proof.both _ _ _ _ _ _ _ qq51 qq47 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                     have qq53 := Cash.Proof.normSub _ _ _ _ _ qq19 (Cash.Proof.normNeg _ _ _ qq46 qq52) (@Cash.Proof.both ℝ _ _ qq16 _ _ _ _ _ (@Cash.Proof.both ℝ _ qq14 qq15 _ qq50 _ _ _ qq48 (@Cash.Proof.ajs ℝ _ qq15 qq50)
                       (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.ajs ℝ _ qq16 _) (@Cash.Proof.aj ℝ _ _ _))
                     have qq54 := fun (qq4 : Cash.Proof.cmp Cash.Proof.Kind.gt qq2 qq3) => Cash.Proof.certify _ _ _ _ qq53 qq4
                     have qq56 := @Cash.Proof.cLeaf ℝ qq5 qq9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have qq57 := @Cash.Proof.cLeaf ℝ qq5 qq7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have qq58 := Cash.Proof.both _ _ _ _ _ _ _ qq48 qq57 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                     have qq59 := Cash.Proof.both _ _ _ _ _ _ _ qq58 qq56 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                     have qq60 := Cash.Proof.normSub _ _ _ _ _ qq46 (Cash.Proof.normNeg _ _ _ qq19 qq59) (@Cash.Proof.both ℝ _ _ qq44 _ _ _ _ _ (@Cash.Proof.both ℝ _ qq14 qq40 _ _ _ _ _ qq48 (@Cash.Proof.aj ℝ _ qq40 _)
                       (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ qq44 _) (@Cash.Proof.aj ℝ _ _ _))
                     have qq61 := fun (qq55 : Cash.Proof.cmp Cash.Proof.Kind.gt qq3 qq2) => Cash.Proof.certify _ _ _ _ qq60 qq55
                     let qq63 := Cash.Proof.node qq50 qq15
                     let qq64 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq43
                     let qq65 := Cash.Proof.node qq64 qq16
                     have qq68 := fun (qq66 : qq6 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ qq6 _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.normNeg ℝ _ qq6 qq14 _ (@Cash.Proof.normAtom ℝ qq5 qq6) qq48)
                       (@Cash.Proof.azl ℝ _ _)) qq66
                     have qq70 := @Cash.Proof.cLeaf ℝ qq5 qq37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have qq71 := Cash.Proof.preL qq6 _ _ _ 1 (@Cash.Proof.epsL ℝ qq5 qq21)
                     have qq72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq71 rfl
                     have qq73 := @Cash.Proof.normMul ℝ _ qq6 qq20 qq14 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq21) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq37) (@Cash.Proof.normAtom ℝ qq5 qq6) (@Cash.Proof.normAtom ℝ qq5 qq20) qq72
                     have qq74 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq5) (Cash.Proof.normNeg _ _ _ qq73 qq70) (@Cash.Proof.aj ℝ _ _ _)
                     have qq76 := fun (qq69 : qq6 * qq20 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq74 qq69
                     have qq77 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq5 qq6))
                     have qq79 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq5) (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                     have qq80 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq6) qq79 (@Cash.Proof.azr ℝ qq5 qq14)
                     have qq81 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq80 pos
                     have qq82 := @Cash.Proof.cLeaf ℝ qq5 qq13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have qq84 := fun (qq78 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ qq13)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq78 qq81 qq82)
                     have qq85 := Or.resolve_left (Or.imp qq68 qq76 (And.right (And.right qq77))) qq84
                     have qq86 := Cash.Proof.preR C.R _ _ _ 1 (@Cash.Proof.epsR ℝ qq5 qq37)
                     have qq87 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq86 rfl
                     have qq88 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR ℝ qq5 qq37)
                     have qq89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq88 rfl
                     let qq90 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq7
                     let qq91 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq9
                     have qq92 := @Cash.Proof.mulR ℝ _ qq90 qq91 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq37) qq44 qq40 (Cash.Proof.node qq40 qq44) qq87 qq89 (@Cash.Proof.ajs ℝ qq5 qq44 qq40)
                     have qq93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 qq7) rfl
                     have qq94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 qq9) rfl
                     have qq95 := Cash.Proof.mulR _ _ _ _ _ _ qq93 qq94 (@Cash.Proof.aj ℝ qq5 qq90 qq91)
                     have qq96 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq40 qq90) (Cash.Proof.node qq44 qq91)
                     have qq97 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq90 qq40) (@Cash.Proof.ajs ℝ qq5 qq91 qq44) qq96
                     have qq98 := Cash.Proof.heqMul _ _ _ qq85 (Cash.Proof.mulL _ _ _ _ _ _ qq95 qq92 qq97)
                     have qq99 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq39) (@Eq.refl Bool true)
                     have qq100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq7) rfl
                     have qq101 := @Cash.Proof.mulL ℝ _ qq40 qq90 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq50 qq15 qq63 qq99 qq100 (@Cash.Proof.aj ℝ qq5 qq50 qq15)
                     have qq102 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq43) (@Eq.refl Bool true)
                     have qq103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq9) rfl
                     have qq104 := @Cash.Proof.mulL ℝ _ qq44 qq91 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq64 qq16 qq65 qq102 qq103 (@Cash.Proof.aj ℝ qq5 qq64 qq16)
                     have qq105 := @Cash.Proof.mulL ℝ _ (Cash.Proof.node qq40 qq90) (Cash.Proof.node qq44 qq91) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq63 qq65 (Cash.Proof.node qq63 qq65) qq101 qq104 (@Cash.Proof.aj ℝ qq5 qq63 qq65)
                     have qq106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq39) rfl
                     have qq107 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq7) rfl
                     have qq108 := @Cash.Proof.mulL ℝ _ qq50 qq15 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq40 qq90 (Cash.Proof.node qq40 qq90) qq106 qq107 (@Cash.Proof.aj ℝ qq5 qq40 qq90)
                     have qq109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq43) rfl
                     have qq110 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq9) rfl
                     have qq111 := @Cash.Proof.mulL ℝ _ qq64 qq16 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq44 qq91 (Cash.Proof.node qq44 qq91) qq109 qq110 (@Cash.Proof.aj ℝ qq5 qq44 qq91)
                     have qq112 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ qq98 qq105) (Cash.Proof.mulL _ _ _ _ _ _ qq108 qq111 qq96)
                     have qq114 := fun (qq62 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node qq63 qq65)) => have qq113 := (Cash.Proof.hadd _ _ _ _ _ qq62 qq112 (@Cash.Proof.both ℝ _ qq63 qq65 _ _ _ _ _
                       (@Cash.Proof.both ℝ _ qq50 qq15 qq40 qq90 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq39 _ _ (@Eq.refl Bool true)) qq57 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)) (@Cash.Proof.both ℝ _ qq64 qq16 qq44 qq91 _ _ _
                       (@Cash.Proof.cLeaf ℝ _ qq43 _ _ (@Eq.refl Bool true)) qq56 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)) (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)) :); (Cash.Proof.hfalse qq113 :)
                     have qq117 := fun (qq1 : ¬qq2 = qq3) => have qq115 := (Or.resolve_left (Or.imp qq54 qq61 (Cash.Proof.neCases _ _ _ qq1)) qq114 :); have qq116 := (Cash.Proof.hadd _ _ _ _ _ qq115 (Cash.Proof.heqMul _ _ _ qq98 qq105)
                       (@Cash.Proof.both ℝ _ _ _ qq63 qq65 _ _ _ (@Cash.Proof.both ℝ _ qq40 qq90 qq50 qq15 _ _ _ qq49 qq8 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)) (@Cash.Proof.both ℝ _ qq44 qq91 qq64 qq16 _ _ _ qq47 qq10
                       (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)) (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)) :); (Cash.Proof.hfalse qq116 :)
                     exact Classical.byContradiction qq117)

  have move (x) (hx : C.Ready x) :
      Q.d (f x) (.inl (C.name x)) ≤ C.shift n := by
    by_cases h : x ∈ range S.core
    swap
    · unfold f; rwa [if_neg h,Q.d_self]
    obtain ⟨y,rfl⟩ := h
    let z : C.H := ⟨y,hx (mem_range_self _)⟩
    change Q.d (f (S.core z)) (.inl (C.name (S.core z))) ≤ _
    rw [C.name_core _ z.property]
    refine le_of_sq_le_sq ((line_stable Q hl
      (line _ ⟨(C.lo z).le,(C.hi z).le⟩) (ηpos n).le
      (by rw [ext]; exact hp.left z)
      (by rw [ext,ext]; exact hp.right z)).trans ?_) hs

    have hn : η n ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by (set_option backward.isDefEq.respectTransparency false in
                                                                 let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                 have qq3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                                                 have qq4 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                                                 have qq5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Nat.cast n)) qq3 qq4
                                                                 have qq6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq5 (@Cash.Rules.natNonneg ℝ qq2 n)
                                                                 have qq7 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have qq8 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                                                 have qq9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2
                                                                   (Nat.cast n)) (@Cash.Proof.normOne ℝ qq2) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                                   (@Cash.Proof.azl ℝ qq2 Cash.Proof.z))) (Cash.Proof.right0 _ _ _ _ _ qq7 qq8)
                                                                 have qq11 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have qq13 := fun (qq1 : ¬1 ≤ N n) => have qq10 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq9 (Cash.Proof.negLE _ _ _ qq1) :);
                                                                   (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq6 qq10 qq11) :)
                                                                 exact Classical.byContradiction qq13)))
    rw [len,show C.shift n ^ 2 = (10*C.R)^2 * η n by unfold shift η; ring]
    exact mul_le_mul_of_nonneg_right (by (set_option backward.isDefEq.respectTransparency false in
                                          rename_i qqi1 _
                                          have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                          let qq4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                          let qq5 := Cash.Proof.pre (η n) 1 Cash.Proof.eps
                                          have qq6 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have qq7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 (η n)) qq6
                                          have qq8 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq5)
                                          have qq9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq4) qq7 qq8
                                          have qq10 := @Cash.Proof.certify _ qq4 Cash.Proof.Kind.ge _ _ _ qq9 hn
                                          have qq11 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                          have qq12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq4 2) qq11
                                          let qq13 := Cash.Proof.pre C.R 1 Cash.Proof.eps
                                          have qq14 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq13) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                          have qq15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 C.R) qq12 qq14
                                          have qq16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq15 (@big S C)
                                          have qq17 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨194, 0, 0⟩) (⟨0, 388, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                          have qq18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨194, 0, 0⟩) (⟨194, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq13) rfl
                                          have qq19 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 388, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨194, 0, 0⟩ qq13)
                                          have qq20 := Cash.Proof.hmul _ _ _ _ _ qq16 (@Cash.Proof.hpos ℝ qq4 (⟨194, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq17 qq18 qq19)
                                          have qq21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨387, 0, 0⟩) (⟨387, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                          have qq22 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq4 (⟨387, 0, 0⟩) rfl) qq21
                                          have qq23 := @Cash.Proof.aLeaf ℝ qq4 Cash.Proof.eps (⟨0, 388, 0⟩) (⟨387, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have qq24 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨194, 0, 0⟩ qq13)
                                          have qq25 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq20 qq22 (Cash.Proof.left0 _ _ _ _ _ qq23 qq24)
                                          let qq26 := QPrice.dist p (l C) (r C)
                                          let qq27 := Cash.Proof.pre qq26 1 Cash.Proof.eps
                                          have qq28 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq27) (@Eq.refl Bool true)
                                          have qq29 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq4 2) (@Cash.Proof.normAtom ℝ qq4 qq26) qq28
                                          let qq30 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq27
                                          have qq31 := @Cash.Proof.ajs ℝ qq4 qq30 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq5)
                                          have qq32 := Cash.Proof.normAdd _ _ _ _ _ qq29 (@Cash.Proof.normAtom ℝ qq4 (η n)) qq31
                                          have qq33 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq13) rfl
                                          have qq34 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq4 10) (@Cash.Proof.normAtom ℝ qq4 C.R) qq33
                                          have qq35 := Cash.Proof.preB C.R _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)
                                          have qq36 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) qq35 rfl
                                          have qq37 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ qq34) qq36
                                          let qq38 := Cash.Proof.pre C.R 2 Cash.Proof.eps
                                          have qq39 := @Cash.Proof.cLeaf ℝ qq4 qq38 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
                                          have qq40 := Cash.Proof.normSub _ _ _ _ _ qq32 (Cash.Proof.normNeg _ _ _ qq37 qq39) (@Cash.Proof.left1 ℝ _ _ qq30 _ _ _ (@Cash.Proof.aj ℝ _ qq30 _) (@Cash.Proof.aj ℝ _ _ _))
                                          have qq43 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq13) rfl
                                          have qq44 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq4 3) (@Cash.Proof.normAtom ℝ qq4 C.R) qq43
                                          have qq45 := @Cash.Proof.cLeaf ℝ qq4 qq27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          let qq46 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq27
                                          have qq47 := @Cash.Proof.normNeg ℝ _ qq26 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq27) qq46 (@Cash.Proof.normAtom ℝ qq4 qq26) qq45
                                          have qq48 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨3, 0, 0⟩ qq13) qq46
                                          have qq49 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq44 qq47 qq48) high
                                          have qq50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq27) (@Eq.refl Bool true)
                                          have qq51 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨2, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq13) rfl
                                          let qq52 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq27
                                          have qq53 := @Cash.Proof.aj ℝ qq4 qq52 (Cash.Proof.leaf ⟨6, 0, 0⟩ qq13)
                                          have qq54 := Cash.Proof.hmul _ _ _ _ _ qq49 (@Cash.Proof.hpos ℝ qq4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq50 qq51 qq53)
                                          have qq55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                          have qq56 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq4 (⟨2, 0, 0⟩) rfl) qq55
                                          have qq57 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq13)
                                          have qq58 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq56 qq16 (Cash.Proof.right0 _ _ _ _ _ qq11 qq57)
                                          have qq59 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                          have qq60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq13) rfl
                                          have qq61 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ qq13)
                                          have qq62 := Cash.Proof.hmul _ _ _ _ _ qq16 (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq59 qq60 qq61)
                                          have qq63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq13) rfl
                                          have qq64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq35 rfl
                                          have qq65 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq13) (Cash.Proof.leaf ⟨1, 0, 1⟩ qq38)
                                          have qq66 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq58 qq62 (Cash.Proof.mulR _ _ _ _ _ _ qq63 qq64 qq65)
                                          have qq67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨200, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq38) rfl
                                          have qq68 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨200, 0, 0⟩) (⟨0, 200, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq13) rfl
                                          let qq69 := Cash.Proof.leaf ⟨100, 0, 0⟩ qq38
                                          have qq70 := @Cash.Proof.aj ℝ qq4 qq69 (Cash.Proof.leaf ⟨0, 200, 0⟩ qq13)
                                          have qq71 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq66 (@Cash.Proof.hpos ℝ qq4 (⟨200, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq67 qq68 qq70)
                                          have qq72 := @Cash.Proof.aLeaf ℝ qq4 qq13 (⟨6, 0, 0⟩) (⟨0, 200, 0⟩) (⟨0, 194, 0⟩) rfl
                                          have qq73 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node qq52 qq69) (Cash.Proof.leaf ⟨0, 194, 0⟩ qq13)
                                          have qq74 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq4 qq52 qq69) qq72 qq73
                                          have qq75 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq54 qq71 qq74
                                          have qq76 := @Cash.Proof.cLeaf ℝ qq4 qq13 (⟨194, 0, 0⟩) (⟨0, 194, 0⟩) rfl
                                          have qq77 := @Cash.Proof.cLeaf ℝ qq4 qq27 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                          have qq78 := @Cash.Proof.cLeaf ℝ qq4 qq38 (⟨0, 100, 0⟩) (⟨100, 0, 0⟩) rfl
                                          have qq79 := @Cash.Proof.both ℝ _ qq30 (Cash.Proof.leaf ⟨0, 100, 0⟩ qq38) qq52 qq69 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq77 qq78 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                          have qq80 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq5))
                                          have qq81 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq79 qq80) qq76 qq80
                                          have qq83 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have qq84 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have qq85 := Cash.Proof.both _ _ _ _ _ _ _ qq83 qq84 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                          have qq87 := fun (qq1 : ¬2 * d + η n ≤ (10 * C.R) ^ 2) => have qq41 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq40 (Cash.Proof.negLE _ _ _ qq1) :);
                                            have qq42 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq25 qq41 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                            (@Cash.Proof.aj ℝ _ _ _)) :); have qq82 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq42 qq75 qq81 :);
                                            have qq86 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq10 qq82 qq85 :); (Cash.Proof.hfalse qq86 :)
                                          exact Classical.byContradiction qq87)) (ηpos n).le

  refine ⟨q.pull f, ?_,?_,?_⟩
  · intro x y hx hy
    rw [QPrice.pull_dist,eqd,← ext]
    apply (pair_diff _ Q.d_comm Q.d_triangle ..).trans
    exact (add_le_add (move x hx) (move y hy)).trans_eq (two_mul _).symm
  · intro D X _ L T g hg
    have real (M : Layout C.Site X) : q.real (M.map Sum.inl) T = p.real M T :=
      congrArg (WithBot.unbotD 0) (e M T)
    rw [QPrice.pull_real,QPrice.pull_real,← real]
    simp only [← Layout.map_comp]
    exact q.move_le _ _ _ _ (by rw [eqd]; exact fun i _ => move _ (hg i))
  · intro _ x hx y hy
    rw [QPrice.pull_dist,eqd,line_dist Q hl (line x hx) (line y hy),
      add_sub_add_right_eq_sub,Real.dist_eq]


end Chart
end OAI.NumberTheory.RankCircuits.PF
