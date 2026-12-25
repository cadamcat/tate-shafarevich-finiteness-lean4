-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.PF.Protocol
public import OAI.NumberTheory.RankCircuits.QPrice.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

structure Market (V S : Type) extends Tune V where
  ultra : Ultrafilter ℕ
  ρ : ℕ → ℝ
  ρpos : ∀ n, 0 < ρ n
  ρsmall : Filter.Tendsto ρ ultra (nhds 0)
  inc : V → S
  split : ∃ r, r ∘ inc = id

variable {V S A X Y Z K : Type} [Field K]

def Admits (v : AbsoluteValue K ℝ) (χ : K →+ UnitAddCircle) (β : ℝ) : Prop :=
  ∀ z, ‖χ z‖ ≤ exp β * v z

structure Session (P : Market V S) (K : Type) [Field K] where
  v : AbsoluteValue K ℝ
  na : Bool
  k : ℝ
  knn : 0 ≤ k
  kle : k ≤ P.μ
  nat : na = true → ∀ n : ℕ, v n ≤ 1
  arch : na = false → ∀ n : ℕ, v n = n
  test : ∃ χ : K →+ UnitAddCircle, Admits v χ 0 ∧ 1/8 < ‖χ 1‖

lemma log2pos : 0 < log 2 := Real.log_pos (by (set_option backward.isDefEq.respectTransparency false in
                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                               let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                               have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                               have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q4
                                               have q6 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q5 q6
                                               have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q11 := fun (q1 : @Not (@LT.lt ℝ _ 1 2)) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :); have q10 := (Cash.Proof.hadd _ _ _ _ _ q8
                                                 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q9 :); (Cash.Proof.hfalse q10 :)
                                               exact Classical.byContradiction q11))

def bits (X : Type) : ℕ := Nat.clog 2 (Nat.card X)

def fmt (X : Type) : ℝ := log (Nat.card X)

lemma card_le_bits (X : Type) [Fintype X] : Fintype.card X ≤ 2 ^ bits X := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.le_pow_clog (by decide) _


lemma fmt_nonneg (X : Type) : 0 ≤ fmt X := by
  unfold fmt
  rcases Nat.eq_zero_or_pos (Nat.card X) with h|h
  · simp [h]
  exact Real.log_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                             let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                             have q3 := @Cash.Proof.normAtom ℝ q2 (Nat.cast (Nat.card X))
                             have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast (Nat.card X)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q5 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (Nat.card X)) 1 Cash.Proof.eps))
                             have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q3 q4) q5
                             have q8 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                             have q9 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q2) (@Cash.Proof.normOne ℝ q2) q8
                             have q10 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q11 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q9 q10
                             have q12 := Cash.Proof.normSub _ _ _ _ _ q3 q11 (@Cash.Proof.ajs ℝ _ _ _)
                             have q13 := @Cash.Proof.sendGap ℝ q2 ℕ (Cash.embeddingNat ℝ) 0 (Nat.card X) rfl h
                             have q15 := fun (q1 : @Not (@LE.le ℝ _ 1 (Nat.cast (Nat.card X)))) => have q7 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q6 (Cash.Proof.negLE _ _ _ q1) :); have q14 := (Cash.Proof.hadd _ _ _ _ _ q7
                               (Cash.Proof.certify _ _ _ _ q12 q13) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q10 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q14 :)
                             exact Classical.byContradiction q15))

lemma bits_le (X : Type) : (bits X : ℝ) * log 2 ≤ 2 * fmt X := by
  rcases le_or_gt (Nat.card X) 1 with hx | hx
  · have : bits X ≤ 0 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by simpa)
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     let q5 := Cash.Proof.pre (fmt X) 1 Cash.Proof.eps
     have q6 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
     have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (fmt X)) q4 q6
     have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (fmt_nonneg X)
     have q9 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
     have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast (bits X)) _ _ _ 1 q9) rfl
     have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast (bits X))) (@Cash.Proof.normAtom ℝ q3 (log 2)) q10
     have q12 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q5) rfl
     have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 (fmt X)) q12
     have q14 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q15 := Cash.Proof.normSub _ _ _ _ _ q11 (Cash.Proof.normNeg _ _ _ q13 q14) (@Cash.Proof.aj ℝ _ _ _)
     have q17 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
     have q18 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Nat.cast (bits X)) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))
     have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q18 (@Eq.refl Bool true)
     have q20 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Nat.cast (bits X)) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
     have q22 := @Cash.Proof.sendCmp ℝ q3 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge (bits X) 0 this
     have q23 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast (bits X)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast (bits X))) q23
     have q25 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (bits X)) 1 Cash.Proof.eps))
     have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNatZero ℝ q3) q24 q25
     have q27 := Cash.Proof.heq _ _ (@Cash.Proof.certify ℝ _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast (bits X))) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3)
       (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ _ _)) (Cash.Proof.certify _ _ _ _ q26 q22) q23
     have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q18 rfl
     have q29 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q27 q10) q28
     have q31 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q33 := fun (q1 : ¬Nat.cast (bits X) * log 2 ≤ 2 * fmt X) => have q16 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q15 (Cash.Proof.negLE _ _ _ q1) :); have q21 := (Cash.Proof.hmul _ _ _ _ _ q16 (@Cash.Proof.hpos ℝ q3
       (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q19 q17 q20) :); have q30 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q21 q29 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
       (@Cash.Proof.azl ℝ _ _)) :); have q32 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q30 q31 :); (Cash.Proof.hfalse q32 :)
     exact Classical.byContradiction q33)
  have hlo : log 2 ≤ fmt X := Real.log_le_log (by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                   have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                   have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q4
                                                   have q6 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                                   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q5 q6
                                                   have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                   have q10 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q9
                                                   have q11 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q13 := fun (q1 : @Not (@LT.lt ℝ _ 0 2)) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :);
                                                     have q12 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q10 q11 :); (Cash.Proof.hfalse q12 :)
                                                   exact Classical.byContradiction q13)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                              let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                              have q4 := @Cash.Proof.normAtom ℝ q3 (Nat.cast (Nat.card X))
                                                                                              have q5 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast (Nat.card X)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                              have q6 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast
                                                                                                (Nat.card X)) 1 Cash.Proof.eps))
                                                                                              have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (Cash.Proof.normNeg _ _ _ q4 q5) q6
                                                                                              have q9 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                              have q10 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNat ℝ q3 1) (@Cash.Proof.normOne ℝ q3) q9
                                                                                              have q11 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                              have q12 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 1) Cash.Proof.eps) _ _ q10 q11
                                                                                              have q13 := Cash.Proof.normSub _ _ _ _ _ q4 q12 (@Cash.Proof.ajs ℝ _ _ _)
                                                                                              have q14 := @Cash.Proof.sendGap ℝ q3 ℕ (Cash.embeddingNat ℝ) 1 (Nat.card X) rfl hx
                                                                                              have q16 := fun (q1 : @Not (@LE.le ℝ _ 2 (Nat.cast (Nat.card X)))) => have q8 := (@Cash.Proof.certify _ q3 Cash.Proof.Kind.gt _ _ _ q7
                                                                                                (Cash.Proof.negLE _ _ _ q1) :); have q15 := (Cash.Proof.hadd _ _ _ _ _ q8 (Cash.Proof.certify _ _ _ _ q13 q14)
                                                                                                (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q11 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q15 :)
                                                                                              exact Classical.byContradiction q16))
  let b := ⌈fmt X / log 2⌉₊
  have he : fmt X ≤ b * log 2 := by (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                     have q4 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps)
                                     have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (fmt X) _ _ _ 1 q4) rfl
                                     have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (fmt X)) (@Cash.Proof.normAtom ℝ q3 ((log 2)⁻¹)) q5
                                     have q7 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (fmt X) (log 2)) q6
                                     let q8 := Cash.Proof.pre (fmt X) 1 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps)
                                     have q9 := @Cash.Proof.cLeaf ℝ q3 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     let q10 := fmt X / log 2
                                     let q11 : ℝ := Int.cast ⌈q10⌉
                                     let q12 := Cash.Proof.pre q11 1 Cash.Proof.eps
                                     have q13 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                                     have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q11) (Cash.Proof.normNeg _ _ _ q7 q9) q13
                                     have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 (And.left (Cash.Rules.realCeil q10))
                                     let q16 := max q11 0
                                     have q17 := @And.left (q11 ≤ q16) (0 ≤ q16 ∧ (q16 = q11 ∨ q16 = 0)) (@Cash.Rules.max_rule ℝ q3 q11 0)
                                     have q18 := @Cash.Proof.cLeaf ℝ q3 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                     have q20 := @Cash.Proof.normNeg ℝ _ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) q19 (@Cash.Proof.normAtom ℝ q3 q11) q18
                                     let q21 := Cash.Proof.pre q16 1 Cash.Proof.eps
                                     let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
                                     have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q16) q20 (@Cash.Proof.aj ℝ q3 q22 q19)
                                     have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 q17
                                     have q25 := Eq.trans (Cash.Rules.realNCeil q10) (@Eq.trans ℝ _ q16 q22 (@Cash.Rules.castIntToNat ℝ _ _) (@Cash.Proof.normAtom ℝ q3 q16))
                                     have q26 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
                                     have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q16 _ _ _ 1 q26) (@Eq.refl Bool true)
                                     have q28 := Cash.Proof.normMul _ _ _ _ _ q25 (@Cash.Proof.normAtom ℝ q3 (log 2)) q27
                                     have q29 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q16 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (fmt X)) (Cash.Proof.normNeg _ _ _ q28 q29) (@Cash.Proof.aj ℝ _ _ _)
                                     have q34 := fun (q32 : 0 < (log 2)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ((log 2)⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _
                                       (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q32
                                     have q36 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (log 2)) q36
                                     have q38 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))
                                     have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q37 q38
                                     have q41 := fun (q35 : log 2 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q39 q35
                                     have q42 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 (log 2)))
                                     have q44 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (log 2)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3)
                                       (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) log2pos
                                     have q45 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q47 := fun (q43 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q43 q44 q45)
                                     have q48 := Or.resolve_right (Or.imp q34 q41 (And.left q42)) q47
                                     have q49 := Cash.Proof.preL q16 _ _ _ 1 (Cash.Proof.preL (log 2) _ _ _ 1 q4)
                                     have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q49 (@Eq.refl Bool true)
                                     let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                     let q52 := Cash.Proof.pre q16 1 (Cash.Proof.pre (log 2) 1 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps))
                                     let q53 := Cash.Proof.leaf ⟨0, 1, 0⟩ q52
                                     have q54 := Cash.Proof.mulL _ _ _ _ _ _ q5 q50 (@Cash.Proof.aj ℝ q3 q51 q53)
                                     have q58 := fun (q56 : log 2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q39 q56
                                     have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (log 2) _ _ _ 1 q4) rfl
                                     have q61 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (log 2)) (@Cash.Proof.normAtom ℝ q3 ((log 2)⁻¹)) q60
                                     have q62 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log 2) 1 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q63 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log 2) 1 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps)))
                                     have q64 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q61 q62) q63
                                     have q66 := fun (q59 : log 2 * (log 2)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q64 q59
                                     have q69 := fun (q67 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q67 q44 q45)
                                     have q70 := Or.resolve_left (Or.imp q58 q66 (And.right (And.right q42))) q69
                                     have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q21) (@Eq.refl Bool true)
                                     have q72 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (log 2) 1 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps))
                                     have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q16 _ _ _ 1 q72) (@Eq.refl Bool true)
                                     have q74 := Cash.Proof.mulL _ _ _ _ _ _ q71 q73 (@Cash.Proof.aj ℝ q3 q22 q53)
                                     have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q21) (@Eq.refl Bool true)
                                     have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q52) (@Eq.refl Bool true)
                                     have q77 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q21) (Cash.Proof.leaf ⟨1, 0, 0⟩ q52)
                                     have q78 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q70 q74) (Cash.Proof.mulL _ _ _ _ _ _ q75 q76 q77)
                                     have q79 := @Cash.Proof.cLeaf ℝ q3 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q80 := @Cash.Proof.cLeaf ℝ q3 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q81 := @Cash.Proof.left0 ℝ _ q22 q19 (Cash.Proof.leaf ⟨0, 1, 0⟩ q21) Cash.Proof.z q19 q80 (@Cash.Proof.azl ℝ q3 q19)
                                     have q82 := Cash.Proof.both _ _ _ _ _ _ _ q81 q79 (@Cash.Proof.azr ℝ q3 q19)
                                     have q83 := Cash.Proof.left1 _ _ _ _ _ q82 (@Cash.Proof.aj ℝ q3 q51 q19)
                                     have q86 := fun (q1 : ¬fmt X ≤ Nat.cast b * log 2) => have q31 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q30 (Cash.Proof.negLE _ _ _ q1) :);
                                       have q55 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 (Cash.Proof.hmul _ _ _ _ _ q31 q48 q54) (@Cash.Proof.right1 ℝ _ q51 q53 _ _ _ (@Cash.Proof.aj ℝ _ _ q53) (@Cash.Proof.aj ℝ _ q51 _)) :);
                                       have q84 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q55 q78 q83 :); have q85 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15 q84 (@Cash.Proof.both ℝ _ _ _ q51 q19 _ _ _
                                       (@Cash.Proof.cLeaf ℝ _ q8 _ _ (@Eq.refl Bool true)) q18 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q85 :)
                                     exact Classical.byContradiction q86)
  have h := Real.exp_le_exp.mpr he
  rw [fmt, Real.exp_log (by (set_option backward.isDefEq.respectTransparency false in
                             let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                             have q3 := @Cash.Proof.normAtom ℝ q2 (Nat.cast (Nat.card X))
                             have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast (Nat.card X)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q5 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (Nat.card X)) 1 Cash.Proof.eps))
                             have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q3 q4) q5
                             have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                             have q9 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q8
                             have q10 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q11 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNat ℝ q2 1) (@Cash.Proof.normOne ℝ q2) q10
                             have q12 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                             have q13 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 1) Cash.Proof.eps) _ _ q11 q12
                             have q14 := Cash.Proof.normSub _ _ _ _ _ q3 q13 (@Cash.Proof.ajs ℝ _ _ _)
                             have q15 := @Cash.Proof.sendGap ℝ q2 ℕ (Cash.embeddingNat ℝ) 1 (Nat.card X) rfl hx
                             have q16 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q9 (Cash.Proof.certify _ _ _ _ q14 q15) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q12 (@Cash.Proof.azl ℝ _ _))
                             have q17 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast (Nat.card X)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q19 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast (Nat.card X)))) => have q7 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 (Cash.Proof.negLT _ _ _ q1) :);
                               have q18 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q16 q17 :); (Cash.Proof.hfalse q18 :)
                             exact Classical.byContradiction q19)), Real.exp_nat_mul, Real.exp_log (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                        let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                                        have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                        have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q4
                                                                                                        have q6 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                                                                                        have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q5 q6
                                                                                                        have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                                        have q10 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q9
                                                                                                        have q11 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                        have q13 := fun (q1 : @Not (@LT.lt ℝ _ 0 2)) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7
                                                                                                          (Cash.Proof.negLT _ _ _ q1) :); have q12 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q10 q11 :); (Cash.Proof.hfalse q12 :)
                                                                                                        exact Classical.byContradiction q13))] at h
  have : bits X ≤ b := (Nat.clog_le_iff_le_pow (by decide)).mpr (by exact_mod_cast h)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (bits X)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q6 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log 2)) q6
   have q8 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))
   have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q7 q8
   have q11 := fun (q4 : log 2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q9 q4
   have q13 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps)
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (log 2) _ _ _ 1 q13) rfl
   have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (log 2)) (@Cash.Proof.normAtom ℝ q5 ((log 2)⁻¹)) q14
   have q16 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log 2) 1 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q15 q16) (@Cash.Proof.aj ℝ _ _ _)
   have q19 := fun (q12 : log 2 * (log 2)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q17 q12
   have q20 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 (log 2)))
   have q22 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (log 2)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ _ _))
     (@Cash.Proof.azr ℝ _ _)) log2pos
   have q23 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q25 := fun (q21 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q21 q22 q23)
   have q26 := Or.resolve_left (Or.imp q11 q19 (And.right (And.right q20))) q25
   let q27 := Cash.Proof.pre (fmt X) 1 Cash.Proof.eps
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q27) rfl
   have q29 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (log 2) 1 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps))
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (fmt X) _ _ _ 1 q29) (@Eq.refl Bool true)
   let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
   let q32 := Cash.Proof.pre (fmt X) 1 (Cash.Proof.pre (log 2) 1 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps))
   have q33 := @Cash.Proof.ajs ℝ q5 q31 (Cash.Proof.leaf ⟨0, 1, 0⟩ q32)
   have q34 := Cash.Proof.heqMul _ _ _ q26 (Cash.Proof.mulL _ _ _ _ _ _ q28 q30 q33)
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (fmt X) _ _ _ 1 q13) rfl
   have q36 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (fmt X)) (@Cash.Proof.normAtom ℝ q5 ((log 2)⁻¹)) q35
   have q37 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (fmt X) (log 2)) q36
   let q38 := Cash.Proof.pre (fmt X) 1 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps)
   have q39 := @Cash.Proof.cLeaf ℝ q5 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q40 := fmt X / log 2
   let q41 : ℝ := Int.cast ⌈q40⌉
   let q42 := Cash.Proof.pre q41 1 Cash.Proof.eps
   let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ q42
   have q44 := @Cash.Proof.ajs ℝ q5 q43 (Cash.Proof.leaf ⟨0, 1, 0⟩ q38)
   have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q41) (Cash.Proof.normNeg _ _ _ q37 q39) q44
   have q46 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q45 (And.left (Cash.Rules.realCeil q40))
   have q47 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps)
   have q48 := Cash.Proof.preL (fmt X) _ _ _ 1 (Cash.Proof.preR (log 2) _ _ _ 1 q47)
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q48 (@Eq.refl Bool true)
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB (fmt X) _ _ _ 1 1 q47) rfl
   let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ q32
   let q52 := Cash.Proof.pre (fmt X) 2 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps)
   have q53 := @Cash.Proof.aj ℝ q5 q51 (Cash.Proof.leaf ⟨0, 1, 0⟩ q52)
   have q54 := @Cash.Proof.preR ℝ _ (log 2) q42 Cash.Proof.eps q42 1 (@Cash.Proof.epsR ℝ q5 q42)
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q54 (@Eq.refl Bool true)
   have q56 := Cash.Proof.preR (fmt X) _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q42)
   have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 (@Eq.refl Bool true)
   let q58 := Cash.Proof.pre (log 2) 1 q42
   let q59 := Cash.Proof.pre (fmt X) 1 q42
   have q60 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q58) (Cash.Proof.leaf ⟨1, 0, 0⟩ q59)
   have q61 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q49 q50 q53) (Cash.Proof.mulR _ _ _ _ _ _ q55 q57 q60) (@Cash.Proof.both ℝ _ q51 _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ q51 _) (@Cash.Proof.aj ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ _))
   have q62 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q31 _ _ (@Cash.Proof.normAtom ℝ q5 (fmt X)) q7 (@Cash.Proof.ajs ℝ _ q31 _)) hlo
   have q63 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q63) rfl
   have q65 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 (log 2)) q64
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q27) rfl
   have q67 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 (fmt X)) q66
   have q68 := @Cash.Proof.cLeaf ℝ q5 q27 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q69 := Cash.Proof.normSub _ _ _ _ _ q65 (Cash.Proof.normNeg _ _ _ q67 q68) (@Cash.Proof.aj ℝ _ _ _)
   have q72 := Eq.trans (Cash.Rules.realNCeil q40) (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntToNat ℝ _ _) (@Cash.Proof.normAtom ℝ _ _))
   have q73 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q74 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q73
   let q75 := max q41 0
   let q76 := Cash.Proof.pre q75 1 Cash.Proof.eps
   have q77 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q76) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
   have q78 := @Cash.Proof.sendCmp ℝ q5 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge (bits X) b this
   have q79 := Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q72 q74 q77) q78
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q63) rfl
   have q81 := @Cash.Proof.preR ℝ _ (log 2) q76 Cash.Proof.eps q76 1 (@Cash.Proof.epsR ℝ q5 q76)
   have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 (@Eq.refl Bool true)
   let q83 := Cash.Proof.pre q2 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
   let q84 := Cash.Proof.leaf ⟨0, 1, 0⟩ q83
   let q85 := Cash.Proof.pre (log 2) 1 q76
   have q86 := @Cash.Proof.aj ℝ q5 q84 (Cash.Proof.leaf ⟨1, 0, 0⟩ q85)
   have q87 := Cash.Proof.hmul _ _ _ _ _ q79 q22 (Cash.Proof.mulL _ _ _ _ _ _ q80 q82 q86)
   have q88 := Cash.Proof.normAdd _ _ _ _ _ q37 (@Cash.Proof.normOne ℝ q5) (@Cash.Proof.ajs ℝ _ _ _)
   have q89 := @Cash.Proof.cLeaf ℝ q5 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q90 := @Cash.Proof.normNeg ℝ _ q41 q43 (Cash.Proof.leaf ⟨0, 1, 0⟩ q42) (@Cash.Proof.normAtom ℝ q5 q41) q89
   have q91 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q38)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q42)
   have q92 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q88 q90 q91) (And.right (Cash.Rules.realCeil q40))
   have q93 := Cash.Proof.hadd _ _ _ _ _ q22 q62 (@Cash.Proof.right0 ℝ _ _ q31 _ _ q31 q6 (@Cash.Proof.azl ℝ _ q31))
   have q94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q56 rfl
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB (fmt X) _ _ _ 1 1 q47) rfl
   let q96 := Cash.Proof.leaf ⟨1, 0, 0⟩ q52
   have q97 := Cash.Proof.mulL _ _ _ _ _ _ q28 q95 (@Cash.Proof.ajs ℝ q5 q31 q96)
   let q98 := Cash.Proof.leaf ⟨0, 1, 0⟩ q59
   have q99 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.node q96 q31) q98
   have q100 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q92 q93 (Cash.Proof.mulL _ _ _ _ _ _ q97 q94 q99)
   have q101 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q87 q100 (@Cash.Proof.both ℝ _ q84 _ q98 _ _ _ _ (@Cash.Proof.aj ℝ _ q84 q98) (@Cash.Proof.right0 ℝ _ q96 q31 _ _ _ (@Cash.Proof.aj ℝ _ _ q96)
     (@Cash.Proof.aj ℝ _ _ q31)) (@Cash.Proof.aj ℝ _ _ _))
   have q103 := @Cash.Proof.cLeaf ℝ q5 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q104 := Cash.Proof.leaf ⟨0, 1, 0⟩ q76
   have q105 := @Cash.Proof.normNeg ℝ _ q75 (Cash.Proof.leaf ⟨1, 0, 0⟩ q76) q104 (@Cash.Proof.normAtom ℝ q5 q75) q103
   have q106 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q41) q105 (@Cash.Proof.aj ℝ q5 q43 q104)
   have q108 := fun (q102 : q75 = q41) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q106 q102
   have q110 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q105 (@Cash.Proof.azl ℝ q5 q104)
   have q112 := fun (q109 : q75 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q110 q109
   have q113 := @And.right (q41 ≤ q75) (0 ≤ q75 ∧ (q75 = q41 ∨ q75 = 0)) (@Cash.Rules.max_rule ℝ q5 q41 0)
   have q117 := fun (q115 : 0 < (log 2)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 ((log 2)⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q5)
     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q115
   have q120 := fun (q118 : log 2 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 q118
   have q123 := fun (q121 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q121 q22 q23)
   have q124 := Or.resolve_right (Or.imp q117 q120 (And.left q20)) q123
   have q125 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q93 q124 q35
   have q126 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q75 q41 _ _ _ (@Cash.Proof.normAtom ℝ q5 q75) q90 (@Cash.Proof.ajs ℝ _ _ _)) (And.left (@Cash.Rules.max_rule ℝ q5 q41 0))
   have q127 := Cash.Proof.hadd _ _ _ _ _ q46 q126 (@Cash.Proof.left1 ℝ _ _ q43 _ _ _ (@Cash.Proof.right0 ℝ _ _ _ q43 _ _ q89 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q128 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q125 q127 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q39 (@Cash.Proof.azl ℝ _ _))
   have q129 := @Cash.Proof.cLeaf ℝ q5 q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q131 := fun (q114 : Cash.Proof.Holds Cash.Proof.Kind.eq q104) => have q130 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q114 q128 q129 :); (Cash.Proof.hfalse q130 :)
   have q132 := Or.resolve_right (Or.imp q108 q112 (And.right q113)) q131
   have q133 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
   have q134 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q81 rfl
   let q135 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
   have q136 := @Cash.Proof.ajs ℝ q5 q135 (Cash.Proof.leaf ⟨0, 1, 0⟩ q85)
   have q137 := Cash.Proof.heqMul _ _ _ q132 (Cash.Proof.mulL _ _ _ _ _ _ q133 q134 q136)
   have q138 := @Cash.Proof.cLeaf ℝ q5 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q139 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q85) q96 (Cash.Proof.leaf ⟨0, 1, 0⟩ q85) Cash.Proof.z q96 q138 (@Cash.Proof.azl ℝ q5 q96)
   let q140 := Cash.Proof.node q31 q135
   have q141 := Cash.Proof.both _ _ _ _ _ _ _ q139 (@Cash.Proof.aj ℝ q5 q31 q135) (@Cash.Proof.aj ℝ q5 q96 q140)
   have q142 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q84 q98) (Cash.Proof.node q96 q140)
   have q143 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q101 q137 (Cash.Proof.left1 _ _ _ _ _ q141 q142)
   let q144 := Cash.Proof.leaf ⟨0, 1, 0⟩ q27
   have q145 := @Cash.Proof.cLeaf ℝ q5 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q146 := @Cash.Proof.cLeaf ℝ q5 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q147 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q83) (Cash.Proof.leaf ⟨1, 0, 0⟩ q59) q84 q98 Cash.Proof.z Cash.Proof.z Cash.Proof.z q145 q146 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q148 := Cash.Proof.left1 _ _ _ _ _ q147 (@Cash.Proof.azr ℝ q5 q51)
   have q149 := @Cash.Proof.cLeaf ℝ q5 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q150 := @Cash.Proof.aLeaf ℝ q5 q27 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q151 := @Cash.Proof.cLeaf ℝ q5 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q152 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q27) (Cash.Proof.leaf ⟨0, 1, 0⟩ q58) q31 q135 q144 Cash.Proof.z q144 q150 q151 (@Cash.Proof.azr ℝ q5 q144)
   have q153 := Cash.Proof.both _ _ _ _ _ _ _ q149 q152 (@Cash.Proof.azl ℝ q5 q144)
   have q154 := Cash.Proof.both _ _ _ _ _ _ _ q148 q153 (@Cash.Proof.aj ℝ q5 q51 q144)
   have q157 := fun (q1 : ¬q2 * log 2 ≤ 2 * fmt X) => have q70 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q69 (Cash.Proof.negLE _ _ _ q1) :); have q71 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
     (Cash.Proof.hmul _ _ _ _ _ q46 q62 q61) q70 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q51 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ q51 _)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q155 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q71 q143 q154 :); have q156 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q34 q155
     (@Cash.Proof.both ℝ _ _ q31 q51 q144 _ _ _ (@Cash.Proof.cLeaf ℝ _ q32 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q27 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q156 :)
   exact Classical.byContradiction q157)

lemma nonempty_tensor {T : X → K} (h : T ≠ 0) : Nonempty X := by
  by_contra! hempty; exact h (Subsingleton.elim ..)

variable {P : Market V S}

namespace Session

variable (s : Session P K)

def ht (T : X → K) : ℝ := log (⨆ x, s.v (T x))

lemma ht_spec [Finite X] {T : X → K} (h : T ≠ 0) :
    (∀ x, s.v (T x) ≤ exp (s.ht T)) ∧
      ∃ x, T x ≠ 0 ∧ s.v (T x) = exp (s.ht T) := by
  have := nonempty_tensor h
  obtain ⟨x,hx⟩ := Finite.exists_max (fun x => s.v (T x))

  obtain ⟨y,hy⟩ : ∃ y, T y ≠ 0 := Function.ne_iff.mp h
  have hp : 0 < s.v (T x) := (s.v.pos hy).trans_le (hx y)
  have he : (⨆ y, s.v (T y)) = s.v (T x) :=
    le_antisymm (ciSup_le hx) (le_ciSup (Set.finite_range (fun x => s.v (T x))).bddAbove x)
  rw [ht, he, Real.exp_log hp]
  exact ⟨hx, x, fun h => by simp [h] at hp, rfl⟩

end Session

def reply [Fintype X] (g : A × X → ℕ) (χ : K →+ UnitAddCircle)
    (T : X → K) (a : A) : UnitAddCircle :=
  ∑ x, g (a,x) • χ (T x)

lemma Box.descend (P : Market V S) {M : Layout V A} {g}
    (h : Box (M.map P.inc) g) : Box M g := by
  obtain ⟨r,hr⟩ := P.split
  refine ⟨?_,h.2⟩
  simpa [← Layout.map_comp, hr, Layout.map_id] using h.1.map r

namespace Session

variable [Fintype X]

def Good (s : Session P K) (L : Layout S X) (T : X → K) (b : ℝ) : Prop :=
  ∀ ⦃A : Type⦄ (M : Layout V A) {g}, Box ((M.map P.inc).prod L) g →
    ∀ {χ β}, Admits s.v χ β → ∀ τ,
      P.Serves M (reply g χ T) τ (b + P.μ * τ * log 2 + s.k * β)

def q (s : Session P K) (L : Layout S X) (T : X → K) : ℝ :=
  sInf {b | s.Good L T b}


end Session

lemma Admits.mul {v : AbsoluteValue K ℝ} {χ β} (h : Admits v χ β)
    {z : K} {r : ℝ} (hz : v z ≤ exp r) :
    Admits v (χ.comp (AddMonoidHom.mulLeft z)) (β + r) := by
  intro w
  refine (h (z*w)).trans ?_
  rw [map_mul, Real.exp_add]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := DFunLike.coe v w
   let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q5 := Cash.Proof.pre (exp r) 1 Cash.Proof.eps
   let q7 := Cash.Proof.pre (DFunLike.coe v z) 1 Cash.Proof.eps
   let q8 := Cash.Proof.pre q2 1 q7
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q10 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (exp β) 1 Cash.Proof.eps))
   have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (exp β)) q9 q10
   have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 (Real.exp_pos β)
   have q13 := Cash.Proof.preL (exp β) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q8)
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q13 rfl
   let q15 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q16 := Cash.Proof.preL (exp r) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q15)
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (exp β) _ _ _ 1 q16) (@Eq.refl Bool true)
   have q18 := @AbsoluteValue.nonneg K ℝ Field.toSemifield.toDivisionSemiring.toSemiring Real.semiring Real.partialOrder v w
   have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) q18
   have q20 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q7)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
   have q22 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (DFunLike.coe v z)) (@Cash.Proof.normAtom ℝ q4 q2) q21
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
   have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (exp β)) q22 q23
   have q25 := Cash.Proof.preL (exp β) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q5)
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
   have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (exp β)) (@Cash.Proof.normAtom ℝ q4 (exp r)) q26
   have q28 := Cash.Proof.normMul _ _ _ _ _ q27 (@Cash.Proof.normAtom ℝ q4 q2) q17
   have q29 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (exp β) 1 (Cash.Proof.pre (exp r) 1 q15)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q30 := Cash.Proof.normSub _ _ _ _ _ q24 (Cash.Proof.normNeg _ _ _ q28 q29) (@Cash.Proof.aj ℝ _ _ _)
   let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
   have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
   have q41 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q45 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) q38
   have q46 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (DFunLike.coe v z)) q46
   have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (exp r)) q47 q45
   have q49 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q48 hz
   have q50 := Cash.Proof.preB (exp r) _ _ _ 1 1 (@Cash.Proof.epsR ℝ q4 q15)
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (exp β) _ _ _ 1 q50) (@Eq.refl Bool true)
   have q52 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q7)
   have q53 := Cash.Proof.preL (exp β) _ _ _ 1 (Cash.Proof.preL (exp r) _ _ _ 1 q52)
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q53 rfl
   have q55 := Cash.Proof.mulR _ _ _ _ _ _ q51 q54 (@Cash.Proof.ajs ℝ _ _ _)
   have q57 := Cash.Proof.preB (DFunLike.coe v z) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
   have q58 := Cash.Proof.preR (exp β) _ _ _ 1 (Cash.Proof.preR q2 _ _ _ 1 q57)
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
   have q60 := Cash.Proof.preR (exp β) _ _ _ 1 (Cash.Proof.preR (exp r) _ _ _ 1 q20)
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q60 (@Eq.refl Bool true)
   let q62 := Cash.Proof.pre (exp β) 1 (Cash.Proof.pre q2 1 (Cash.Proof.pre (DFunLike.coe v z) 2 Cash.Proof.eps))
   let q63 := Cash.Proof.pre (exp β) 1 (Cash.Proof.pre (exp r) 1 q8)
   let q64 := Cash.Proof.leaf ⟨0, 1, 0⟩ q63
   have q65 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q62) q64
   have q67 := Cash.Proof.preL (exp r) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q8)
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (exp β) _ _ _ 1 q67) (@Eq.refl Bool true)
   have q69 := Cash.Proof.preB (exp r) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 q15)
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (exp β) _ _ _ 1 q69) (@Eq.refl Bool true)
   let q71 := Cash.Proof.leaf ⟨1, 0, 0⟩ q63
   let q72 := Cash.Proof.pre (exp β) 1 (Cash.Proof.pre (exp r) 2 q15)
   let q73 := Cash.Proof.leaf ⟨0, 1, 0⟩ q72
   have q74 := Cash.Proof.mulR _ _ _ _ _ _ q68 q70 (@Cash.Proof.aj ℝ q4 q71 q73)
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q58 rfl
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q60 rfl
   let q77 := Cash.Proof.leaf ⟨0, 1, 0⟩ q62
   have q78 := Cash.Proof.mulR _ _ _ _ _ _ q75 q76 (@Cash.Proof.ajs ℝ q4 q77 q71)
   have q79 := @Cash.Proof.aLeaf ℝ q4 q63 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q80 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q63) (Cash.Proof.node q77 q73)
   have q81 := Cash.Proof.both _ _ _ _ _ _ _ q79 (@Cash.Proof.ajs ℝ q4 q73 q77) q80
   have q83 := @Cash.Proof.aLeaf ℝ q4 q63 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   have q84 := @Cash.Proof.cLeaf ℝ q4 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q85 := @Cash.Proof.right0 ℝ _ q77 q73 (Cash.Proof.leaf ⟨1, 0, 0⟩ q62) Cash.Proof.z q73 q84 (@Cash.Proof.azl ℝ q4 q73)
   have q86 := Cash.Proof.both _ _ _ _ _ _ _ q83 q85 (@Cash.Proof.aj ℝ q4 q71 q73)
   have q90 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q20 rfl
   have q100 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (exp β) _ _ _ 1 q16) rfl
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (exp β) _ _ _ 1 q50) rfl
   have q107 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q53 rfl
   have q108 := Cash.Proof.mulR _ _ _ _ _ _ q106 q107 (@Cash.Proof.ajs ℝ q4 q73 q71)
   have q110 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (exp β) _ _ _ 1 q67) rfl
   have q111 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (exp β) _ _ _ 1 q69) rfl
   have q112 := @Cash.Proof.aj ℝ q4 q64 (Cash.Proof.leaf ⟨1, 0, 0⟩ q72)
   have q114 := @Cash.Proof.cLeaf ℝ q4 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q115 := @Cash.Proof.cLeaf ℝ q4 q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q116 := @Cash.Proof.both ℝ _ q71 q73 q64 (Cash.Proof.leaf ⟨1, 0, 0⟩ q72) Cash.Proof.z Cash.Proof.z Cash.Proof.z q114 q115 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q122 := fun (q1 : ¬exp β * (DFunLike.coe v z * q2) ≤ exp β * exp r * q2) => have q31 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q30 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q82 := (Cash.Proof.hmul _ _ _ _ _ q49 q31
     (Cash.Proof.mulL _ _ _ _ _ _ q74 q78 q81) :); have q98 := (fun (q3 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (exp β) 1 q5))) => have q32 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
     (Cash.Proof.hmul _ _ _ _ _ q3 q19 q17) q31 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q29 (@Cash.Proof.azr ℝ _ _)) :); have q34 := (fun (q6 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)) =>
     have q33 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q12 q6 q14) q32 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) :); (Cash.Proof.hfalse q33 :) :);
     have q56 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q3 q19 q17) q49 q55 :); have q89 := (fun (q44 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)) =>
     have q66 := (Cash.Proof.hmul _ _ _ _ _ q44 q31 (Cash.Proof.mulR _ _ _ _ _ _ q59 q61 q65) :); have q87 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q66 q82 q86 :);
     have q88 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q56 q87 (@Cash.Proof.both ℝ _ q64 _ q71 q73 _ _ _ (@Cash.Proof.cLeaf ℝ _ q63 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q72 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q88 :) :); have q96 := (fun (q35 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)) => have q91 := (fun (q36 : Cash.Proof.Holds Cash.Proof.Kind.ge
     (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)) => have q43 := (fun (q37 : Cash.Proof.Holds Cash.Proof.Kind.ge q38) => have q40 := (Cash.Proof.heqMul _ _ _ (@Cash.Proof.heqMul ℝ _ _ _ _ (@Cash.Proof.heq ℝ _ _ q38 q36 q37 (@Cash.Proof.cLeaf ℝ _ q7 _ _
     (@Eq.refl Bool true))) q21) q39 :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q40 q35 q41) :) :); (Or.elim (Cash.Proof.branchWeak _ _ q90) q43 q89 :) :); have q95 := (fun (q92 : Cash.Proof.Holds Cash.Proof.Kind.gt q38) =>
     have q94 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q92 q19 q93) q35 q41 :); (Cash.Proof.hfalse q94 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q46) q91 q95 :) :); (Or.elim (@Cash.Proof.branchWeak ℝ _ _ _
     (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) q34 q96 :) :); have q120 := (fun (q99 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (exp β) 1 q5))) => have q103 := (fun (q101 : Cash.Proof.Holds Cash.Proof.Kind.ge
     (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ _ _ _ (@Cash.Proof.hmul ℝ _ _ _ _ _ _ q12 q101 q26) q99 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))) :);
     have q109 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q99 q19 q105) q49 q108 :); have q118 := (fun (q104 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)) =>
     have q113 := (Cash.Proof.hmul _ _ _ _ _ q104 q31 (Cash.Proof.mulR _ _ _ _ _ _ q110 q111 q112) :); have q117 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q109 q113 q116 :); (Cash.Proof.hfalse q117 :) :); (Or.elim
     (Cash.Proof.branchWeak _ _ q100) q103 q118 :) :); (Or.elim (@Cash.Proof.branchWeak ℝ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) q98 q120 :)
   exact Classical.byContradiction q122)

lemma box_eq [Finite Y] [DecidableEq Y] {L : Layout S X} {M : Layout S Y} {f g}
    (hf : L.Local M f) (hg : L.Local M g) :
    Box L (fun x => if f x = g x then 1 else 0) :=
  ⟨Layout.pure_eq hf hg, fun _ => by dsimp; split <;> decide⟩

namespace Session

variable [Fintype X] {s : Session P K} {L : Layout S X} {T : X → K} {b : ℝ}

lemma Good.lower (h : s.Good L T b) (ht : T ≠ 0) :
    s.k * s.ht T - P.μ * 3 * log 2 ≤ b := by
  classical
  obtain ⟨χ,hχ,h1⟩ := s.test
  obtain ⟨x,hx,e⟩ := (s.ht_spec ht).2
  have hz : s.v (T x)⁻¹ ≤ exp (-s.ht T) := by rw [map_inv₀, e, Real.exp_neg]
  let g (a : P.Y × X) := if x = a.2 then (1:ℕ) else 0
  have hb : Box ((P.L.map P.inc).prod L) g :=
    box_eq (M := L) (fun _ _ _ _ => Layout.refl ..) (fun _ _ _ h => h.2)

  rcases h P.L hb (hχ.mul hz) 3 with tiny | ⟨n,c,_⟩
  · have := tiny P.hits.choose
    simp [reply,g,ite_smul,hx] at this
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q5 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q4 2)
     have q6 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q7 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q8 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q5 q6) (@Cash.Proof.normNat ℝ q4 2) q7
     have q9 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q10 := @AddCommMagma.to_isCommutative ℝ Real.instAddCommSemigroup.toAddCommMagma
     have q11 := @AddSubgroup.normal_of_isAddCommutative _ _ q10 (AddSubgroup.zmultiples 1)
     have q12 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre ‖DFunLike.coe χ 1‖ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (‖DFunLike.coe χ 1‖)) q12
     have q14 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 7⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre ‖DFunLike.coe χ 1‖ 1 Cash.Proof.eps))
     have q15 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.invConst _ _ _ q8 q9) q13 q14
     have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 this
     have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
     have q18 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 8) q9
     have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q18 q19
     have q21 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
     have q22 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 1 8) q20) q21
     have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (‖DFunLike.coe χ 1‖)) q22 (@Cash.Proof.ajs ℝ _ _ _)
     have q24 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23 h1
     have q25 := Cash.Proof.hadd _ _ _ _ _ q16 q24 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q21 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
     have q26 := fun (q1 : ¬s.k * Session.ht s T - P.μ * 3 * log 2 ≤ b) => Cash.Proof.hfalse q25
     exact Classical.byContradiction q26)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _ _
   let q2 := P.μ
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q6 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (@Tune.mpos V P.toTune)
   have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q8 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
   have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast n)) q7 q8
   have q10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 (@Cash.Rules.natNonneg ℝ q5 n)
   have q11 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL P.m _ _ _ 1 q11) rfl
   let q13 := Cash.Proof.pre (Session.ht s T) 1 Cash.Proof.eps
   have q14 := Cash.Proof.preL s.k _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q13)
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
   have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 s.k) (@Cash.Proof.normAtom ℝ q5 (Session.ht s T)) q15
   have q17 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre q2 1 Cash.Proof.eps)
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) q17 rfl
   have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normNat ℝ q5 3) q18
   have q20 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q20) rfl
   have q22 := Cash.Proof.normMul _ _ _ _ _ q19 (@Cash.Proof.normAtom ℝ q5 (log 2)) q21
   let q23 := Cash.Proof.pre q2 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
   have q24 := @Cash.Proof.cLeaf ℝ q5 q23 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
   have q25 := Cash.Proof.normSub _ _ _ _ _ q16 (Cash.Proof.normNeg _ _ _ q22 q24) (@Cash.Proof.aj ℝ _ _ _)
   have q26 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 b) q26
   have q28 := Cash.Proof.normSub _ _ _ _ _ q25 q27 (@Cash.Proof.aj ℝ _ _ _)
   have q30 := @Cash.Proof.cLeaf ℝ q5 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Session.ht s T)) q30
   have q32 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
   have q33 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q31 q32
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q14 rfl
   have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 s.k) q33 q34
   have q36 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ b _ _ _ _ (@Cash.Proof.normAtom ℝ q5 b) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normMul ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2)
     (@Cash.Proof.normNat ℝ q5 3) q18) (@Cash.Proof.normAtom ℝ q5 (log 2)) q21) (@Cash.Proof.ajs ℝ _ _ _)) q35 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q37 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 P.m) (@Cash.Proof.normAtom ℝ q5 (Nat.cast n)) q12
   let q38 := Cash.Proof.pre P.m 1 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)
   have q39 := @Cash.Proof.cLeaf ℝ q5 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
   have q41 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) q40
   have q42 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s.k 1 q13)) (Cash.Proof.leaf ⟨3, 0, 0⟩ q23)) (Cash.Proof.node q40 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)))
   have q43 := Cash.Proof.normSub _ _ _ _ _ q36 (Cash.Proof.normNeg _ _ _ q37 q39) (Cash.Proof.left1 _ _ _ _ _ q41 q42)
   have q44 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q43 c
   have q47 := fun (q1 : ¬s.k * Session.ht s T - q2 * 3 * log 2 ≤ b) => have q29 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q28 (@Cash.Proof.negLE ℝ _ _ b q1) :); have q45 := (Cash.Proof.hadd _ _ _ _ _ q29 q44
     (@Cash.Proof.both ℝ _ _ _ _ _ _ q40 q40 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q23 _ _ rfl) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.right1 ℝ _ q40 _ _ _ q40
     (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q40)) (@Cash.Proof.azl ℝ _ q40)) :); have q46 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q6 q10 q12) q45 q39 :);
     (Cash.Proof.hfalse q46 :)
   exact Classical.byContradiction q47)

lemma Good.bound (h : s.Good L T b) (ht : T ≠ 0) : s.q L T ≤ b :=
  csInf_le ⟨_, fun _ hb => Good.lower hb ht⟩ h

lemma fee {A : Type} {M : Layout V A} {g χ β} {τ : ℕ} (ht : T ≠ 0)
    (hg : Box ((M.map P.inc).prod L) g) (hχ : Admits s.v χ β)
    (h : ¬ Tiny (reply g χ T) τ) :
    0 ≤ s.ht T + β + τ * log 2 + fmt X := by
  by_contra! hh
  apply h
  intro a
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (exp (β + s.ht T)) ?_).trans ?_)
  · intro x _
    have hp : ‖χ (T x)‖ ≤ exp (β + s.ht T) := by
      rw [Real.exp_add]
      exact (hχ _).trans (mul_le_mul_of_nonneg_left ((s.ht_spec ht).1 x) (Real.exp_pos _).le)
    have := hg.2 (a,x)
    interval_cases g (a,x)
    · simpa using (Real.exp_pos (β + s.ht T)).le
    · simpa
  · have := nonempty_tensor ht
    have H := Real.exp_le_exp.mpr (show fmt X + (β + s.ht T) ≤ -(τ * log 2) from by (set_option backward.isDefEq.respectTransparency false in
                                                                                     rename_i qi1 _
                                                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                     let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                     have q4 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
                                                                                     have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast τ) _ _ _ 1 q4) rfl
                                                                                     have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast τ)) (@Cash.Proof.normAtom ℝ q3 (log 2)) q5
                                                                                     have q7 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Session.ht s T)) (@Cash.Proof.normAtom ℝ q3 β) (@Cash.Proof.ajs ℝ _ _ _)
                                                                                     have q8 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre β 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                                                                       (Session.ht s T) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast τ) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)))
                                                                                     have q9 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q7 q6 q8) (@Cash.Proof.normAtom ℝ q3 (fmt X)) (@Cash.Proof.ajs ℝ _ _ _)
                                                                                     have q10 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (fmt X) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q11 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast τ) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q12 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre β 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q13 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Session.ht s T) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q14 := Cash.Proof.both _ _ _ _ _ _ _ q12 q13 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                     have q15 := Cash.Proof.both _ _ _ _ _ _ _ q11 q14 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                     have q16 := Cash.Proof.both _ _ _ _ _ _ _ q10 q15 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                     have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q9 q16) (@Cash.Proof.azl ℝ _ _)
                                                                                     have q18 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q17 hh
                                                                                     have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (fmt X)) (@Cash.Proof.normAdd ℝ _ β _ _ _ _
                                                                                       (@Cash.Proof.normAtom ℝ q3 β) (@Cash.Proof.normAtom ℝ q3 (Session.ht s T)) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                                       (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normNeg ℝ _ _ _ _ q6 q11) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q8
                                                                                       (@Cash.Proof.aj ℝ _ _ _))
                                                                                     have q21 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (fmt X) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q22 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast τ) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q23 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre β 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q24 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Session.ht s T) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q25 := Cash.Proof.both _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                     have q26 := Cash.Proof.both _ _ _ _ _ _ _ q22 q25 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                     have q27 := Cash.Proof.both _ _ _ _ _ _ _ q21 q26 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                     have q29 := fun (q1 : ¬fmt X + (β + Session.ht s T) ≤ -(Nat.cast τ * log 2)) => have q20 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19
                                                                                       (Cash.Proof.negLE _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q18 q20 q27) :)
                                                                                     exact Classical.byContradiction q29))
    rw [Finset.card_univ, nsmul_eq_mul]
    rwa [Real.exp_add, fmt, Nat.card_eq_fintype_card, Real.exp_log (by positivity), Real.exp_neg,
      Real.exp_nat_mul, Real.exp_log (by (set_option backward.isDefEq.respectTransparency false in
                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                          have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                          have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q4
                                          have q6 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                          have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q5 q6
                                          have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                          have q10 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q9
                                          have q11 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q13 := fun (q1 : @Not (@LT.lt ℝ _ 0 2)) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :);
                                            have q12 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q10 q11 :); (Cash.Proof.hfalse q12 :)
                                          exact Classical.byContradiction q13))] at H


variable [Fintype V] [Nonempty V]

lemma direct {M : Layout V A} {g} (hg : Box ((M.map P.inc).prod L) g)
    (χ : K →+ UnitAddCircle) (T : X → K) (τ) :
    P.Serves M (reply g χ T) τ (P.m * P.c * bits X) := by
  unfold reply
  rw [← zero_add (_ * _ * _)]
  refine Tune.serves_sum (card_le_bits _) (fun x => ?_)
  have hf : (M.map P.inc).Local ((M.map P.inc).prod L) (fun a => (a,x)) :=
    fun _ _ _ h => ⟨h,Layout.refl ..⟩
  exact P.serves_box ((hg.pull hf).descend P) _ _

variable (s L)

lemma direct_good (ht : T ≠ 0) :
    s.Good L T (P.m * P.c * bits X + s.k * (s.ht T + fmt X)) := by
  intro A M g hg χ β hχ τ
  by_cases h : Tiny (reply g χ T) τ
  · exact .inl h
  refine (direct hg χ T τ).mono ?_
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _ _
   let q2 := P.m
   let q3 : ℝ := Nat.cast P.c
   let q4 := q2 * q3 * Nat.cast (bits X)
   let q5 := P.μ
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q7 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q8 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre s.k 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 s.k) q8
   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q9 (@Cash.Proof.aj ℝ _ _ _)
   have q11 := @Cash.Proof.certify _ q7 Cash.Proof.Kind.ge _ _ _ q10 (@kle V S P K qi1 s)
   have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q13 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast τ) 1 Cash.Proof.eps))
   have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Nat.cast τ)) q12 q13
   have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 (@Cash.Rules.natNonneg ℝ q7 τ)
   have q16 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) log2pos
   have q17 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast τ) _ _ _ 1 q17) rfl
   let q19 := Cash.Proof.pre (Nat.cast τ) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
   have q20 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q19)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 (@Eq.refl Bool true)
   have q22 := Cash.Proof.preL s.k _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q19)
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q22 (@Eq.refl Bool true)
   let q24 := Cash.Proof.pre q5 1 q19
   let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
   let q26 := Cash.Proof.pre s.k 1 q19
   have q27 := @Cash.Proof.ajs ℝ q7 q25 (Cash.Proof.leaf ⟨0, 1, 0⟩ q26)
   have q28 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ q11 (Cash.Proof.hmul _ _ _ _ _ q15 q16 q18) (Cash.Proof.mulL _ _ _ _ _ _ q21 q23 q27)
   have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q30 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s.k 1 Cash.Proof.eps))
   have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 s.k) q29 q30
   have q32 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q31 (@knn V S P K qi1 s)
   have q33 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Session.ht s T)) (@Cash.Proof.normAtom ℝ q7 β) (@Cash.Proof.ajs ℝ _ _ _)
   have q34 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Nat.cast τ)) (@Cash.Proof.normAtom ℝ q7 (log 2)) q18
   let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre β 1 Cash.Proof.eps)
   let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
   let q37 := Cash.Proof.pre (Session.ht s T) 1 Cash.Proof.eps
   have q38 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q35 q36) (Cash.Proof.leaf ⟨1, 0, 0⟩ q37)
   have q39 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q35 q36) q38
   let q40 := Cash.Proof.pre (fmt X) 1 Cash.Proof.eps
   have q41 := @Cash.Proof.ajs ℝ q7 q36 (Cash.Proof.leaf ⟨1, 0, 0⟩ q40)
   let q42 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q40) q36
   have q43 := Cash.Proof.left1 _ _ _ _ _ q41 (@Cash.Proof.aj ℝ q7 q35 q42)
   have q44 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q35 q42) (Cash.Proof.leaf ⟨1, 0, 0⟩ q37)
   have q45 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q33 q34 q39) (@Cash.Proof.normAtom ℝ q7 (fmt X)) (Cash.Proof.left0 _ _ _ _ _ q43 q44)
   have q46 := Cash.Proof.normSub _ _ _ _ _ q45 q29 (@Cash.Proof.azr ℝ _ _)
   have q47 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q46 (fee ht hg hχ h)
   have q48 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre β 1 Cash.Proof.eps)
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL s.k _ _ _ 1 q48) rfl
   have q50 := Cash.Proof.preL s.k _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q40)
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q50 rfl
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
   let q53 := Cash.Proof.pre s.k 1 q40
   let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ q53
   let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
   have q56 := Cash.Proof.mulR _ _ _ _ _ _ q51 q52 (@Cash.Proof.ajs ℝ q7 q54 q55)
   have q57 := Cash.Proof.mulR _ _ _ _ _ _ q49 q56 (@Cash.Proof.aj ℝ _ _ _)
   have q58 := Cash.Proof.preL s.k _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q37)
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
   let q60 := Cash.Proof.pre s.k 1 (Cash.Proof.pre β 1 Cash.Proof.eps)
   let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
   let q62 := Cash.Proof.node q55 q54
   let q63 := Cash.Proof.pre s.k 1 q37
   let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q63
   have q65 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.node q61 q62) q64
   have q66 := Cash.Proof.hmul _ _ _ _ _ q32 q47 (Cash.Proof.mulR _ _ _ _ _ _ q57 q59 q65)
   have q67 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre q3 1 Cash.Proof.eps)
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q67) rfl
   have q69 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) (@Cash.Proof.normAtom ℝ q7 q3) q68
   have q70 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (Nat.cast (bits X)) 1 Cash.Proof.eps)
   have q71 := Cash.Proof.preL q2 _ _ _ 1 (Cash.Proof.preL q3 _ _ _ 1 q70)
   have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 (@Eq.refl Bool true)
   have q73 := Cash.Proof.normMul _ _ _ _ _ q69 (@Cash.Proof.normAtom ℝ q7 (Nat.cast (bits X))) q72
   have q74 := Cash.Proof.normAdd _ _ _ _ _ q73 (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 s.k) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Session.ht s T)) (@Cash.Proof.normAtom ℝ q7 (fmt X))
     (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.mulR ℝ _ _ _ _ q54 q64 _ q51 q59 (@Cash.Proof.ajs ℝ _ q54 q64))) (@Cash.Proof.right1 ℝ _ q64 q54 _ _ _ (@Cash.Proof.ajs ℝ _ _ q54) (@Cash.Proof.aj ℝ _ q64 _))
   have q75 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (Nat.cast τ) 1 Cash.Proof.eps)
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q5 _ _ _ 1 q75) rfl
   have q77 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) (@Cash.Proof.normAtom ℝ q7 (Nat.cast τ)) q76
   have q78 := Cash.Proof.preL q5 _ _ _ 1 (Cash.Proof.preL (Nat.cast τ) _ _ _ 1 q17)
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q78 (@Eq.refl Bool true)
   have q80 := Cash.Proof.normMul _ _ _ _ _ q77 (@Cash.Proof.normAtom ℝ q7 (log 2)) q79
   have q81 := Cash.Proof.normAdd _ _ _ _ _ q74 q80 (@Cash.Proof.left1 ℝ _ q64 _ q25 _ _ (@Cash.Proof.aj ℝ _ _ q25) (@Cash.Proof.aj ℝ _ q64 _))
   have q82 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 s.k) (@Cash.Proof.normAtom ℝ q7 β) q49
   have q83 := Cash.Proof.normAdd _ _ _ _ _ q81 q82 (@Cash.Proof.left1 ℝ _ q64 _ q61 _ _ (@Cash.Proof.left0 ℝ _ _ q25 q61 _ _ (@Cash.Proof.ajs ℝ _ _ q61) (@Cash.Proof.aj ℝ _ _ q25)) (@Cash.Proof.aj ℝ _ q64 _))
   have q84 := @Cash.Proof.cLeaf ℝ q7 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q85 := @Cash.Proof.cLeaf ℝ q7 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q86 := @Cash.Proof.cLeaf ℝ q7 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q87 := @Cash.Proof.cLeaf ℝ q7 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q88 := Cash.Proof.pre q2 1 (Cash.Proof.pre q3 1 (Cash.Proof.pre (Nat.cast (bits X)) 1 Cash.Proof.eps))
   have q89 := @Cash.Proof.cLeaf ℝ q7 q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q90 := Cash.Proof.both _ _ _ _ _ _ _ q87 q89 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q91 := Cash.Proof.both _ _ _ _ _ _ _ q86 q90 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q92 := Cash.Proof.both _ _ _ _ _ _ _ q91 q85 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   let q93 := Cash.Proof.leaf ⟨1, 0, 0⟩ q88
   let q94 := Cash.Proof.leaf ⟨0, 1, 0⟩ q63
   let q95 := Cash.Proof.leaf ⟨0, 1, 0⟩ q60
   let q96 := Cash.Proof.leaf ⟨0, 1, 0⟩ q53
   let q97 := Cash.Proof.leaf ⟨0, 1, 0⟩ q88
   let q98 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
   have q99 := @Cash.Proof.both ℝ _ q64 (Cash.Proof.node (Cash.Proof.node q61 (Cash.Proof.node q54 q93)) q25) q94 (Cash.Proof.node (Cash.Proof.node q95 (Cash.Proof.node q96 q97)) q98) Cash.Proof.z Cash.Proof.z Cash.Proof.z q84 q92
     (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q100 := @Cash.Proof.right1 ℝ _ q96 q97 q93 Cash.Proof.z q96 q89 (@Cash.Proof.azr ℝ q7 q96)
   let q101 := Cash.Proof.node q95 q96
   have q102 := @Cash.Proof.right1 ℝ _ q95 (Cash.Proof.node q96 q97) q93 q96 q101 q100 (@Cash.Proof.aj ℝ q7 q95 q96)
   have q103 := Cash.Proof.right0 _ _ _ _ _ q102 (@Cash.Proof.aj ℝ q7 q101 q98)
   have q104 := @Cash.Proof.aj ℝ q7 q94 (Cash.Proof.node q101 q98)
   have q105 := Cash.Proof.normSub _ _ _ _ _ q73 (Cash.Proof.normNeg _ _ _ q83 q99) (Cash.Proof.right1 _ _ _ _ _ q103 q104)
   have q107 := @Cash.Proof.left1 ℝ _ q55 q54 q96 Cash.Proof.z q55 q87 (@Cash.Proof.azr ℝ q7 q55)
   have q108 := @Cash.Proof.both ℝ _ q61 q62 q95 q96 Cash.Proof.z q55 q55 q86 q107 (@Cash.Proof.azl ℝ q7 q55)
   have q109 := @Cash.Proof.right0 ℝ _ q101 q98 (Cash.Proof.node q61 q62) q55 (Cash.Proof.node q55 q98) q108 (@Cash.Proof.aj ℝ q7 q55 q98)
   have q110 := Cash.Proof.both _ _ _ _ _ _ _ q84 q109 (@Cash.Proof.azl ℝ _ _)
   have q113 := fun (q1 : ¬q4 ≤ q4 + s.k * (Session.ht s T + fmt X) + q5 * Nat.cast τ * log 2 + s.k * β) => have q106 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q105 (@Cash.Proof.negLE ℝ _ q4 _ q1) :);
     have q111 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q66 q106 q110 :); have q112 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q28 q111 (@Cash.Proof.both ℝ _ _ q25 q55 q98 _ _ _ (@Cash.Proof.cLeaf ℝ _ q26 _ _
     (@Eq.refl Bool true)) q85 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q112 :)
   exact Classical.byContradiction q113)

lemma good (ht : T ≠ 0) : s.Good L T (s.q L T) := by
  intro A M g hg χ β hχ τ
  refine Tune.serves_limit (fun b hb => ?_)
  have h : s.q L T < b - s.k * β - P.μ * τ * log 2 := by (set_option backward.isDefEq.respectTransparency false in
                                                          rename_i qi1 qi2 _ _
                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                          let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                          have q4 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre β 1 Cash.Proof.eps)
                                                          have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL s.k _ _ _ 1 q4) rfl
                                                          have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 s.k) (@Cash.Proof.normAtom ℝ q3 β) q5
                                                          have q7 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre s.k 1 (Cash.Proof.pre β 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 b) (Cash.Proof.normNeg _ _ _ q6 q7) (@Cash.Proof.ajs ℝ _ _ _)
                                                          have q9 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (Nat.cast τ) 1 Cash.Proof.eps)
                                                          have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL P.μ _ _ _ 1 q9) rfl
                                                          have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 P.μ) (@Cash.Proof.normAtom ℝ q3 (Nat.cast τ)) q10
                                                          have q12 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
                                                          have q13 := Cash.Proof.preL P.μ _ _ _ 1 (Cash.Proof.preL (Nat.cast τ) _ _ _ 1 q12)
                                                          have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 (@Eq.refl Bool true)
                                                          have q15 := Cash.Proof.normMul _ _ _ _ _ q11 (@Cash.Proof.normAtom ℝ q3 (log 2)) q14
                                                          have q16 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre P.μ 1 (Cash.Proof.pre (Nat.cast τ) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q17 := Cash.Proof.normSub _ _ _ _ _ q8 (Cash.Proof.normNeg _ _ _ q15 q16) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                          have q18 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q19 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre s.k 1 (Cash.Proof.pre β 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q20 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre P.μ 1 (Cash.Proof.pre (Nat.cast τ) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q21 := Cash.Proof.both _ _ _ _ _ _ _ q20 q19 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                          have q22 := Cash.Proof.both _ _ _ _ _ _ _ q21 q18 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                          have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (q s L T)) (Cash.Proof.normNeg _ _ _ q17 q22) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                            (@Cash.Proof.aj ℝ _ _ _))
                                                          have q25 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (q s L T)) q15 (@Cash.Proof.ajs ℝ _ _ _)) q6 (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                            (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                          have q26 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (q s L T) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q27 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q16 q7 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) q26 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                          have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 b) (Cash.Proof.normNeg _ _ _ q25 q27) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                                            (@Cash.Proof.aj ℝ _ _ _))
                                                          have q29 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q28 hb
                                                          have q31 := fun (q1 : ¬q s L T < b - s.k * β - P.μ * Nat.cast τ * log 2) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 (@Cash.Proof.negLT ℝ _ _ _ q1) :);
                                                            have q30 := (Cash.Proof.hadd _ _ _ _ _ q24 q29 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q16 q7 (@Cash.Proof.azl ℝ q3 Cash.Proof.z))
                                                            (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q26 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :);
                                                            (Cash.Proof.hfalse q30 :)
                                                          exact Classical.byContradiction q31)
  have hne : {a | s.Good L T a}.Nonempty := ⟨_, s.direct_good L ht⟩
  obtain ⟨a,ha,ha'⟩ := exists_lt_of_csInf_lt hne h
  change s.Good L T a at ha
  exact (ha M hg hχ τ).mono (by (set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 _ _ _
                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                 have q4 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre β 1 Cash.Proof.eps)
                                 have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL s.k _ _ _ 1 q4) rfl
                                 have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 s.k) (@Cash.Proof.normAtom ℝ q3 β) q5
                                 have q7 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre s.k 1 (Cash.Proof.pre β 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 b) (Cash.Proof.normNeg _ _ _ q6 q7) (@Cash.Proof.ajs ℝ _ _ _)
                                 have q9 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (Nat.cast τ) 1 Cash.Proof.eps)
                                 have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL P.μ _ _ _ 1 q9) rfl
                                 have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 P.μ) (@Cash.Proof.normAtom ℝ q3 (Nat.cast τ)) q10
                                 have q12 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
                                 have q13 := Cash.Proof.preL P.μ _ _ _ 1 (Cash.Proof.preL (Nat.cast τ) _ _ _ 1 q12)
                                 have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 (@Eq.refl Bool true)
                                 have q15 := Cash.Proof.normMul _ _ _ _ _ q11 (@Cash.Proof.normAtom ℝ q3 (log 2)) q14
                                 have q16 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre P.μ 1 (Cash.Proof.pre (Nat.cast τ) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q17 := Cash.Proof.normSub _ _ _ _ _ q8 (Cash.Proof.normNeg _ _ _ q15 q16) (@Cash.Proof.ajs ℝ _ _ _)
                                 have q18 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q18
                                 have q20 := Cash.Proof.normSub _ _ _ _ _ q17 q19 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                 have q21 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20 ha'
                                 have q22 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 b) q22
                                 have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ a _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q15 (@Cash.Proof.ajs ℝ _ _ _)) q6 (@Cash.Proof.aj ℝ _ _ _)) q23
                                   (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                 have q27 := fun (q1 : ¬a + P.μ * Nat.cast τ * log 2 + s.k * β ≤ b) => have q25 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 (@Cash.Proof.negLE ℝ _ _ b q1) :);
                                   have q26 := (Cash.Proof.hadd _ _ _ _ _ q21 q25 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _
                                   (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q22 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) :);
                                   (Cash.Proof.hfalse q26 :)
                                 exact Classical.byContradiction q27))

end Session
end OAI.NumberTheory.RankCircuits.PF
