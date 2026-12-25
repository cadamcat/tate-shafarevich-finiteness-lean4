-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.PF.Query
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic

/-! Elementary rules for raw query costs. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open OAI.NumberTheory.ExtendedRiemannHypothesis
open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

lemma Box.mul {L : Layout S X} {g h} (hg : Box L g) (hh : Box L h) :
    Box L (fun x => g x * h x) :=
  ⟨hg.1.mul hh.1, fun x => by dsimp; (set_option backward.isDefEq.respectTransparency false in
                                      let q2 : (Cash.Proof.Setup ℚ) := { f := Rat.instField, o := Rat.linearOrder, h := Rat.instIsStrictOrderedRing }
                                      have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℚ q2) (@Cash.Proof.azl ℚ q2 Cash.Proof.z)
                                      let q4 : ℚ := Cash.Proof.pre (Nat.cast (g x)) 1 Cash.Proof.eps
                                      have q5 := @Cash.Proof.azr ℚ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                      have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℚ q2 (Nat.cast (g x))) q3 q5
                                      have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (@Cash.Rules.natNonneg ℚ q2 (g x))
                                      have q8 := @Cash.Proof.sendCmp ℚ q2 ℕ (Cash.embeddingNat ℚ) Cash.Proof.Kind.ge (h x) 1 (And.right hh x)
                                      let q9 : ℚ := Cash.Proof.pre (Nat.cast (h x)) 1 Cash.Proof.eps
                                      have q10 := @Cash.Proof.cLeaf ℚ q2 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℚ q2 (Nat.cast (h x))) q10
                                      have q12 := @Cash.Proof.aj ℚ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                                      have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℚ q2 1) q11 q12
                                      have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℚ q2 q4) rfl
                                      have q15 := Cash.Proof.preL (Nat.cast (g x)) _ _ _ 1 (@Cash.Proof.epsL ℚ q2 q9)
                                      have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q15 rfl
                                      let q17 := Cash.Proof.pre (Nat.cast (g x)) 1 q9
                                      have q18 := @Cash.Proof.ajs ℚ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4) (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
                                      have q19 := Cash.Proof.hmul _ _ _ _ _ q7 (Cash.Proof.certify _ _ _ _ q13 q8) (Cash.Proof.mulR _ _ _ _ _ _ q14 q16 q18)
                                      have q20 := @Cash.Proof.aLeaf ℚ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q21 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNat ℚ q2 1) (@Cash.Proof.normOne ℚ q2) q20
                                      have q22 := @Cash.Proof.cLeaf ℚ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                      have q23 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 1) Cash.Proof.eps) _ _ q21 q22
                                      have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                                      let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
                                      have q26 := @Cash.Proof.normMul ℚ _ (Nat.cast (g x)) (Nat.cast (h x)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q4) (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) q25 (@Cash.Proof.normAtom ℚ q2 (Nat.cast (g x)))
                                        (@Cash.Proof.normAtom ℚ q2 (Nat.cast (h x))) q24
                                      have q27 := Eq.trans (@Cash.Rules.castNatMul ℚ q2 (g x) (h x)) q26
                                      have q28 := @Cash.Proof.ajs ℚ q2 q25 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                      have q31 := @Cash.Proof.sendCmp ℚ q2 ℕ (Cash.embeddingNat ℚ) Cash.Proof.Kind.ge (g x) 1 (And.right hg x)
                                      have q32 := @Cash.Proof.cLeaf ℚ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℚ q2 (Nat.cast (g x))) q32
                                      let q34 := Cash.Proof.leaf ⟨0, 1, 0⟩ q4
                                      have q35 := @Cash.Proof.aj ℚ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q34
                                      have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℚ q2 1) q33 q35
                                      have q37 := @Cash.Proof.aLeaf ℚ q2 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q38 := @Cash.Proof.aj ℚ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q25 q34)
                                      have q39 := Cash.Proof.both _ _ _ _ _ _ _ q37 (@Cash.Proof.aj ℚ q2 q25 q34) q38
                                      have q43 := fun (q1 : ¬g x * h x ≤ 1) => have q29 := (@Cash.Proof.sendGap ℚ q2 ℕ (Cash.embeddingNat ℚ) 1 (g x * h x) rfl (Cash.Proof.negLE _ _ _ q1) :); have q30 := (Cash.Proof.certify _ _ _ _
                                        (Cash.Proof.normSub _ _ _ _ _ q27 q23 q28) q29 :); have q40 := (Cash.Proof.hadd _ _ _ _ _ q30 (Cash.Proof.certify _ _ _ _ q36 q31) q39 :); have q41 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _
                                        (@Cash.Proof.hpos ℚ q2 (⟨1, 0, 0⟩) rfl) q40 (@Cash.Proof.right0 ℚ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℚ _ _ _ _ rfl) (@Cash.Proof.azl ℚ _ _)) :);
                                        have q42 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q19 q41 (@Cash.Proof.both ℚ _ _ _ q25 q34 _ _ _ (@Cash.Proof.cLeaf ℚ _ q17 _ _ rfl) q32
                                        (@Cash.Proof.azl ℚ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q42 :)
                                      exact Classical.byContradiction q43)⟩

namespace Market

def fee (P : Market V S) : ℝ := P.m * P.c + P.μ * log 2

def spread (P : Market V S) : ℝ := 2 * P.fee / log 2

lemma fee_pos (P : Market V S) : 0 < P.fee := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (@Tune.mpos V P.toTune)
   have q4 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (@Cash.Rules.natNonneg ℝ q2 P.c)
   have q5 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Nat.cast P.c) 1 Cash.Proof.eps)
   have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL P.m _ _ _ 1 q5) rfl
   have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q8 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
   have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL P.μ _ _ _ 1 q8) rfl
   have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 P.μ) (@Cash.Proof.normAtom ℝ q2 (log 2)) q9
   have q11 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) q6) q10 (@Cash.Proof.aj ℝ _ _ _)
   have q12 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre P.m 1 (Cash.Proof.pre (Nat.cast P.c) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre P.μ 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q14 := Cash.Proof.both _ _ _ _ _ _ _ q12 q13 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q11 q14) (@Cash.Proof.azl ℝ _ _)
   have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 P.μ) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (@Tune.μpos V P.toTune)
   have q18 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (log 2)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) log2pos
   have q21 := fun (q1 : ¬0 < fee P) => have q16 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 (Cash.Proof.negLT _ _ _ q1) :); have q19 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q16 (Cash.Proof.hmul _ _ _ _ _ q17 q18 q9)
     (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :); have q20 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q3 q4 q6) q19 q12 :);
     (Cash.Proof.hfalse q20 :)
   exact Classical.byContradiction q21)

lemma spread_pos (P : Market V S) : 0 < P.spread := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q4 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (fee P) 1 Cash.Proof.eps)
   have q5 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q4 rfl
   have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 2) (@Cash.Proof.normAtom ℝ q2 (fee P)) q5
   have q7 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps)
   have q8 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL (fee P) _ _ _ 1 q7) rfl
   have q9 := Cash.Proof.normMul _ _ _ _ _ q6 (@Cash.Proof.normAtom ℝ q2 ((log 2)⁻¹)) q8
   have q10 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (2 * fee P) (log 2)) q9
   have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (fee P) 1 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps)) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q10 q11) (@Cash.Proof.azl ℝ _ _)
   have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q15 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (fee P) 1 Cash.Proof.eps))
   have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (fee P)) q14 q15
   have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (@fee_pos V S P)
   have q20 := fun (q18 : 0 < (log 2)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ((log 2)⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q2)
     (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q18
   have q22 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (log 2)) q22
   have q24 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))
   have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q23 q24
   have q27 := fun (q21 : log 2 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 q21
   have q28 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 (log 2)))
   have q30 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q31 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (log 2)) q14 (@Cash.Proof.azr ℝ _ _)) log2pos
   have q33 := fun (q29 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q29 q31 q30)
   have q34 := Or.resolve_right (Or.imp q20 q27 (And.left q28)) q33
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (fee P) _ _ _ 1 q7) rfl
   have q36 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (fee P) 1 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps))
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q36 (@Eq.refl Bool true)
   have q38 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q17 q34 q35) (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q37
   have q40 := fun (q1 : ¬0 < spread P) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (Cash.Proof.negLT _ _ _ q1) :); have q39 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q38 (@Cash.Proof.cLeaf ℝ _ _ _ _
     (@Eq.refl Bool true)) :); (Cash.Proof.hfalse q39 :)
   exact Classical.byContradiction q40)

/-- Already including the kβ part of the budget. -/
def Quote (P : Market V S) (M : Layout V A) (u : A → UnitAddCircle) (b : ℝ) : Prop :=
  ∀ τ, P.Serves M u τ (b + P.μ * τ * log 2)


variable {M : Layout V A} {u v : A → UnitAddCircle} {b c : ℝ}

lemma Quote.mono (h : P.Quote M u b) (e : b ≤ c) : P.Quote M u c :=
  fun τ => (h τ).mono (by (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           let q3 := P.μ * Nat.cast τ * log 2
                           let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                           have q5 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 b) q5
                           have q7 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                           have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 c) q6 q7
                           have q9 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ q8 e
                           have q10 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Nat.cast τ) 1 Cash.Proof.eps)
                           have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL P.μ _ _ _ 1 q10) rfl
                           have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 P.μ) (@Cash.Proof.normAtom ℝ q4 (Nat.cast τ)) q11
                           have q13 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
                           have q14 := Cash.Proof.preL P.μ _ _ _ 1 (Cash.Proof.preL (Nat.cast τ) _ _ _ 1 q13)
                           have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 (@Eq.refl Bool true)
                           have q16 := Cash.Proof.normMul _ _ _ _ _ q12 (@Cash.Proof.normAtom ℝ q4 (log 2)) q15
                           have q17 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b) q16 (@Cash.Proof.ajs ℝ _ _ _)
                           have q18 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 c) q16 (@Cash.Proof.ajs ℝ _ _ _)
                           have q19 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre c 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q20 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre P.μ 1 (Cash.Proof.pre (Nat.cast τ) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q21 := Cash.Proof.both _ _ _ _ _ _ _ q20 q19 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                           have q22 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps))
                           have q23 := Cash.Proof.both _ _ _ _ _ _ _ q20 q22 (@Cash.Proof.azl ℝ _ _)
                           have q24 := Cash.Proof.normSub _ _ _ _ _ q17 (Cash.Proof.normNeg _ _ _ q18 q21) q23
                           have q26 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q27 := Cash.Proof.both _ _ _ _ _ _ _ q19 q26 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                           have q29 := fun (q1 : ¬b + q3 ≤ c + q3) => have q25 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 (@Cash.Proof.negLE ℝ _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q9 q25 q27) :)
                           exact Classical.byContradiction q29))

lemma Quote.adjust (h : P.Quote M u b) (he : ∀ a, v a = u a) (e : b ≤ c) :
    P.Quote M v c :=
  (funext he).symm ▸ h.mono e

variable [Fintype V] [Nonempty V]

lemma quote_sum {I : Type} [Fintype I] {u : I → A → UnitAddCircle} {d : ℕ}
    (hd : Fintype.card I ≤ 2^d) (h : ∀ i, P.Quote M (u i) b) :
    P.Quote M (fun a => ∑ i, u i a) (b + P.fee * d) :=
  fun τ => (Tune.serves_sum hd (fun i => h i (τ+d))).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                               let qq2 := P.toTune
                                                               let qq3 := qq2.μ
                                                               have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                               let qq5 := qq2.m
                                                               let qq6 : ℝ := Nat.cast qq2.c
                                                               let qq7 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                               let qq8 : ℝ := Cash.Proof.pre (Nat.cast d) 1 Cash.Proof.eps
                                                               have qq9 := Cash.Proof.preL qq3 _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq8)
                                                               have qq10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq9 rfl
                                                               let qq11 : ℝ := Cash.Proof.pre (Nat.cast τ) 1 Cash.Proof.eps
                                                               have qq12 := Cash.Proof.preL qq3 _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq11)
                                                               have qq13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq12 rfl
                                                               have qq14 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 1 qq8)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 1 qq11))
                                                               have qq15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq3) (@Eq.trans ℝ _ _ _ (@Cash.Rules.castNatAdd ℝ _ τ d) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _
                                                                 (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.ajs ℝ _ _ _))) (Cash.Proof.mulR _ _ _ _ _ _ qq10 qq13 qq14)
                                                               have qq16 := Cash.Proof.preR (log 2) _ _ _ 1 (@Cash.Proof.epsR ℝ qq7 qq11)
                                                               have qq17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq3 _ _ _ 1 qq16) (@Eq.refl Bool true)
                                                               have qq18 := Cash.Proof.preR (log 2) _ _ _ 1 (@Cash.Proof.epsR ℝ qq7 qq8)
                                                               have qq19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq3 _ _ _ 1 qq18) (@Eq.refl Bool true)
                                                               have qq20 := Cash.Proof.mulL _ _ _ _ _ _ qq17 qq19 (@Cash.Proof.ajs ℝ _ _ _)
                                                               have qq21 := Cash.Proof.normMul _ _ _ _ _ qq15 (@Cash.Proof.normAtom ℝ qq7 (log 2)) qq20
                                                               have qq22 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 b) qq21 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                               have qq23 := @Cash.Proof.epsL ℝ qq7 (Cash.Proof.pre qq6 1 Cash.Proof.eps)
                                                               have qq24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq5 _ _ _ 1 qq23) rfl
                                                               have qq25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq5) (@Cash.Proof.normAtom ℝ qq7 qq6) qq24
                                                               have qq26 := Cash.Proof.preL qq6 _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq8)
                                                               have qq27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq5 _ _ _ 1 qq26) (@Eq.refl Bool true)
                                                               have qq28 := Cash.Proof.normMul _ _ _ _ _ qq25 (@Cash.Proof.normAtom ℝ qq7 (Nat.cast d)) qq27
                                                               have qq29 := Cash.Proof.normAdd _ _ _ _ _ qq22 qq28 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                               have qq30 := @Cash.Proof.epsL ℝ qq7 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
                                                               have qq31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq3 _ _ _ 1 qq30) rfl
                                                               have qq32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq3) (@Cash.Proof.normAtom ℝ qq7 (log 2)) qq31
                                                               have qq33 := Cash.Proof.normAdd _ _ _ _ _ qq25 qq32 (@Cash.Proof.aj ℝ _ _ _)
                                                               have qq34 := Cash.Proof.preL (log 2) _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq8)
                                                               have qq35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq3 _ _ _ 1 qq34) (@Eq.refl Bool true)
                                                               let qq36 := Cash.Proof.pre qq5 1 (Cash.Proof.pre qq6 1 qq8)
                                                               let qq37 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq36
                                                               let qq38 := Cash.Proof.pre qq3 1 (Cash.Proof.pre (log 2) 1 qq8)
                                                               let qq39 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq38
                                                               have qq40 := Cash.Proof.mulL _ _ _ _ _ _ qq27 qq35 (@Cash.Proof.ajs ℝ qq7 qq37 qq39)
                                                               have qq41 := Cash.Proof.normMul _ _ _ _ _ qq33 (@Cash.Proof.normAtom ℝ qq7 (Nat.cast d)) qq40
                                                               have qq42 := Cash.Proof.normAdd _ (fee P * Nat.cast d) _ _ _ (@Cash.Proof.normAtom ℝ qq7 b) qq41 (@Cash.Proof.ajs ℝ _ _ _)
                                                               have qq43 := Cash.Proof.normAdd _ _ _ _ _ qq42 (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normMul ℝ _ qq3 _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq3)
                                                                 (@Cash.Proof.normAtom ℝ _ _) qq13) (@Cash.Proof.normAtom ℝ qq7 (log 2)) qq17) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                               have qq44 := @Cash.Proof.cLeaf ℝ qq7 qq38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have qq45 := @Cash.Proof.cLeaf ℝ qq7 qq36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have qq46 := @Cash.Proof.both ℝ _ qq39 qq37 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq38) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq36) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq44 qq45
                                                                 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                               have qq47 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have qq48 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre qq3 1 (Cash.Proof.pre (log 2) 1 qq11)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have qq49 := Cash.Proof.both _ _ _ _ _ _ _ qq48 qq47 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                               have qq50 := Cash.Proof.both _ _ _ _ _ _ _ qq46 qq49 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                               have qq51 := Cash.Proof.normSub _ _ _ _ _ qq29 (Cash.Proof.normNeg _ _ _ qq43 qq50) qq50
                                                               have qq54 := fun (qq1 : ¬b + qq3 * Nat.cast (τ + d) * log 2 + qq5 * qq6 * Nat.cast d ≤ b + fee P * Nat.cast d + qq3 * Nat.cast τ * log 2) =>
                                                                 have qq52 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq51 (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq53 := (Cash.Proof.hadd _ _ _ _ _ qq52 (@Cash.Proof.hz ℝ qq7)
                                                                 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z) :); (Cash.Proof.hfalse qq53 :)
                                                               exact Classical.byContradiction qq54))

lemma Quote.add (hu : P.Quote M u b) (hv : P.Quote M v c) :
    P.Quote M (fun a => u a + v a) (max b c + P.fee) := by
  let w : Bool → _ := fun b => if b then u else v
  have h (i : Bool) : P.Quote M (w i) (max b c) := by
    cases i
    · exact hv.mono (le_max_right ..)
    · exact hu.mono (le_max_left ..)
  simpa [w] using quote_sum (d := 1) (by simp) h

end Market

namespace Session

variable [Fintype X] [Fintype Y] [Fintype V] [Nonempty V]
  (s : Session P K) {T : X → K} {U : Y → K}
  {L : Layout S X} {N : Layout S Y} {M : Layout V A}


omit [Fintype V] [Nonempty V] in
lemma upper (ht : T ≠ 0) {b : ℝ}
    (h : ∀ {A : Type} (M : Layout V A) {g}, Box ((M.map P.inc).prod L) g →
      ∀ {χ β}, Admits s.v χ β → P.Quote M (reply g χ T) (b + s.k * β)) :
    s.q L T ≤ b :=
  by
    refine Good.bound ?_ ht
    intro A M g hg χ β hχ τ
    exact (h M hg hχ τ).mono (by (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1 _
                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                  have q4 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre β 1 Cash.Proof.eps)
                                  have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL s.k _ _ _ 1 q4) rfl
                                  have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 s.k) (@Cash.Proof.normAtom ℝ q3 β) q5
                                  have q7 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 b) q6 (@Cash.Proof.ajs ℝ _ _ _)
                                  have q8 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (Nat.cast τ) 1 Cash.Proof.eps)
                                  have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL P.μ _ _ _ 1 q8) rfl
                                  have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 P.μ) (@Cash.Proof.normAtom ℝ q3 (Nat.cast τ)) q9
                                  have q11 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
                                  have q12 := Cash.Proof.preL P.μ _ _ _ 1 (Cash.Proof.preL (Nat.cast τ) _ _ _ 1 q11)
                                  have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 (@Eq.refl Bool true)
                                  have q14 := Cash.Proof.normMul _ _ _ _ _ q10 (@Cash.Proof.normAtom ℝ q3 (log 2)) q13
                                  have q15 := Cash.Proof.normAdd _ _ _ _ _ q7 q14 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                  have q16 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ b _ _ _ _ (@Cash.Proof.normAtom ℝ q3 b) q14 (@Cash.Proof.ajs ℝ _ _ _)) q6 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                    (@Cash.Proof.aj ℝ _ _ _))
                                  have q17 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q18 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre s.k 1 (Cash.Proof.pre β 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q19 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre P.μ 1 (Cash.Proof.pre (Nat.cast τ) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                  have q21 := Cash.Proof.both _ _ _ _ _ _ _ q20 q17 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                  have q22 := Cash.Proof.normSub _ _ _ _ _ q15 (Cash.Proof.normNeg _ _ _ q16 q21) q21
                                  have q25 := fun (q1 : ¬b + s.k * β + P.μ * Nat.cast τ * log 2 ≤ b + P.μ * Nat.cast τ * log 2 + s.k * β) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q22 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                    have q24 := (Cash.Proof.hadd _ _ _ _ _ q23 (@Cash.Proof.hz ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z) :); (Cash.Proof.hfalse q24 :)
                                  exact Classical.byContradiction q25))

lemma ask (ht : T ≠ 0) {g χ β}
    (hg : Box ((M.map P.inc).prod L) g) (hχ : Admits s.v χ β) :
    P.Quote M (reply g χ T) (s.q L T + s.k * β) :=
  fun τ => (s.good L ht M hg hχ τ).mono (by (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1 qi2 _ _
                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                             have q4 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (Nat.cast τ) 1 Cash.Proof.eps)
                                             have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL P.μ _ _ _ 1 q4) rfl
                                             have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 P.μ) (@Cash.Proof.normAtom ℝ q3 (Nat.cast τ)) q5
                                             have q7 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
                                             have q8 := Cash.Proof.preL P.μ _ _ _ 1 (Cash.Proof.preL (Nat.cast τ) _ _ _ 1 q7)
                                             have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 (@Eq.refl Bool true)
                                             have q10 := Cash.Proof.normMul _ _ _ _ _ q6 (@Cash.Proof.normAtom ℝ q3 (log 2)) q9
                                             have q11 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (q s L T)) q10 (@Cash.Proof.ajs ℝ _ _ _)
                                             have q12 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre β 1 Cash.Proof.eps)
                                             have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL s.k _ _ _ 1 q12) rfl
                                             have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 s.k) (@Cash.Proof.normAtom ℝ q3 β) q13
                                             have q15 := Cash.Proof.normAdd _ _ _ _ _ q11 q14 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                             have q16 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (q s L T)) q14 (@Cash.Proof.ajs ℝ _ _ _)) q10 (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                               (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                             have q17 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (q s L T) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q18 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre s.k 1 (Cash.Proof.pre β 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q19 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre P.μ 1 (Cash.Proof.pre (Nat.cast τ) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q20 := Cash.Proof.both _ _ _ _ _ _ _ q19 q18 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                             have q21 := Cash.Proof.both _ _ _ _ _ _ _ q20 q17 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                             have q22 := Cash.Proof.normSub _ _ _ _ _ q15 (Cash.Proof.normNeg _ _ _ q16 q21) q21
                                             have q25 := fun (q1 : ¬q s L T + P.μ * Nat.cast τ * log 2 + s.k * β ≤ q s L T + s.k * β + P.μ * Nat.cast τ * log 2) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q22
                                               (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q24 := (Cash.Proof.hadd _ _ _ _ _ q23 (@Cash.Proof.hz ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z) :); (Cash.Proof.hfalse q24 :)
                                             exact Classical.byContradiction q25))

lemma q_iso_le (ht : T ≠ 0) (hu : U ≠ 0)
    (e : Y ≃ X) (he : N.Local L e) (h : ∀ y, T (e y) = U y) :
    s.q L T ≤ s.q N U := by
  refine s.upper ht ?_
  intro A M g hg χ β hχ
  have hf : ((M.map P.inc).prod N).Local ((M.map P.inc).prod L) (fun a => (a.1,e a.2)) :=
    fun _ _ _ h => ⟨h.1, he _ h.2⟩
  exact (s.ask hu (hg.pull hf) hχ).adjust (by simp only [reply, ← e.sum_comp, h, implies_true]) le_rfl

lemma q_collapse (ht : T ≠ 0) (f : S → S) (hf : f ∘ P.inc = P.inc) :
    s.q L T ≤ s.q (L.map f) T := by
  refine s.upper ht ?_
  intro A M g hg χ β hχ
  refine s.ask ht ⟨?_,hg.2⟩ hχ
  simpa [Layout.map_prod, ← Layout.map_comp, hf] using hg.1.map f

variable (L)

lemma q_add {U : X → K} (ht : T ≠ 0) (hu : U ≠ 0) (ha : T + U ≠ 0) :
    s.q L (T + U) ≤ max (s.q L T) (s.q L U) + P.fee := by
  refine s.upper ha ?_
  intro A M g hg χ β hχ
  exact ((s.ask ht hg hχ).add (s.ask hu hg hχ)).adjust
    (by simp [reply, Finset.sum_add_distrib]) (by (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qqi1 qqi2 _ _
                                                   let qq2 := q s L T
                                                   let qq3 := qq2 + s.k * β
                                                   let qq4 := q s L U
                                                   let qq5 := qq4 + s.k * β
                                                   let qq6 := max qq3 qq5
                                                   let qq7 := max qq2 qq4
                                                   let qq9 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                   let qq10 := max qq3 qq5
                                                   have qq11 := @Cash.Proof.epsL ℝ qq9 (Cash.Proof.pre β 1 Cash.Proof.eps)
                                                   have qq12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL s.k _ _ _ 1 qq11) rfl
                                                   have qq13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 s.k) (@Cash.Proof.normAtom ℝ qq9 β) qq12
                                                   have qq14 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq2) qq13 (@Cash.Proof.aj ℝ _ _ _)
                                                   let qq15 := Cash.Proof.pre qq6 1 Cash.Proof.eps
                                                   have qq16 := @Cash.Proof.cLeaf ℝ qq9 qq15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have qq17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq6) qq16
                                                   let qq18 := Cash.Proof.pre s.k 1 (Cash.Proof.pre β 1 Cash.Proof.eps)
                                                   let qq19 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq18
                                                   let qq20 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq15
                                                   let qq21 := Cash.Proof.pre qq2 1 Cash.Proof.eps
                                                   let qq22 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq21
                                                   let qq23 := Cash.Proof.node qq19 qq20
                                                   have qq24 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq9 qq19 qq20) (@Cash.Proof.aj ℝ qq9 qq22 qq23)
                                                   have qq26 := fun (qq8 : qq10 = qq3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq14 qq17 qq24) qq8
                                                   have qq29 := fun (qq27 : qq10 = qq5) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ qq5 qq6 _ qq20 _ (@Cash.Proof.normAdd ℝ _ qq4 _ _ qq19 _
                                                     (@Cash.Proof.normAtom ℝ _ qq4) qq13 (@Cash.Proof.ajs ℝ _ _ qq19)) qq17 (@Cash.Proof.aj ℝ _ _ qq20)) qq27
                                                   have qq30 := And.right (And.right (@Cash.Rules.max_rule ℝ qq9 qq3 qq5))
                                                   have qq32 := @Cash.Proof.cLeaf ℝ qq9 qq21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have qq33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq2) qq32
                                                   let qq34 := Cash.Proof.pre qq7 1 Cash.Proof.eps
                                                   let qq35 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq34
                                                   have qq36 := @Cash.Proof.ajs ℝ qq9 qq35 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq21)
                                                   have qq37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq7) qq33 qq36
                                                   have qq38 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq37 (And.left (@Cash.Rules.max_rule ℝ qq9 qq2 qq4))
                                                   have qq39 := @Cash.Proof.ajs ℝ qq9 qq35 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Market.fee P) 1 Cash.Proof.eps))
                                                   have qq40 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq7) (@Cash.Proof.normAtom ℝ qq9 (Market.fee P)) qq39
                                                   have qq41 := @Cash.Proof.aj ℝ qq9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Market.fee P) 1 Cash.Proof.eps)) (Cash.Proof.node qq19 qq35)
                                                   have qq42 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq9 qq35 qq19) qq41
                                                   have qq43 := @Cash.Proof.cLeaf ℝ qq9 (Cash.Proof.pre (Market.fee P) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have qq44 := @Cash.Proof.cLeaf ℝ qq9 qq18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have qq45 := @Cash.Proof.cLeaf ℝ qq9 qq34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   let qq46 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq34
                                                   have qq47 := @Cash.Proof.both ℝ _ qq19 qq35 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq18) qq46 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq44 qq45 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
                                                   have qq48 := Cash.Proof.both _ _ _ _ _ _ _ qq43 qq47 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
                                                   have qq49 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ qq40 qq13 qq42) qq48
                                                   have qq50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ qq6 _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq6) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.ajs ℝ _ _ _)) qq49
                                                     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ qq43 (@Cash.Proof.right1 ℝ _ _ qq46 _ _ _ (@Cash.Proof.ajs ℝ _ _ qq46) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.azl ℝ _ _))
                                                   have qq52 := @Cash.Proof.cLeaf ℝ qq9 qq18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have qq53 := @Cash.Proof.left1 ℝ _ qq46 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq15) qq20 Cash.Proof.z qq46 qq16 (@Cash.Proof.azr ℝ qq9 qq46)
                                                   have qq54 := Cash.Proof.both _ _ _ _ _ _ _ qq52 qq53 (@Cash.Proof.azl ℝ qq9 qq46)
                                                   have qq55 := Cash.Proof.right1 _ _ _ _ _ qq54 (@Cash.Proof.aj ℝ qq9 qq22 qq46)
                                                   let qq59 := Cash.Proof.pre qq4 1 Cash.Proof.eps
                                                   have qq60 := And.left (And.right (@Cash.Rules.max_rule ℝ qq9 qq2 qq4))
                                                   have qq61 := @Cash.Proof.cLeaf ℝ qq9 qq59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have qq62 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq4) qq61
                                                   have qq63 := @Cash.Proof.ajs ℝ qq9 qq35 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq59)
                                                   have qq64 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq7) qq62 qq63
                                                   have qq65 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq64 qq60
                                                   have qq69 := fun (qq1 : ¬qq6 + Market.fee P ≤ qq7 + Market.fee P + s.k * β) => have qq51 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq50 (@Cash.Proof.negLE ℝ _ _ _ qq1) :);
                                                     have qq57 := (fun (qq31 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node qq22 qq23)) => have qq56 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq38
                                                     (Cash.Proof.hadd _ _ _ _ _ qq51 qq31 qq55) (@Cash.Proof.both ℝ _ _ qq35 qq22 qq46 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq21 _ _ rfl) qq45 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)) :);
                                                     (Cash.Proof.hfalse qq56 :) :); have qq68 := (fun (qq58 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.node qq19 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq59)) qq20)) =>
                                                     have qq66 := (Cash.Proof.hadd _ _ _ _ _ qq51 qq58 (@Cash.Proof.both ℝ _ _ _ _ qq20 _ qq46 _ (@Cash.Proof.right0 ℝ _ qq19 _ _ _ _ qq52 (@Cash.Proof.azl ℝ _ _)) qq53
                                                     (@Cash.Proof.aj ℝ _ _ qq46)) :); have qq67 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq65 qq66 (@Cash.Proof.both ℝ _ _ qq35 _ qq46 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq59 _ _ rfl) qq45
                                                     (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)) :); (Cash.Proof.hfalse qq67 :) :); (Or.elim (Or.imp qq26 qq29 qq30) qq57 qq68 :)
                                                   exact Classical.byContradiction qq69))


lemma q_smul_le (ht : T ≠ 0) {z : K} (hz : z ≠ 0) :
    s.q L (z • T) ≤ s.q L T + s.k * log (s.v z) := by
  refine s.upper (smul_ne_zero hz ht) ?_
  intro A M g hg χ β hχ
  exact (s.ask ht hg (hχ.mul (Real.exp_log (s.v.pos hz)).ge)).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                        rename_i qqi1 qqi2 _ _
                                                                        let qq2 := log (DFunLike.coe s.v z)
                                                                        let qq3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                        have qq4 := @Cash.Proof.epsL ℝ qq3 (Cash.Proof.pre β 1 Cash.Proof.eps)
                                                                        have qq5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL s.k _ _ _ 1 qq4) rfl
                                                                        have qq6 := @Cash.Proof.epsL ℝ qq3 (Cash.Proof.pre qq2 1 Cash.Proof.eps)
                                                                        have qq7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL s.k _ _ _ 1 qq6) (@Eq.refl Bool true)
                                                                        have qq8 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s.k 1 (Cash.Proof.pre qq2 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                          (Cash.Proof.pre s.k 1 (Cash.Proof.pre β 1 Cash.Proof.eps)))
                                                                        have qq9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 s.k) (@Cash.Proof.normAdd ℝ _ β qq2 _ _ _ (@Cash.Proof.normAtom ℝ _ β)
                                                                          (@Cash.Proof.normAtom ℝ _ qq2) (@Cash.Proof.ajs ℝ _ _ _)) (Cash.Proof.mulR _ _ _ _ _ _ qq7 qq5 qq8)
                                                                        have qq10 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (q s L T)) qq9 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                                                          (@Cash.Proof.aj ℝ _ _ _))
                                                                        have qq11 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (q s L T)) (@Cash.Proof.normMul ℝ _ _ qq2 _ _ _
                                                                          (@Cash.Proof.normAtom ℝ qq3 s.k) (@Cash.Proof.normAtom ℝ _ qq2) qq7) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normMul ℝ _ _ β _ _ _ (@Cash.Proof.normAtom ℝ qq3 s.k)
                                                                          (@Cash.Proof.normAtom ℝ _ β) qq5) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                        have qq12 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre s.k 1 (Cash.Proof.pre qq2 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                        have qq13 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre s.k 1 (Cash.Proof.pre β 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                        have qq14 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (q s L T) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                        have qq15 := Cash.Proof.both _ _ _ _ _ _ _ qq13 qq14 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                                                        have qq16 := Cash.Proof.both _ _ _ _ _ _ _ qq12 qq15 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                                                        have qq17 := Cash.Proof.normSub _ _ _ _ _ qq10 (Cash.Proof.normNeg _ _ _ qq11 qq16) qq16
                                                                        have qq20 := fun (qq1 : ¬q s L T + s.k * (β + qq2) ≤ q s L T + s.k * qq2 + s.k * β) => have qq18 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq17
                                                                          (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq19 := (Cash.Proof.hadd _ _ _ _ _ qq18 (@Cash.Proof.hz ℝ qq3) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z) :);
                                                                          (Cash.Proof.hfalse qq19 :)
                                                                        exact Classical.byContradiction qq20))

lemma q_smul (ht : T ≠ 0) {z : K} (hz : z ≠ 0) :
    s.q L (z • T) = s.q L T + s.k * log (s.v z) := by
  have h := s.q_smul_le L (smul_ne_zero hz ht) (inv_ne_zero hz)
  rw [inv_smul_smul₀ hz, map_inv₀, Real.log_inv] at h
  exact le_antisymm (s.q_smul_le L ht hz) (by (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qqi1 qqi2 _ _
                                               let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                               have qq3 := @Cash.Proof.normAtom ℝ qq2 (log (DFunLike.coe s.v z))
                                               have qq4 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (log (DFunLike.coe s.v z)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have qq5 := @Cash.Proof.epsL ℝ qq2 (Cash.Proof.pre (log (DFunLike.coe s.v z)) 1 Cash.Proof.eps)
                                               have qq6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL s.k _ _ _ 1 qq5) (@Eq.refl Bool true)
                                               have qq7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 s.k) (Cash.Proof.normNeg _ _ _ qq3 qq4) qq6
                                               have qq8 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (q s L (z • T))) qq7 (@Cash.Proof.ajs ℝ _ _ _)
                                               have qq9 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (q s L T) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have qq10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 (q s L T)) qq9
                                               have qq11 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s.k 1 (Cash.Proof.pre (log (DFunLike.coe s.v z)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                 (Cash.Proof.pre (q s L (z • T)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (q s L T) 1 Cash.Proof.eps))
                                               have qq12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq8 qq10 qq11) h
                                               have qq13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL s.k _ _ _ 1 qq5) rfl
                                               have qq14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 s.k) qq3 qq13
                                               have qq15 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (q s L T) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s.k 1 (Cash.Proof.pre (log
                                                 (DFunLike.coe s.v z)) 1 Cash.Proof.eps)))
                                               have qq16 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (q s L T)) qq14 qq15
                                               have qq17 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (q s L (z • T)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have qq18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 (q s L (z • T))) qq17
                                               have qq19 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s.k 1 (Cash.Proof.pre (log (DFunLike.coe s.v z)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                                 (q s L (z • T)) 1 Cash.Proof.eps))
                                               have qq20 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (q s L T) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s.k 1 (Cash.Proof.pre (log
                                                 (DFunLike.coe s.v z)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (q s L (z • T)) 1 Cash.Proof.eps)))
                                               have qq21 := Cash.Proof.normSub _ _ _ _ _ qq16 qq18 (Cash.Proof.left1 _ _ _ _ _ qq19 qq20)
                                               have qq24 := fun (qq1 : ¬q s L T + s.k * log (DFunLike.coe s.v z) ≤ q s L (z • T)) => have qq22 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq21 (@Cash.Proof.negLE ℝ _ _ _ qq1) :);
                                                 have qq23 := (Cash.Proof.hadd _ _ _ _ _ qq12 qq22 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) qq17 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse qq23 :)
                                               exact Classical.byContradiction qq24))

variable (N)

lemma q_inc_lower (ht : T ≠ 0) (hu : U ≠ 0) :
    s.q L T + s.k * s.ht U ≤ s.q (L.prod N) (tmul T U) := by
  classical
  obtain ⟨y,hy,e⟩ := (s.ht_spec hu).2
  have h := s.q_smul L ht hy
  rw [e, Real.log_exp] at h
  rw [← h]
  refine s.upper (smul_ne_zero hy ht) ?_
  intro A M g hg χ β hχ
  let R := (M.map P.inc).prod (L.prod N)
  have hf : R.Local ((M.map P.inc).prod L) (fun a => (a.1,a.2.1)) :=
    fun _ _ _ e => ⟨e.1, e.2.1⟩
  have hf' : R.Local N (fun a => a.2.2) := fun _ _ _ e => e.2.2

  have hf'' : R.Local N (fun _ => y) := fun _ _ _ _ => Layout.refl ..
  refine (s.ask (tmul_ne_zero ht hu) ((hg.pull hf).mul (box_eq hf'' hf')) hχ).adjust ?_ le_rfl
  simp [reply, Fintype.sum_prod_type, mul_ite, ite_smul, mul_comm (U y)]

lemma q_inc_upper (ht : T ≠ 0) (hu : U ≠ 0) :
    s.q (L.prod N) (tmul T U) ≤ s.q L T + s.k * s.ht U + P.spread * fmt Y := by
  refine s.upper (tmul_ne_zero ht hu) ?_
  intro A M g hg χ β hχ
  have hf (y : Y) : ((M.map P.inc).prod L).Local ((M.map P.inc).prod (L.prod N))
      (fun a => (a.1,a.2,y)) := fun _ _ _ e => ⟨e.1,e.2,Layout.refl ..⟩
  have h := Market.quote_sum (card_le_bits Y) (fun y =>
    s.ask ht (hg.pull (hf y)) (hχ.mul ((s.ht_spec hu).1 y)))
  apply h.adjust
  · simp [reply, Fintype.sum_prod_type_right, mul_comm]
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 _ _ _
     let qq2 := q s L T
     let qq3 := Market.fee P
     let qq4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have qq5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq6 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 1 Cash.Proof.eps))
     have qq7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq3) qq5 qq6
     have qq8 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq7 (@Market.fee_pos V S P)
     have qq10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have qq12 := fun (qq9 : 0 < (log 2)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq4)
       (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) qq9
     have qq14 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 (log 2)) qq14
     have qq16 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))
     have qq17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq4) qq15 qq16
     have qq19 := fun (qq13 : log 2 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq17 qq13
     have qq20 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq4 (log 2)))
     have qq22 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq23 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (log 2)) qq5 (@Cash.Proof.azr ℝ _ _)) log2pos
     have qq25 := fun (qq21 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq21 qq23 qq22)
     have qq26 := Or.resolve_right (Or.imp qq12 qq19 (And.left qq20)) qq25
     have qq27 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps)
     have qq28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq3 _ _ _ 1 qq27) rfl
     have qq29 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre (fmt Y) 1 Cash.Proof.eps)
     have qq30 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq29 rfl
     have qq31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq4 2) (@Cash.Proof.normAtom ℝ qq4 (fmt Y)) qq30
     let qq32 : ℝ := Cash.Proof.pre (Nat.cast (bits Y)) 1 Cash.Proof.eps
     have qq33 := Cash.Proof.preR (log 2) _ _ _ 1 (@Cash.Proof.epsR ℝ qq4 qq32)
     have qq34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq33 rfl
     have qq35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (Nat.cast (bits Y))) (@Cash.Proof.normAtom ℝ qq4 (log 2)) qq34
     have qq36 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (log 2) 1 qq32) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq37 := Cash.Proof.normSub _ _ _ _ _ qq31 (Cash.Proof.normNeg _ _ _ qq35 qq36) (@Cash.Proof.ajs ℝ _ _ _)
     have qq38 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq37 (bits_le Y)
     have qq39 := Cash.Proof.preL ((log 2)⁻¹) _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq32)
     have qq40 := Cash.Proof.preL qq3 _ _ _ 1 (Cash.Proof.preR (log 2) _ _ _ 1 qq39)
     have qq41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq40 rfl
     have qq42 := Cash.Proof.preL qq3 _ _ _ 1 (Cash.Proof.preL ((log 2)⁻¹) _ _ _ 1 qq29)
     have qq43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) qq42 (@Eq.refl Bool true)
     let qq44 := Cash.Proof.pre qq3 1 (Cash.Proof.pre (log 2) 1 (Cash.Proof.pre (log 2)⁻¹ 1 qq32))
     let qq45 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq44
     let qq46 := Cash.Proof.pre qq3 1 (Cash.Proof.pre (log 2)⁻¹ 1 (Cash.Proof.pre (fmt Y) 1 Cash.Proof.eps))
     let qq47 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq46
     have qq48 := Cash.Proof.mulR _ _ _ _ _ _ qq41 qq43 (@Cash.Proof.ajs ℝ qq4 qq45 qq47)
     have qq49 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq8 qq26 qq28) qq38 qq48
     have qq50 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre β 1 Cash.Proof.eps)
     have qq51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL s.k _ _ _ 1 qq50) rfl
     let qq52 := Cash.Proof.pre (Session.ht s U) 1 Cash.Proof.eps
     have qq53 := Cash.Proof.preL s.k _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq52)
     have qq54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq53 rfl
     let qq55 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s.k 1 qq52)
     let qq56 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s.k 1 (Cash.Proof.pre β 1 Cash.Proof.eps))
     have qq57 := Cash.Proof.mulR _ _ _ _ _ _ qq54 qq51 (@Cash.Proof.aj ℝ qq4 qq55 qq56)
     have qq58 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 s.k) (@Cash.Proof.normAdd ℝ _ β _ _ _ _ (@Cash.Proof.normAtom ℝ _ β) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.ajs ℝ _ _ _)) qq57
     have qq59 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) qq58 (@Cash.Proof.right1 ℝ _ qq55 qq56 _ _ _ (@Cash.Proof.ajs ℝ _ _ qq56) (@Cash.Proof.aj ℝ _ qq55 _))
     have qq60 := Cash.Proof.preL qq3 _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq32)
     have qq61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq60 rfl
     have qq62 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq3) (@Cash.Proof.normAtom ℝ qq4 (Nat.cast (bits Y))) qq61
     let qq63 := Cash.Proof.pre qq3 1 qq32
     let qq64 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq63
     have qq65 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node qq64 qq55) (Cash.Proof.node qq56 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 1 Cash.Proof.eps)))
     have qq66 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq4 qq55 qq64) qq65
     have qq67 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre qq3 1 Cash.Proof.eps)
     have qq68 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq67 rfl
     have qq69 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq4 2) (@Cash.Proof.normAtom ℝ qq4 qq3) qq68
     have qq70 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL qq3 _ _ _ 1 qq27) rfl
     have qq71 := Cash.Proof.normMul _ _ _ _ _ qq69 (@Cash.Proof.normAtom ℝ qq4 ((log 2)⁻¹)) qq70
     have qq72 := Eq.trans (@Cash.Rules.div_rule ℝ qq4 (2 * qq3) (log 2)) qq71
     have qq73 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq42 rfl
     have qq74 := Cash.Proof.normMul _ _ _ _ _ qq72 (@Cash.Proof.normAtom ℝ qq4 (fmt Y)) qq73
     have qq75 := Cash.Proof.normAdd _ (Market.spread P * fmt Y) _ _ _ (@Cash.Proof.normAdd ℝ _ qq2 _ _ qq55 _ (@Cash.Proof.normAtom ℝ qq4 qq2) (@Cash.Proof.normMul ℝ _ _ _ _ _ qq55 (@Cash.Proof.normAtom ℝ qq4 s.k)
       (@Cash.Proof.normAtom ℝ _ _) qq54) (@Cash.Proof.ajs ℝ _ _ qq55)) qq74 (@Cash.Proof.left0 ℝ _ qq55 _ qq47 _ _ (@Cash.Proof.ajs ℝ _ qq55 qq47) (@Cash.Proof.aj ℝ _ _ _))
     have qq76 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 s.k) (@Cash.Proof.normAtom ℝ qq4 β) qq51
     have qq77 := Cash.Proof.normAdd _ _ _ _ _ qq75 qq76 (@Cash.Proof.left1 ℝ _ _ _ qq56 _ _ (@Cash.Proof.ajs ℝ _ _ qq56) (@Cash.Proof.aj ℝ _ _ _))
     have qq78 := @Cash.Proof.cLeaf ℝ qq4 qq46 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have qq79 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre s.k 1 qq52) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq80 := Cash.Proof.both _ _ _ _ _ _ _ qq78 qq79 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq81 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre s.k 1 (Cash.Proof.pre β 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq82 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre qq2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq83 := Cash.Proof.both _ _ _ _ _ _ _ qq81 qq82 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq84 := Cash.Proof.both _ _ _ _ _ _ _ qq80 qq83 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq85 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ qq59 qq62 qq66) (Cash.Proof.normNeg _ _ _ qq77 qq84) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ qq64 qq55 _ _ _ _ _ (@Cash.Proof.aj ℝ _ qq64 _) qq79
       (@Cash.Proof.azr ℝ _ _)) qq83 (@Cash.Proof.azr ℝ _ _))
     have qq89 := fun (qq87 : log 2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq17 qq87
     have qq91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (log 2) _ _ _ 1 qq27) rfl
     have qq92 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (log 2)) (@Cash.Proof.normAtom ℝ qq4 ((log 2)⁻¹)) qq91
     have qq93 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (log 2) 1 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq94 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq4) (Cash.Proof.normNeg _ _ _ qq92 qq93) (@Cash.Proof.aj ℝ _ _ _)
     have qq96 := fun (qq90 : log 2 * (log 2)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq94 qq90
     have qq99 := fun (qq97 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ _ _ _ qq97 qq23 qq22)
     have qq100 := Or.resolve_left (Or.imp qq89 qq96 (And.right (And.right qq20))) qq99
     have qq101 := Cash.Proof.preL (log 2) _ _ _ 1 (Cash.Proof.preB ((log 2)⁻¹) _ _ _ 1 1 qq29)
     have qq102 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preR qq3 _ _ _ 1 qq101) (@Eq.refl Bool true)
     have qq103 := Cash.Proof.preR qq3 _ _ _ 1 (Cash.Proof.preL (log 2) _ _ _ 1 qq39)
     have qq104 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq103 (@Eq.refl Bool true)
     let qq105 := Cash.Proof.pre qq3 1 (Cash.Proof.pre (log 2) 1 (Cash.Proof.pre (log 2)⁻¹ 2 (Cash.Proof.pre (fmt Y) 1 Cash.Proof.eps)))
     let qq106 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq105
     have qq107 := Cash.Proof.mulR _ _ _ _ _ _ qq104 qq102 (@Cash.Proof.ajs ℝ qq4 qq45 qq106)
     have qq108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq63) (@Eq.refl Bool true)
     have qq109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq46) (@Eq.refl Bool true)
     let qq110 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq46
     have qq111 := Cash.Proof.mulR _ _ _ _ _ _ qq108 qq109 (@Cash.Proof.aj ℝ qq4 qq64 qq110)
     have qq112 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node qq64 qq110) (Cash.Proof.node qq106 qq45)
     have qq113 := Cash.Proof.heqMul _ _ _ qq100 (Cash.Proof.mulL _ _ _ _ _ _ qq111 qq107 qq112)
     have qq114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq63) (@Eq.refl Bool true)
     have qq115 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq46) (@Eq.refl Bool true)
     let qq116 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq63
     have qq117 := Cash.Proof.mulL _ _ _ _ _ _ qq114 qq115 (@Cash.Proof.aj ℝ qq4 qq116 qq47)
     have qq118 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq105) (@Eq.refl Bool true)
     have qq119 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq44) (@Eq.refl Bool true)
     let qq120 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq105
     let qq121 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq44
     have qq122 := Cash.Proof.mulL _ _ _ _ _ _ qq118 qq119 (@Cash.Proof.aj ℝ qq4 qq120 qq121)
     have qq123 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node qq116 qq47) (Cash.Proof.node qq120 qq121)
     have qq124 := Cash.Proof.heqMul _ _ _ qq113 (Cash.Proof.mulL _ _ _ _ _ _ qq117 qq122 qq123)
     have qq125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq46) rfl
     have qq126 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR qq3 _ _ _ 1 qq101) rfl
     let qq127 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq46
     let qq128 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq105
     have qq129 := Cash.Proof.mulL _ _ _ _ _ _ qq125 qq126 (@Cash.Proof.aj ℝ qq4 qq127 qq128)
     have qq130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq46) rfl
     have qq131 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq105) rfl
     have qq132 := @Cash.Proof.mulL ℝ _ qq127 qq128 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) qq110 qq106 (Cash.Proof.node qq110 qq106) qq130 qq131 (@Cash.Proof.aj ℝ qq4 qq110 qq106)
     have qq133 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ qq100 qq129) qq132
     have qq134 := Cash.Proof.hadd _ _ _ _ _ qq124 qq133 (@Cash.Proof.both ℝ _ _ _ qq110 qq106 qq116 qq121 _ (@Cash.Proof.left1 ℝ _ qq116 qq47 qq110 _ qq116 qq78 (@Cash.Proof.azr ℝ _ qq116)) (@Cash.Proof.left0 ℝ _ qq120 qq121 qq106 _ qq121
       (@Cash.Proof.cLeaf ℝ _ qq105 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ qq121)) (@Cash.Proof.aj ℝ _ qq116 qq121))
     have qq136 := @Cash.Proof.cLeaf ℝ qq4 qq44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq137 := Cash.Proof.both _ _ _ _ _ _ _ qq78 qq136 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq139 := fun (qq1 : ¬qq2 + s.k * (β + Session.ht s U) + qq3 * Nat.cast (bits Y) ≤ qq2 + s.k * Session.ht s U + Market.spread P * fmt Y + s.k * β) => have qq86 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq85
       (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq135 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq86 qq134 (@Cash.Proof.right0 ℝ _ qq116 qq121 _ qq110 _ (@Cash.Proof.left0 ℝ _ qq64 qq110 qq116 _ qq110 (@Cash.Proof.cLeaf ℝ _ qq63 _ _
       (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ qq110)) (@Cash.Proof.aj ℝ _ qq110 qq121)) :); have qq138 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq49 qq135 qq137 :); (Cash.Proof.hfalse qq138 :)
     exact Classical.byContradiction qq139)


end Session

namespace Market

def tensor (P : Market V S) (K : Type) [Field K] : P.Y → K :=
  fun y => P.pat y

lemma tensor_ne_zero (P : Market V S) (K : Type) [Field K] :
    P.tensor K ≠ 0 := by
  obtain ⟨y,hy⟩ := P.hits
  exact Function.ne_iff.mpr ⟨y, by simp [tensor, hy]⟩

end Market

lemma Session.q_pattern [Fintype V] [Nonempty V] (s : Session P K) (hk : s.k = 0) (n) :
    s.q ((P.L.map P.inc).pow n) (tpow (P.tensor K) n) ≤ P.m * n := by
  refine Good.bound ?_ (tpow_ne_zero (P.tensor_ne_zero K) n)
  intro A M g hg χ β hχ τ
  have hg' : Box (M.prod (P.L.pow n)) g := by
    apply Box.descend P
    rwa [Layout.map_prod, Layout.pow, Layout.map_pi]
  refine Tune.Serves.mono (b := P.m*n) ?_ (by (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qqi1 _ _
                                               let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                               have qq3 := @Cash.Proof.certify _ qq2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@Tune.μpos V P.toTune)
                                               have qq4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                               have qq5 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast τ) 1 Cash.Proof.eps))
                                               have qq6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Nat.cast τ)) qq4 qq5
                                               have qq7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq6 (@Cash.Rules.natNonneg ℝ qq2 τ)
                                               have qq8 := @Cash.Proof.epsL ℝ qq2 (Cash.Proof.pre (Nat.cast τ) 1 Cash.Proof.eps)
                                               have qq9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL P.μ _ _ _ 1 qq8) rfl
                                               have qq10 := @Cash.Proof.epsL ℝ qq2 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
                                               have qq11 := Cash.Proof.preL P.μ _ _ _ 1 (Cash.Proof.preL (Nat.cast τ) _ _ _ 1 qq10)
                                               have qq12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq11 (@Eq.refl Bool true)
                                               have qq13 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq2)
                                                 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) log2pos
                                               have qq14 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq3 qq7 qq9) qq13 qq12
                                               have qq15 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre s.k 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have qq16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 s.k) qq15
                                               have qq17 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s.k 1 Cash.Proof.eps))
                                               have qq18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) qq16 qq17
                                               have qq19 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq18 hk
                                               have qq20 := @Cash.Proof.epsR ℝ qq2 (Cash.Proof.pre s.k 1 Cash.Proof.eps)
                                               have qq21 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq20 rfl
                                               have qq22 := @Cash.Proof.epsL ℝ qq2 (Cash.Proof.pre β 1 Cash.Proof.eps)
                                               have qq23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL s.k _ _ _ 1 qq22) rfl
                                               have qq24 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ qq19 qq21) qq23
                                               have qq25 := @Cash.Proof.epsL ℝ qq2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)
                                               have qq26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL P.m _ _ _ 1 qq25) rfl
                                               have qq27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 P.m) (@Cash.Proof.normAtom ℝ qq2 (Nat.cast n)) qq26
                                               have qq28 := Cash.Proof.normAdd _ _ _ _ _ qq27 (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ qq2 (Nat.cast τ)) qq9)
                                                 (@Cash.Proof.normAtom ℝ _ _) qq12) (@Cash.Proof.ajs ℝ _ _ _)
                                               have qq29 := Cash.Proof.normAdd _ _ _ _ _ qq28 (@Cash.Proof.normMul ℝ _ _ β _ _ _ (@Cash.Proof.normAtom ℝ qq2 s.k) (@Cash.Proof.normAtom ℝ _ β) qq23) (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                 (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                               have qq30 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre P.μ 1 (Cash.Proof.pre (Nat.cast τ) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have qq31 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre s.k 1 (Cash.Proof.pre β 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have qq32 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre P.m 1 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have qq33 := Cash.Proof.both _ _ _ _ _ _ _ qq31 qq32 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                               have qq34 := Cash.Proof.both _ _ _ _ _ _ _ qq30 qq33 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                               have qq35 := Cash.Proof.normSub _ _ _ _ _ qq27 (Cash.Proof.normNeg _ _ _ qq29 qq34) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ qq32 (@Cash.Proof.azr ℝ _ _))
                                                 (@Cash.Proof.aj ℝ _ _ _))
                                               have qq39 := fun (qq1 : ¬P.m * Nat.cast n ≤ P.m * Nat.cast n + P.μ * Nat.cast τ * log 2 + s.k * β) => have qq36 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq35
                                                 (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq37 := (Cash.Proof.hadd _ _ _ _ _ qq24 qq36 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ qq31 (@Cash.Proof.azr ℝ _ _)) :);
                                                 have qq38 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq14 qq37 qq30 :); (Cash.Proof.hfalse qq38 :)
                                               exact Classical.byContradiction qq39))
  have e y : tpow (P.tensor K) n y = P.word n y • (1:K) := by
    simp [Market.tensor, Pattern.word]
  unfold reply
  simpa only [e, map_nsmul, smul_smul] using P.serves_pattern hg' (χ 1) τ

end OAI.NumberTheory.RankCircuits.PF
