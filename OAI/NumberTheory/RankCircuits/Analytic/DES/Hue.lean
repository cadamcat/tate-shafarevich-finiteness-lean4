-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Profile
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Euler

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Leaf Tally Zeta DirSeries
open scoped BigOperators

/-- Blend between rational and K. -/
def blend (c x y : ℝ) := c*y + (1-c)*x

variable (K : Type) [Field K] [NumberField K]

lemma one_d : 1 ≤ d K := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q3 := @to_charZero _ _ qi2
   have q4 := @Cash.Proof.normAtom ℝ q2 (Nat.cast (finrank ℚ K))
   have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast (finrank ℚ K)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q6 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (finrank ℚ K)) 1 Cash.Proof.eps))
   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q4 q5) q6
   have q9 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q10 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q2) (@Cash.Proof.normOne ℝ q2) q9
   have q11 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q10 q11
   have q13 := Cash.Proof.normSub _ _ _ _ _ q4 q12 (@Cash.Proof.ajs ℝ _ _ _)
   have q14 := @IsLocalRing.toNontrivial _ _ (@Field.instIsLocalRing K qi1)
   have q15 := @instIsSemisimpleModuleOfIsSimpleModule _ _ _ _ _ (@instIsSimpleModule ℚ Rat.instDivisionRing)
   have q16 := @instIsPrincipalIdealRingOfIsSemisimpleRing _ _ q15
   have q17 := @Free.of_divisionRing ℚ K Rat.instDivisionRing qi1.toDivisionRing.toAddCommGroup Algebra.toModule
   have q18 := @Flat.isTorsionFree _ _ _ _ _ (@Flat.of_free _ _ _ _ _ q17)
   have q19 := @free_of_finite_type_torsion_free' _ _ _ _ _ q16 Rat.isDomain (@to_finiteDimensional _ _ qi2) q18
   have q20 := @FaithfullyFlat.instOfNontrivialOfFree _ _ _ _ _ q14 q19
   have q21 := @Algebra.IsIntegral.of_finite _ _ _ _ _ (@to_finiteDimensional _ _ qi2)
   have q22 := @Algebra.IsSeparable.of_integral _ _ _ _ _ (@_root_.instIsDomain K Field.toSemifield) q21 Rat.instCharZero
   have q23 := @Algebra.IsSeparable.isAlgebraic _ _ _ _ _ Rat.nontrivial q22
   have q24 := @Algebra.IsAlgebraic.isSeparable_of_perfectField _ _ _ _ _ q23 (@PerfectField.ofCharZero _ _ Rat.instCharZero)
   have q25 := @Algebra.IsSeparable.isAlgebraic _ _ _ _ _ Rat.nontrivial q24
   have q26 := @FaithfullyFlat.instOfNontrivialOfFree _ _ _ _ _ q14 q19
   have q27 := @FaithfullyFlat.of_isIntegral_of_isDomain _ _ _ _ _ (@_root_.instIsDomain K Field.toSemifield) (@FaithfullyFlat.toFlat _ _ _ _ _ q20) (@Algebra.IsAlgebraic.isIntegral _ _ _ _ _ q25)
     (@FaithfullyFlat.faithfulSMul _ _ _ _ _ q26)
   have q28 := @Flat.isTorsionFree _ _ _ _ _ (@FaithfullyFlat.toFlat _ _ _ _ _ q27)
   have q29 := @finrank_pos _ _ _ _ _ (@commRing_strongRankCondition _ _ Rat.nontrivial) (@to_finiteDimensional _ _ qi2) Rat.isDomain q28 q14
   have q30 := @Cash.Proof.sendGap ℝ q2 ℕ (Cash.embeddingNat ℝ) 0 (finrank ℚ K) rfl q29
   have q32 := fun (q1 : ¬1 ≤ d K) => have q8 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q7 (Cash.Proof.negLE _ _ _ q1) :); have q31 := (Cash.Proof.hadd _ _ _ _ _ q8 (Cash.Proof.certify _ _ _ _ q13 q30)
     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q11 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q31 :)
   exact Classical.byContradiction q32)

def Hue (a : ℝ) := -(d K)⁻¹ ≤ a ∧ a ≤ 1

lemma hue_one : Hue K 1 := ⟨by (set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1 qi2
                                let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                have q5 := fun (q2 : 0 ≤ (d K)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)
                                  (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q2
                                let q7 := Cash.Proof.pre (d K) 1 Cash.Proof.eps
                                have q8 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (d K)) q8
                                have q10 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                                have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q9 q10
                                have q13 := fun (q6 : d K < 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 q6
                                have q14 := Or.imp q5 q13 (And.left (@Cash.Rules.inv_rule ℝ q3 (d K)))
                                have q16 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q16
                                have q18 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (d K)⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 ((d K)⁻¹)) q18
                                have q20 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (d K)⁻¹ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                have q25 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
                                have q26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (d K)) q17 (@Cash.Proof.ajs ℝ _ _ _)) (@one_d _ _ qi2)
                                have q27 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q26 (Cash.Proof.right0 _ _ _ _ _ q16 q25)
                                have q28 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q30 := fun (q1 : ¬-(d K)⁻¹ ≤ 1) => have q21 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q19 q17 q20) (Cash.Proof.negLE _ _ _ q1) :);
                                  have q22 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q21 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q16 (@Cash.Proof.azl ℝ _ _)) :); have q24 := (fun
                                  (q15 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K)⁻¹ 1 Cash.Proof.eps))) => have q23 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15 q22 q18 :);
                                  (Cash.Proof.hfalse q23 :) :); have q29 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_left q14 q24) q27 q28 :); (Cash.Proof.hfalse q29 :)
                                exact Classical.byContradiction q30), le_rfl⟩

variable {K}

lemma Hue.abs {a} (h : Hue K a) : |a| ≤ 1 := by (set_option backward.isDefEq.respectTransparency false in
                                                 rename_i qi1 qi2
                                                 let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                 have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q3
                                                 let q5 := Cash.Proof.pre (d K) 1 Cash.Proof.eps
                                                 have q6 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                 have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) q4 q6
                                                 have q8 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q7 (@one_d _ _ qi2)
                                                 have q11 := fun (q9 : 0 < (d K)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K))
                                                   (@Cash.Proof.normAtom ℝ q2 (d K)) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q9
                                                 have q13 := @Cash.Proof.cLeaf ℝ q2 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) q13
                                                 let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
                                                 have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q14 (@Cash.Proof.azl ℝ q2 q15)
                                                 have q18 := fun (q12 : d K ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 q12
                                                 have q19 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 (d K)))
                                                 have q21 := @Cash.Proof.cLeaf ℝ q2 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q23 := fun (q20 : Cash.Proof.Holds Cash.Proof.Kind.ge q15) => have q22 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q20 (@Cash.Proof.hadd ℝ _ _ _ _ _ _ (@Cash.Proof.hpos ℝ _ _ rfl) q8
                                                   (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q3 (@Cash.Proof.azl ℝ _ _))) q21 :); (Cash.Proof.hfalse q22 :)
                                                 have q24 := Or.resolve_right (Or.imp q11 q18 (And.left q19)) q23
                                                 let q25 := Cash.Proof.pre (d K)⁻¹ 1 Cash.Proof.eps
                                                 have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 q25) rfl
                                                 have q27 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q25)
                                                 have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
                                                 let q29 := Cash.Proof.pre (d K) 1 q25
                                                 have q30 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q25) (Cash.Proof.leaf ⟨1, 0, 0⟩ q29)
                                                 have q31 := Cash.Proof.hmul _ _ _ _ _ q8 q24 (Cash.Proof.mulL _ _ _ _ _ _ q26 q28 q30)
                                                 have q32 := @Cash.Proof.cLeaf ℝ q2 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ q25 _ _ rfl)) q32
                                                 let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
                                                 let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
                                                 have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q33 (@Cash.Proof.ajs ℝ q2 q34 q35)
                                                 have q37 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q36 (And.left h)
                                                 have q40 := fun (q38 : d K = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q16 q38
                                                 have q42 := @Cash.Proof.cLeaf ℝ q2 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q43 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) (@Cash.Proof.normAtom ℝ q2 (d K)) (@Cash.Proof.normAtom ℝ q2 ((d K)⁻¹))
                                                 have q44 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) q43 q28
                                                 have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q44 q42) (@Cash.Proof.aj ℝ _ _ _)
                                                 have q47 := fun (q41 : d K * (d K)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q45 q41
                                                 have q50 := fun (q48 : Cash.Proof.Holds Cash.Proof.Kind.eq q15) => have q49 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q48 (@Cash.Proof.hadd ℝ _ _ _ _ _ _ (@Cash.Proof.hpos ℝ _ _ rfl) q8
                                                   (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q3 (@Cash.Proof.azl ℝ _ _))) q21 :); (Cash.Proof.hfalse q49 :)
                                                 have q51 := Or.resolve_left (Or.imp q40 q47 (And.right (And.right q19))) q50
                                                 have q52 := Cash.Proof.hadd _ _ _ _ _ q37 q51 (@Cash.Proof.left0 ℝ _ q35 q34 _ _ _ (@Cash.Proof.right0 ℝ _ _ _ q35 _ _ (@Cash.Proof.ajs ℝ _ q35 _) (@Cash.Proof.aj ℝ _ _ _))
                                                   (@Cash.Proof.aj ℝ _ _ q34))
                                                 let q54 := Cash.Proof.pre |a| 1 Cash.Proof.eps
                                                 have q55 := @Cash.Proof.cLeaf ℝ q2 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q56 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (|a|)) q55
                                                 let q57 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
                                                 have q58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q56 (@Cash.Proof.ajs ℝ q2 q34 q57)
                                                 have q60 := fun (q53 : |a| = a) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q58 q53
                                                 have q62 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q63 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q62
                                                 let q64 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
                                                 have q65 := Cash.Proof.normSub _ _ _ _ _ q63 q56 (@Cash.Proof.ajs ℝ q2 q64 q57)
                                                 have q67 := fun (q61 : |a| = -a) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q65 q61
                                                 have q68 := And.right (And.right (@Cash.Rules.abs_rule ℝ q2 a))
                                                 have q71 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ a _ q64 _ (@Cash.Proof.normOne ℝ q2) q63 (@Cash.Proof.aj ℝ _ _ q64)) (And.right h)
                                                 have q72 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q73 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q54) q64
                                                 have q74 := Cash.Proof.both _ _ _ _ _ _ _ q72 q73 (@Cash.Proof.azl ℝ _ _)
                                                 have q75 := @Cash.Proof.cLeaf ℝ q2 q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q76 := Cash.Proof.both _ _ _ _ _ _ _ q75 q62 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                 have q80 := Cash.Proof.right0 _ _ _ _ _ q55 (@Cash.Proof.azl ℝ q2 q64)
                                                 have q81 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q64
                                                 have q83 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q35 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) Cash.Proof.z q35 q3 (@Cash.Proof.azl ℝ q2 q35)
                                                 let q84 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
                                                 have q85 := Cash.Proof.left0 _ _ _ _ _ q83 (@Cash.Proof.aj ℝ q2 q35 q84)
                                                 have q86 := Cash.Proof.both _ _ _ _ _ _ _ q85 q62 (@Cash.Proof.azr ℝ q2 (Cash.Proof.node q35 q84))
                                                 have q89 := fun (q1 : ¬|a| ≤ 1) => have q70 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|a|)) q4 (@Cash.Proof.ajs ℝ _ _ _))
                                                   (Cash.Proof.negLE _ _ _ q1) :); have q78 := (fun (q69 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q57 q34)) => have q77 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q69
                                                   (Cash.Proof.hadd _ _ _ _ _ q70 q71 q74) q76 :); (Cash.Proof.hfalse q77 :) :); have q79 := (Or.resolve_left (Or.imp q60 q67 (And.right q68)) q78 :);
                                                   have q82 := (Cash.Proof.hadd _ _ _ _ _ q70 q79 (Cash.Proof.left1 _ _ _ _ _ q80 q81) :); have q87 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q52 q82 q86 :);
                                                   have q88 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q31 q87 (@Cash.Proof.both ℝ _ _ _ q35 q84 _ _ _ q32 q42 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :);
                                                   (Cash.Proof.hfalse q88 :)
                                                 exact Classical.byContradiction q89)

variable [IsGalois ℚ K]

lemma gcard : (Fintype.card (Gal(K/ℚ)) : ℝ) = d K := by
  rw [d, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

variable {a b : ℝ}

set_option maxHeartbeats 4000000 in
/-- Identity bias a. -/
def law (ha : Hue K a) : Prob (Gal(K/ℚ)) where
  avg f := a * f 1 + (1-a) * 𝔼 σ, f σ
  avg_const c := by (suffices q0 : ∀ (i : Gal(K/ℚ)), @Eq ℝ (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ (@Distrib.toAdd ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (a * (fun (x : Gal(K/ℚ)) => c) (OfNat.ofNat
                       (nat_lit 1))) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (1 - a) ((fun x => c) i))) c from (by
                        set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1 qi2 _
                        have q1 := @to_charZero _ _ qi2
                        have q2 := @FloorSemiring.instCharZero ℝ semiring partialOrder FloorRing.toFloorSemiring
                        have q3 := @to_finiteDimensional _ _ qi2
                        have q4 := @instNonemptyOfInhabited (Gal(K/ℚ)) AlgEquiv.instInhabited
                        have q5 := @instHasMemberUnivOfNonempty _ _ q4
                        have q6 := @display_std ℝ instField (Gal(K/ℚ)) (Finset.expect Finset.univ) (expectSummator Finset.univ)
                        exact @Sums.pointwise _ _ _ _ _ _ false (expectEq Finset.univ) _ _ _ _ (@Sums.add ℝ _ _ _ _ _ _ _ _ (@Display.probability ℝ _ _ _ _ _ (@display_std ℝ _ _ _ _) _ rfl) (@Sums.mul_left ℝ _ _ _ _ _ _ _
                          (@Sums.self ℝ _ _ _ _ _ True.intro))) (@Display.probability _ _ _ _ _ _ q6 c rfl) True.intro q0)); intro; 
                                      (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := a * c + (1 - a) * c
                                       let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                       have q5 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre c 1 Cash.Proof.eps)
                                       have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q5) rfl
                                       have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 a) (@Cash.Proof.normAtom ℝ q4 c) q6
                                       have q8 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q8
                                       have q10 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                       have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q9 q10
                                       have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q5 rfl
                                       have q13 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL a _ _ _ 1 q5) rfl
                                       have q14 := Cash.Proof.mulL _ _ _ _ _ _ q12 q13 (@Cash.Proof.aj ℝ _ _ _)
                                       have q15 := Cash.Proof.normMul _ _ _ _ _ q11 (@Cash.Proof.normAtom ℝ q4 c) q14
                                       have q16 := Cash.Proof.normAdd _ _ _ _ _ q7 q15 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _))
                                       have q17 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre c 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 c) (Cash.Proof.normNeg _ _ _ q16 q17) q17
                                       have q19 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 c) => Cash.Proof.certify _ _ _ _ q18 q3
                                       have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 c) q17
                                       have q23 := fun (q20 : Cash.Proof.cmp Cash.Proof.Kind.gt c q2) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q16 q21 q17) q20
                                       have q25 := @Cash.Proof.mzl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                       have q26 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q4) q25
                                       have q28 := fun (q24 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q27 := (Cash.Proof.hadd _ _ _ _ _ q24 q26 (@Cash.Proof.azl ℝ q4 Cash.Proof.z) :); (Cash.Proof.hfalse q27 :)
                                       have q31 := fun (q1 : ¬q2 = c) => have q29 := (Or.resolve_left (Or.imp q19 q23 (Cash.Proof.neCases _ _ _ q1)) q28 :); have q30 := (Cash.Proof.hadd _ _ _ _ _ q29 (@Cash.Proof.hz ℝ q4)
                                         (@Cash.Proof.azl ℝ q4 Cash.Proof.z) :); (Cash.Proof.hfalse q30 :)
                                       exact Classical.byContradiction q31)
  avg_add f g := by (suffices q0 : ∀ (i : Gal(K/ℚ)), @Eq ℝ (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ (@Distrib.toAdd ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (a * (fun x => f x + g x) 1) (@HMul.hMul ℝ ℝ ℝ
                       (@instHMul ℝ (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (1 - a) ((fun x => f x + g x) i))) (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ (@Distrib.toAdd ℝ
                       (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ (@Distrib.toAdd ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (a * f 1)
                       (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (1 - a) (f i))) (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ (@Distrib.toAdd ℝ
                       (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (a * g 1) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring)))
                       (1 - a) (g i)))) from (by
                        set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1 qi2 _
                        have q1 := @to_charZero _ _ qi2
                        have q2 := @FloorSemiring.instCharZero ℝ semiring partialOrder FloorRing.toFloorSemiring
                        have q3 := @to_finiteDimensional _ _ qi2
                        have q4 := @instNonemptyOfInhabited (Gal(K/ℚ)) AlgEquiv.instInhabited
                        have q5 := @instHasMemberUnivOfNonempty _ _ q4
                        have q6 := @display_std ℝ instField (Gal(K/ℚ)) (Finset.expect Finset.univ) (expectSummator Finset.univ)
                        have q7 := @Display.probability _ _ _ _ _ _ q6 (a * f 1) rfl
                        have q8 := @Sums.self ℝ instField (Gal(K/ℚ)) (Finset.expect Finset.univ) (expectSummator Finset.univ) (fun i => f i) True.intro
                        have q9 := @Display.probability _ _ _ _ _ _ q6 (a * g 1) rfl
                        have q10 := @Sums.self ℝ instField (Gal(K/ℚ)) (Finset.expect Finset.univ) (expectSummator Finset.univ) (fun i => g i) True.intro
                        have q11 := Sums.add _ (Sums.add _ q7 (Sums.mul_left _ (1 - a) q8)) (Sums.add _ q9 (Sums.mul_left _ (1 - a) q10))
                        exact @Sums.pointwise _ _ _ _ _ _ false (expectEq Finset.univ) _ _ _ _ (@Sums.add ℝ _ _ _ _ _ _ _ _ (@Display.probability ℝ _ _ _ _ _ (@display_std ℝ _ _ _ _) _ rfl) (@Sums.mul_left ℝ _ _ _ _ _ _ _
                          (@Sums.self ℝ _ _ _ _ _ True.intro))) q11 True.intro q0)); intro; 
                                      (set_option backward.isDefEq.respectTransparency false in
                                       rename_i qi1 qi2 _ qi3
                                       have q2 := @to_charZero _ _ qi2
                                       let q3 := a * (f 1 + g 1) + (1 - a) * (f qi3 + g qi3)
                                       let q4 := a * f 1 + (1 - a) * f qi3 + (a * g 1 + (1 - a) * g qi3)
                                       let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                       let q7 := Cash.Proof.pre (f 1) 1 Cash.Proof.eps
                                       have q8 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q7)
                                       have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                                       have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) (@Cash.Proof.normAtom ℝ q6 (f 1)) q9
                                       let q11 := Cash.Proof.pre (f qi3) 1 Cash.Proof.eps
                                       have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q11) rfl
                                       have q13 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q11)
                                       have q14 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q13 rfl
                                       have q15 := Cash.Proof.mulL _ _ _ _ _ _ q12 q14 (@Cash.Proof.ajs ℝ _ _ _)
                                       have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ a _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normNeg ℝ _ a _ _ (@Cash.Proof.normAtom ℝ q6 a) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                                         (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q6 (f qi3)) q15
                                       have q17 := Cash.Proof.normAdd _ _ _ _ _ q10 q16 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                       let q18 := Cash.Proof.pre (g 1) 1 Cash.Proof.eps
                                       have q19 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q18)
                                       have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                                       have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) (@Cash.Proof.normAtom ℝ q6 (g 1)) q20
                                       let q22 := Cash.Proof.pre (g qi3) 1 Cash.Proof.eps
                                       have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q22) rfl
                                       have q24 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q22)
                                       have q25 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q24 rfl
                                       have q26 := Cash.Proof.mulL _ _ _ _ _ _ q23 q25 (@Cash.Proof.ajs ℝ _ _ _)
                                       have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ a _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normNeg ℝ _ a _ _ (@Cash.Proof.normAtom ℝ q6 a) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                                         (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q6 (g qi3)) q26
                                       have q28 := Cash.Proof.normAdd _ _ _ _ _ q21 q27 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                       let q29 := Cash.Proof.pre a 1 q11
                                       let q30 := Cash.Proof.pre a 1 q22
                                       have q31 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) (Cash.Proof.leaf ⟨0, 1, 0⟩ q30)
                                       have q32 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨1, 0, 0⟩ q22)
                                       let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 q18)
                                       let q34 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨1, 0, 0⟩ q22)
                                       have q35 := Cash.Proof.right1 _ _ _ _ _ q32 (@Cash.Proof.aj ℝ q6 q33 q34)
                                       let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 q7)
                                       let q37 := Cash.Proof.node q33 q34
                                       have q38 := Cash.Proof.left1 _ _ _ _ _ q35 (@Cash.Proof.aj ℝ q6 q36 q37)
                                       have q39 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) (Cash.Proof.leaf ⟨0, 1, 0⟩ q30)) (Cash.Proof.node q36 q37)
                                       have q40 := Cash.Proof.normAdd _ _ _ _ _ q17 q28 (Cash.Proof.both _ _ _ _ _ _ _ q31 q38 q39)
                                       have q41 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (f qi3)) (@Cash.Proof.normAtom ℝ q6 (g qi3)) q32
                                       have q42 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ a _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normNeg ℝ _ a _ _ (@Cash.Proof.normAtom ℝ q6 a) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                                         (@Cash.Proof.aj ℝ _ _ _)) q41 (@Cash.Proof.mulL ℝ _ _ _ q34 q34 _ _ (@Cash.Proof.mulR ℝ _ _ _ _ _ _ q34 q12 q23 q32) (@Cash.Proof.mulR ℝ _ _ _ _ _ _ _ q14 q25 q31) (@Cash.Proof.ajs ℝ _ q34 _))
                                       have q43 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normMul ℝ _ a _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (f 1)) (@Cash.Proof.normAtom ℝ q6
                                         (g 1)) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.mulR ℝ _ _ _ _ q33 q36 _ q20 q9 (@Cash.Proof.ajs ℝ _ q33 q36))) q42 (@Cash.Proof.right1 ℝ _ _ q34 _ _ _ (@Cash.Proof.left1 ℝ _ q36 q33 q34 q37 _
                                         (@Cash.Proof.aj ℝ q6 q33 q34) (@Cash.Proof.aj ℝ q6 q36 q37)) q39)
                                       have q44 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre a 1 q7) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q45 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre a 1 q18) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q46 := @Cash.Proof.cLeaf ℝ q6 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q47 := @Cash.Proof.cLeaf ℝ q6 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q48 := Cash.Proof.both _ _ _ _ _ _ _ q46 q47 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                       have q49 := Cash.Proof.both _ _ _ _ _ _ _ q45 q48 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                       have q50 := Cash.Proof.both _ _ _ _ _ _ _ q44 q49 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                       have q51 := @Cash.Proof.cLeaf ℝ q6 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q52 := @Cash.Proof.cLeaf ℝ q6 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q53 := Cash.Proof.both _ _ _ _ _ _ _ q51 q52 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                       have q54 := Cash.Proof.both _ _ _ _ _ _ _ q53 q50 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                       have q55 := Cash.Proof.normSub _ _ _ _ _ q40 (Cash.Proof.normNeg _ _ _ q43 q54) q54
                                       have q56 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q4) => Cash.Proof.certify _ _ _ _ q55 q5
                                       have q59 := fun (q57 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q3) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q3 q4 _ _ _ q43 (@Cash.Proof.normNeg ℝ _ q4 _ _ q40 q54) q54) q57
                                       have q61 := @Cash.Proof.mzl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                       have q62 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q6) q61
                                       have q64 := fun (q60 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q63 := (Cash.Proof.hadd _ _ _ _ _ q60 q62 (@Cash.Proof.azl ℝ q6 Cash.Proof.z) :); (Cash.Proof.hfalse q63 :)
                                       have q67 := fun (q1 : ¬q3 = q4) => have q65 := (Or.resolve_left (Or.imp q56 q59 (Cash.Proof.neCases _ _ _ q1)) q64 :); have q66 := (Cash.Proof.hadd _ _ _ _ _ q65 (@Cash.Proof.hz ℝ q6)
                                         (@Cash.Proof.azl ℝ q6 Cash.Proof.z) :); (Cash.Proof.hfalse q66 :)
                                       exact Classical.byContradiction q67)
  mul_avg c f := by (suffices q0 : ∀ (i : Gal(K/ℚ)), @Eq ℝ (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) c (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ (@Distrib.toAdd ℝ
                       (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (a * f 1) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring)))
                       (1 - a) (f i)))) (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ (@Distrib.toAdd ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (a * (fun x => c * f x) 1) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ
                       (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (1 - a) ((fun x => c * f x) i))) from (by
                        set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1 qi2 _
                        have q1 := @to_charZero _ _ qi2
                        have q2 := @FloorSemiring.instCharZero ℝ semiring partialOrder FloorRing.toFloorSemiring
                        have q3 := @to_finiteDimensional _ _ qi2
                        have q4 := @instNonemptyOfInhabited (Gal(K/ℚ)) AlgEquiv.instInhabited
                        have q5 := @instHasMemberUnivOfNonempty _ _ q4
                        have q6 := @display_std ℝ instField (Gal(K/ℚ)) (Finset.expect Finset.univ) (expectSummator Finset.univ)
                        have q7 := @Display.probability _ _ _ _ _ _ q6 (a * f 1) rfl
                        have q8 := @Sums.self ℝ instField (Gal(K/ℚ)) (Finset.expect Finset.univ) (expectSummator Finset.univ) (fun i => f i) True.intro
                        have q9 := Sums.mul_left _ c (Sums.add _ q7 (Sums.mul_left _ (1 - a) q8))
                        exact @Sums.pointwise _ _ _ _ _ _ false (expectEq Finset.univ) _ _ _ _ q9 (@Sums.add ℝ _ _ _ _ _ _ _ _ (@Display.probability ℝ _ _ _ _ _ q6 _ rfl) (@Sums.mul_left ℝ _ _ _ _ _ _ _
                          (@Sums.self ℝ _ _ _ _ _ True.intro))) True.intro q0)); intro; 
                                      (set_option backward.isDefEq.respectTransparency false in
                                       rename_i qi1 qi2 _ qi3
                                       have q2 := @to_charZero _ _ qi2
                                       let q3 := c * (a * f 1 + (1 - a) * f qi3)
                                       let q4 := a * (c * f 1) + (1 - a) * (c * f qi3)
                                       let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                       have q7 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (f 1) 1 Cash.Proof.eps)
                                       have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL c _ _ _ 1 q7) rfl
                                       have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 c) (@Cash.Proof.normAtom ℝ q6 (f 1)) q8
                                       have q10 := Cash.Proof.preR c _ _ _ 1 (Cash.Proof.preL a _ _ _ 1 q7)
                                       have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                       have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) q9 q11
                                       let q13 := Cash.Proof.pre (f qi3) 1 Cash.Proof.eps
                                       have q14 := Cash.Proof.preL c _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q13)
                                       have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                                       have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 c) (@Cash.Proof.normAtom ℝ q6 (f qi3)) q15
                                       let q17 := Cash.Proof.pre c 1 q13
                                       have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q17) rfl
                                       have q19 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q13)
                                       have q20 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR c _ _ _ 1 q19) rfl
                                       let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
                                       let q22 := Cash.Proof.pre a 1 q13
                                       let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre c 1 q22)
                                       have q24 := Cash.Proof.mulL _ _ _ _ _ _ q18 q20 (@Cash.Proof.ajs ℝ q6 q21 q23)
                                       have q25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ a _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normNeg ℝ _ a _ _ (@Cash.Proof.normAtom ℝ q6 a) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                                         (@Cash.Proof.aj ℝ _ _ _)) q16 q24
                                       have q26 := Cash.Proof.normAdd _ _ _ _ _ q12 q25 (@Cash.Proof.ajs ℝ _ _ _)
                                       have q27 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 a) q27
                                       have q29 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                       have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) q28 q29
                                       have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q13) rfl
                                       have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q19 rfl
                                       have q33 := Cash.Proof.mulL _ _ _ _ _ _ q31 q32 (@Cash.Proof.ajs ℝ _ _ _)
                                       have q34 := Cash.Proof.normMul _ _ _ _ _ q30 (@Cash.Proof.normAtom ℝ q6 (f qi3)) q33
                                       have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q7) rfl
                                       have q36 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) (@Cash.Proof.normAtom ℝ q6 (f 1)) q35
                                       let q37 := Cash.Proof.pre a 1 (Cash.Proof.pre (f 1) 1 Cash.Proof.eps)
                                       have q38 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q37) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q22) (Cash.Proof.leaf ⟨1, 0, 0⟩ q13))
                                       have q39 := Cash.Proof.preL c _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q22)
                                       have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q39 rfl
                                       have q41 := Cash.Proof.mulR _ _ _ _ _ _ q40 q15 (@Cash.Proof.aj ℝ q6 q23 q21)
                                       have q42 := Cash.Proof.preL c _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q37)
                                       have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
                                       let q44 := Cash.Proof.pre c 1 q37
                                       have q45 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q44) (Cash.Proof.node q23 q21)
                                       have q46 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 c) (Cash.Proof.normAdd _ _ _ _ _ q36 q34 q38) (Cash.Proof.mulR _ _ _ _ _ _ q43 q41 q45)
                                       have q47 := @Cash.Proof.cLeaf ℝ q6 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q48 := @Cash.Proof.cLeaf ℝ q6 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q49 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre c 1 q22) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q50 := Cash.Proof.both _ _ _ _ _ _ _ q49 q48 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                       have q51 := Cash.Proof.both _ _ _ _ _ _ _ q50 q47 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                       have q52 := Cash.Proof.normSub _ _ _ _ _ q26 (Cash.Proof.normNeg _ _ _ q46 q51) q51
                                       have q53 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q4) => Cash.Proof.certify _ _ _ _ q52 q5
                                       have q56 := fun (q54 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q3) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q3 q4 _ _ _ q46 (@Cash.Proof.normNeg ℝ _ q4 _ _ q26 q51) q51) q54
                                       have q58 := @Cash.Proof.mzl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                       have q59 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q6) q58
                                       have q61 := fun (q57 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q60 := (Cash.Proof.hadd _ _ _ _ _ q57 q59 (@Cash.Proof.azl ℝ q6 Cash.Proof.z) :); (Cash.Proof.hfalse q60 :)
                                       have q64 := fun (q1 : ¬q3 = q4) => have q62 := (Or.resolve_left (Or.imp q53 q56 (Cash.Proof.neCases _ _ _ q1)) q61 :); have q63 := (Cash.Proof.hadd _ _ _ _ _ q62 (@Cash.Proof.hz ℝ q6)
                                         (@Cash.Proof.azl ℝ q6 Cash.Proof.z) :); (Cash.Proof.hfalse q63 :)
                                       exact Classical.byContradiction q64)
  avg_mono {f g} h := by
    simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, gcard]
    have le := Finset.single_le_sum (f := fun i => g i - f i)
      (fun i _ => sub_nonneg.mpr (h i)) (Finset.mem_univ 1)
    rw [Finset.sum_sub_distrib] at le
    have : 0 ≤ a + (1-a)/(d K) := by (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1 qi2 _
                                      let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                      let q3 := Cash.Proof.pre (d K)⁻¹ 1 Cash.Proof.eps
                                      have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q3) rfl
                                      have q5 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q3)
                                      have q6 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q5 rfl
                                      have q7 := Cash.Proof.mulL _ _ _ _ _ _ q4 q6 (@Cash.Proof.aj ℝ _ _ _)
                                      have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ a _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normNeg ℝ _ a _ _ (@Cash.Proof.normAtom ℝ q2 a) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                                        (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q2 ((d K)⁻¹)) q7
                                      have q9 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (1 - a) (d K)) q8
                                      have q10 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q9 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                      have q11 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q12 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 q3) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q14 := Cash.Proof.both _ _ _ _ _ _ _ q12 q13 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                      have q15 := Cash.Proof.both _ _ _ _ _ _ _ q11 q14 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                      have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q10 q15) (@Cash.Proof.azl ℝ _ _)
                                      have q20 := fun (q18 : 0 < (d K)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ((d K)⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _
                                        (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q18
                                      let q22 := Cash.Proof.pre (d K) 1 Cash.Proof.eps
                                      have q23 := @Cash.Proof.cLeaf ℝ q2 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) q23
                                      have q25 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q22)
                                      have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q24 q25
                                      have q28 := fun (q21 : d K ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q26 q21
                                      have q29 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 (d K)))
                                      have q31 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q31
                                      have q33 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q22) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                      have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) q32 q33
                                      have q35 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q34 (@one_d _ _ qi2)
                                      have q36 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q22)
                                      have q37 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q35 (Cash.Proof.right0 _ _ _ _ _ q31 q36)
                                      have q38 := @Cash.Proof.cLeaf ℝ q2 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q40 := fun (q30 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q22)) => have q39 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q30 q37 q38 :); (Cash.Proof.hfalse q39 :)
                                      have q41 := Or.resolve_right (Or.imp q20 q28 (And.left q29)) q40
                                      have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ a _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normNeg ℝ _ a _ _ (@Cash.Proof.normAtom ℝ q2 a) q13)
                                        (@Cash.Proof.aj ℝ _ _ _)) (And.right ha)
                                      have q45 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q46 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) (@Cash.Proof.normAtom ℝ q2 (d K)) (@Cash.Proof.normAtom ℝ q2
                                        ((d K)⁻¹))) q11) q45
                                      have q47 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                      have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q46 q47
                                      have q49 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q48 (And.left ha)
                                      have q52 := fun (q1 : ¬0 ≤ a + (1 - a) / d K) => have q17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                        have q43 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q17 (Cash.Proof.hmul _ _ _ _ _ q42 q41 q7) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q3 _ _ rfl)
                                        (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) :); have q44 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q43 q41 q6 :);
                                        have q50 := (Cash.Proof.hadd _ _ _ _ _ q49 q17 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q11 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q13 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) :);
                                        have q51 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q44 q50 q12 :); (Cash.Proof.hfalse q51 :)
                                      exact Classical.byContradiction q52)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _
     have q2 := @to_charZero _ _ qi2
     have q3 := @to_finiteDimensional _ _ qi2
     let q4 := ∑ σ, f σ
     let q5 := ∑ σ, g σ
     let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q7 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 a) q7
     have q9 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
     have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) q8 q9
     have q11 := @Cash.Proof.certify _ q6 Cash.Proof.Kind.ge _ _ _ q10 (And.right ha)
     let q13 := (d K)⁻¹
     have q15 := fun (q12 : 0 < q13) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q13 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q13) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
       (@Cash.Proof.azr ℝ _ _)) q12
     let q17 := Cash.Proof.pre (d K) 1 Cash.Proof.eps
     have q18 := @Cash.Proof.cLeaf ℝ q6 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (d K)) q18
     have q20 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
     have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q19 q20
     have q23 := fun (q16 : d K ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 q16
     have q24 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 (d K)))
     have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q27 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17)
     have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (d K)) q26 q27
     have q29 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q28 (@d_pos _ _ qi2)
     have q30 := @Cash.Proof.cLeaf ℝ q6 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q32 := fun (q25 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q25 q29 q30)
     have q33 := Or.resolve_right (Or.imp q15 q23 (And.left q24)) q32
     let q34 := Cash.Proof.pre q13 1 Cash.Proof.eps
     have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q34) rfl
     have q36 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q34)
     have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q36 rfl
     have q38 := Cash.Proof.mulL _ _ _ _ _ _ q35 q37 (@Cash.Proof.ajs ℝ _ _ _)
     let q39 := Cash.Proof.pre (f 1) 1 Cash.Proof.eps
     have q40 := @Cash.Proof.cLeaf ℝ q6 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q41 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (f 1)) q40
     let q42 := Cash.Proof.pre (g 1) 1 Cash.Proof.eps
     have q43 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q42) (Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
     have q44 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (g 1)) q41 q43
     have q45 := @Cash.Proof.cLeaf ℝ q6 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q46 := @Cash.Proof.cLeaf ℝ q6 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q47 := Cash.Proof.both _ _ _ _ _ _ _ q45 q46 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     let q48 := Cash.Proof.pre q4 1 Cash.Proof.eps
     have q49 := @Cash.Proof.cLeaf ℝ q6 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q49
     let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 1 Cash.Proof.eps)
     let q52 := Cash.Proof.leaf ⟨0, 1, 0⟩ q48
     have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q5) q50 (@Cash.Proof.aj ℝ q6 q51 q52)
     let q54 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) (Cash.Proof.leaf ⟨0, 1, 0⟩ q42)
     have q55 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q51 q54) q52
     have q56 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q51 q54) q55
     have q57 := Cash.Proof.normSub _ _ _ _ _ q53 (Cash.Proof.normNeg _ _ _ q44 q47) q56
     have q58 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q57 le
     have q59 := Cash.Proof.preR q5 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q34)
     have q60 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL a _ _ _ 1 q59) (@Eq.refl Bool true)
     have q61 := Cash.Proof.preL q13 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q39)
     have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL a _ _ _ 1 q61) (@Eq.refl Bool true)
     have q63 := Cash.Proof.preR (g 1) _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q34)
     have q64 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q63) (@Eq.refl Bool true)
     let q65 := Cash.Proof.pre q13 1 q39
     let q66 := Cash.Proof.pre a 1 q65
     let q67 := Cash.Proof.leaf ⟨0, 1, 0⟩ q66
     let q68 := Cash.Proof.pre (g 1) 1 q34
     let q69 := Cash.Proof.pre a 1 q68
     let q70 := Cash.Proof.leaf ⟨1, 0, 0⟩ q69
     have q71 := Cash.Proof.mulR _ _ _ _ _ _ q62 q64 (@Cash.Proof.aj ℝ q6 q67 q70)
     have q72 := Cash.Proof.mulR _ _ _ _ _ _ q60 q71 (@Cash.Proof.ajs ℝ _ _ _)
     have q73 := @Cash.Proof.preL ℝ _ q13 Cash.Proof.eps q48 q48 1 (@Cash.Proof.epsL ℝ q6 q48)
     let q74 := Cash.Proof.pre q13 1 q48
     have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ a q34 q48 q74 1 q73) (@Eq.refl Bool true)
     have q76 := Cash.Proof.mulR _ _ _ _ _ _ q72 q75 (@Cash.Proof.aj ℝ _ _ _)
     have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q73 rfl
     have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
     have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
     have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q63 rfl
     let q81 := Cash.Proof.leaf ⟨1, 0, 0⟩ q65
     let q82 := Cash.Proof.leaf ⟨0, 1, 0⟩ q68
     have q83 := Cash.Proof.mulR _ _ _ _ _ _ q79 q80 (@Cash.Proof.aj ℝ q6 q81 q82)
     let q84 := Cash.Proof.pre q5 1 q34
     let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ q84
     let q86 := Cash.Proof.node q81 q82
     have q87 := Cash.Proof.mulR _ _ _ _ _ _ q78 q83 (@Cash.Proof.ajs ℝ q6 q85 q86)
     let q88 := Cash.Proof.leaf ⟨0, 1, 0⟩ q74
     have q89 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.node q86 q85) q88
     let q90 := Cash.Proof.pre a 1 q84
     let q91 := Cash.Proof.leaf ⟨0, 1, 0⟩ q90
     let q92 := Cash.Proof.node q67 q70
     let q93 := Cash.Proof.node q91 q88
     have q94 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q91 q88) (@Cash.Proof.aj ℝ q6 q92 q93)
     let q95 := Cash.Proof.pre a 1 q74
     let q96 := Cash.Proof.leaf ⟨1, 0, 0⟩ q95
     let q97 := Cash.Proof.node q96 q81
     have q98 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q96 q81) (@Cash.Proof.aj ℝ q6 q97 q82)
     let q99 := Cash.Proof.node q97 q82
     have q100 := Cash.Proof.right0 _ _ _ _ _ q98 (@Cash.Proof.aj ℝ q6 q99 q85)
     let q101 := Cash.Proof.node q92 q93
     let q102 := Cash.Proof.node q99 q85
     have q103 := Cash.Proof.both _ _ _ _ _ _ _ q94 q100 (@Cash.Proof.aj ℝ q6 q101 q102)
     have q104 := Cash.Proof.mulL _ _ _ _ _ _ q76 (Cash.Proof.mulR _ _ _ _ _ _ q87 q77 q89) q103
     have q105 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q11 q33 q38) q58 q104
     have q106 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ _ _) (@Cash.Proof.normMul ℝ _ _ q13 _ _ _ q10 (@Cash.Proof.normAtom ℝ _ q13) q38)) (@Cash.Proof.right1 ℝ _ _ _ _ _ _
       (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q107 := Cash.Proof.normSub _ _ _ _ _ q106 q26 (@Cash.Proof.azr ℝ _ _)
     have q108 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q107 this
     have q109 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q44 (h 1)
     have q110 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q42)
     have q111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q110 rfl
     have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
     let q113 := Cash.Proof.pre a 1 q42
     let q114 := Cash.Proof.leaf ⟨1, 0, 0⟩ q113
     let q115 := Cash.Proof.leaf ⟨1, 0, 0⟩ q68
     have q116 := Cash.Proof.mulL _ _ _ _ _ _ q111 q112 (@Cash.Proof.ajs ℝ q6 q114 q115)
     have q117 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q39)
     have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q117 rfl
     have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q61 rfl
     let q120 := Cash.Proof.pre a 1 q39
     let q121 := Cash.Proof.leaf ⟨0, 1, 0⟩ q120
     let q122 := Cash.Proof.leaf ⟨0, 1, 0⟩ q65
     have q123 := Cash.Proof.mulL _ _ _ _ _ _ q118 q119 (@Cash.Proof.ajs ℝ q6 q121 q122)
     let q124 := Cash.Proof.node q122 q121
     let q125 := Cash.Proof.node q115 q114
     have q126 := Cash.Proof.mulR _ _ _ _ _ _ q123 q116 (@Cash.Proof.aj ℝ q6 q124 q125)
     have q127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q61) rfl
     have q128 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL a _ _ _ 1 q63) rfl
     let q129 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
     let q130 := Cash.Proof.leaf ⟨0, 1, 0⟩ q69
     have q131 := Cash.Proof.mulR _ _ _ _ _ _ q127 q128 (@Cash.Proof.aj ℝ q6 q129 q130)
     let q132 := Cash.Proof.node q129 q130
     have q133 := @Cash.Proof.aj ℝ q6 q132 (Cash.Proof.node q124 q125)
     have q134 := Cash.Proof.hmul _ _ _ _ _ q108 q109 (Cash.Proof.mulL _ _ _ _ _ _ q131 q126 q133)
     have q135 := @Cash.Proof.preR ℝ _ q13 q48 Cash.Proof.eps q48 1 (@Cash.Proof.epsR ℝ q6 q48)
     have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q135 (@Eq.refl Bool true)
     let q137 := Cash.Proof.leaf ⟨1, 0, 0⟩ q74
     have q138 := @Cash.Proof.normMul ℝ _ q4 q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ q48) (Cash.Proof.leaf ⟨1, 0, 0⟩ q34) q137 (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ q6 q13) q136
     have q139 := Eq.trans (@Cash.Rules.div_rule ℝ q6 q4 (d K)) q138
     have q140 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q74) (@Eq.refl Bool true)
     have q141 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q74)
     have q142 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q141 rfl
     let q143 := Cash.Proof.leaf ⟨0, 1, 0⟩ q95
     have q144 := Cash.Proof.mulL _ _ _ _ _ _ q140 q142 (@Cash.Proof.aj ℝ q6 q137 q143)
     have q145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q117 rfl
     have q146 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) (@Cash.Proof.normAtom ℝ q6 (f 1)) q145
     let q147 := Cash.Proof.leaf ⟨1, 0, 0⟩ q120
     have q148 := @Cash.Proof.aj ℝ q6 q137 (Cash.Proof.node q143 q147)
     have q149 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q147 q143) q148
     have q150 := Cash.Proof.normAdd _ _ _ _ _ q146 (Cash.Proof.normMul _ _ _ _ _ q10 q139 q144) q149
     have q151 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q34)
     have q152 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q151 rfl
     have q153 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q5) (@Cash.Proof.normAtom ℝ q6 q13) q152
     have q154 := Eq.trans (@Cash.Rules.div_rule ℝ q6 q5 (d K)) q153
     have q155 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q84) (@Eq.refl Bool true)
     have q156 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q84)
     have q157 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q156 rfl
     have q158 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) q85 q85 q91 (Cash.Proof.node q91 q85) q155 q157 (@Cash.Proof.ajs ℝ q6 q85 q91)
     have q159 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normMul ℝ _ a _ _ _ q114 (@Cash.Proof.normAtom ℝ q6 a) (@Cash.Proof.normAtom ℝ q6 (g 1)) q111) (Cash.Proof.normMul _ _ _ _ _ q10 q154 q158) (@Cash.Proof.right1 ℝ _ q91 q85 q114 _ _
       (@Cash.Proof.aj ℝ _ q114 q85) (@Cash.Proof.aj ℝ _ q91 _))
     have q160 := @Cash.Proof.cLeaf ℝ q6 q90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q161 := @Cash.Proof.cLeaf ℝ q6 q113 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q162 := @Cash.Proof.cLeaf ℝ q6 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q163 := Cash.Proof.leaf ⟨0, 1, 0⟩ q113
     let q164 := Cash.Proof.leaf ⟨0, 1, 0⟩ q84
     have q165 := @Cash.Proof.both ℝ _ q114 q85 q163 q164 Cash.Proof.z Cash.Proof.z Cash.Proof.z q161 q162 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q166 := Cash.Proof.both _ _ _ _ _ _ _ q160 q165 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q167 := Cash.Proof.normSub _ _ _ _ _ q150 (Cash.Proof.normNeg _ _ _ q159 q166) (@Cash.Proof.both ℝ _ q137 _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q137 _) (@Cash.Proof.right0 ℝ _ q163 q164 _ _ _ (@Cash.Proof.aj ℝ _ _ q163)
       (@Cash.Proof.aj ℝ _ _ q164)) (@Cash.Proof.aj ℝ _ _ _))
     have q169 := @Cash.Proof.left1 ℝ _ q115 q114 q163 Cash.Proof.z q115 q161 (@Cash.Proof.azr ℝ q6 q115)
     have q170 := @Cash.Proof.cLeaf ℝ q6 q120 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q171 := @Cash.Proof.left1 ℝ _ q122 q121 q147 Cash.Proof.z q122 q170 (@Cash.Proof.azr ℝ q6 q122)
     let q172 := Cash.Proof.node q143 q122
     have q173 := @Cash.Proof.right1 ℝ _ q143 q147 q124 q122 q172 q171 (@Cash.Proof.aj ℝ q6 q143 q122)
     have q174 := Cash.Proof.both _ _ _ _ _ _ _ q173 q169 (@Cash.Proof.aj ℝ q6 q172 q115)
     let q175 := Cash.Proof.node q172 q115
     have q176 := Cash.Proof.right0 _ _ _ _ _ q174 (@Cash.Proof.aj ℝ q6 q175 q164)
     let q177 := Cash.Proof.leaf ⟨1, 0, 0⟩ q90
     let q178 := Cash.Proof.node q177 q137
     let q179 := Cash.Proof.node q132 q178
     let q180 := Cash.Proof.node q175 q164
     have q181 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q132 q178) q176 (@Cash.Proof.aj ℝ q6 q179 q180)
     have q183 := @Cash.Proof.cLeaf ℝ q6 q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q184 := @Cash.Proof.cLeaf ℝ q6 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q185 := @Cash.Proof.both ℝ _ q67 q70 q129 q130 Cash.Proof.z Cash.Proof.z Cash.Proof.z q183 q184 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q186 := @Cash.Proof.cLeaf ℝ q6 q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q187 := @Cash.Proof.both ℝ _ q91 q88 q177 q137 Cash.Proof.z Cash.Proof.z Cash.Proof.z q160 q186 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q188 := @Cash.Proof.both ℝ _ q92 q93 q132 q178 Cash.Proof.z Cash.Proof.z Cash.Proof.z q185 q187 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q189 := @Cash.Proof.cLeaf ℝ q6 q95 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q190 := @Cash.Proof.cLeaf ℝ q6 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q191 := @Cash.Proof.both ℝ _ q96 q81 q143 q122 Cash.Proof.z Cash.Proof.z Cash.Proof.z q189 q190 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q192 := @Cash.Proof.cLeaf ℝ q6 q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q193 := @Cash.Proof.both ℝ _ q97 q82 q172 q115 Cash.Proof.z Cash.Proof.z Cash.Proof.z q191 q192 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q194 := @Cash.Proof.both ℝ _ q99 q85 q175 q164 Cash.Proof.z Cash.Proof.z Cash.Proof.z q193 q162 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q195 := @Cash.Proof.both ℝ _ q101 q102 q179 q180 Cash.Proof.z Cash.Proof.z Cash.Proof.z q188 q194 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q197 := fun (q1 : ¬a * f 1 + (1 - a) * (q4 / d K) ≤ a * g 1 + (1 - a) * (q5 / d K)) => have q168 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q167 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q182 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q134 q168 q181 :); have q196 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q105 q182 q195 :); (Cash.Proof.hfalse q196 :)
     exact Classical.byContradiction q197)

omit [IsGalois ℚ K] in
lemma matchFee_next (g σ : Gal(K/ℚ)) :
    ∑ τ, matchFee g σ τ = 1 := by
  classical
  simp [matchFee]

omit [IsGalois ℚ K] in
lemma matchFee_prev (g τ : Gal(K/ℚ)) :
    ∑ σ, matchFee g σ τ = 1 := by
  classical
  simp [matchFee, ← eq_inv_mul_iff_mul_eq]

lemma law_eq (ha : Hue K a) (f) :
    (law ha).avg f = a * f 1 + (1-a) * ((∑ σ, f σ) / d K) := by
  change a * f 1 + (1-a) * (𝔼 σ, f σ) = _
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, gcard]

lemma match_avg (ha : Hue K a) (hb : Hue K b) (g : Gal(K/ℚ)) :
    d K * (law ha).avg (fun σ => (law hb).avg (matchFee g σ)) =
      blend (a*b) 1 (d K * matchFee g 1 1) := by
  simp_rw [law_eq hb, matchFee_next]
  rw [Prob.avg_add, Prob.avg_const, ← Prob.mul_avg, law_eq, matchFee_prev]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _
   have q2 := @to_charZero _ _ qi2
   let q3 := matchFee g 1 1
   let q4 := d K * (b * (a * q3 + (1 - a) * (1 / d K)) + (1 - b) * (1 / d K))
   let q5 := blend (a * b) 1 (d K * q3)
   let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q8 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre a 1 Cash.Proof.eps)
   have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR b _ _ _ 1 q8) rfl
   have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 a) (@Cash.Proof.normAtom ℝ q7 b) q9
   have q11 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre q3 1 Cash.Proof.eps)
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 q11) (@Eq.refl Bool true)
   have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (d K)) (@Cash.Proof.normAtom ℝ q7 q3) q12
   have q14 := Cash.Proof.preR (d K) _ _ _ 1 (@Cash.Proof.preL ℝ _ b _ _ _ 1 (@Cash.Proof.preL ℝ _ a _ _ _ 1 q11))
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 (@Eq.refl Bool true)
   let q16 := Cash.Proof.pre b 1 (Cash.Proof.pre a 1 Cash.Proof.eps)
   have q17 := @Cash.Proof.cLeaf ℝ q7 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q18 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
   have q19 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q18
   have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) (Cash.Proof.normNeg _ _ _ q10 q17) q19
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q16) rfl
   have q23 := Cash.Proof.normMul _ _ _ _ _ q20 (@Cash.Proof.normOne ℝ q7) (Cash.Proof.mulL _ _ _ _ _ _ q21 q22 q19)
   have q24 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q10 q13 q15) q23 (@Cash.Proof.right0 ℝ _ _ q18 _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q18))
   let q25 := Cash.Proof.pre (d K)⁻¹ 1 Cash.Proof.eps
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q25) rfl
   have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) (@Cash.Proof.normAtom ℝ q7 ((d K)⁻¹)) q26
   have q28 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 a) q28
   have q30 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
   have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) q29 q30
   have q32 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q25)
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q32 rfl
   have q34 := Cash.Proof.mulL _ _ _ _ _ _ q26 q33 (@Cash.Proof.ajs ℝ _ _ _)
   have q35 := Cash.Proof.normMul _ _ _ _ _ q31 (Eq.trans (@Cash.Rules.div_rule ℝ q7 1 (d K)) q27) q34
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ a _ _ _ 1 q11) rfl
   have q37 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 a) (@Cash.Proof.normAtom ℝ q7 q3) q36
   let q38 := Cash.Proof.pre a 1 (Cash.Proof.pre q3 1 Cash.Proof.eps)
   let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
   let q40 := Cash.Proof.pre a 1 q25
   let q41 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
   have q42 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q39 q41) (Cash.Proof.leaf ⟨1, 0, 0⟩ q25)
   have q43 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q39 q41) q42
   have q44 := @Cash.Proof.preL ℝ _ b Cash.Proof.eps q38 q38 1 (@Cash.Proof.epsL ℝ q7 q38)
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 (@Eq.refl Bool true)
   have q46 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q40)
   have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q46 rfl
   let q48 := Cash.Proof.pre b 1 q38
   let q49 := Cash.Proof.pre b 1 q40
   have q50 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q48) (Cash.Proof.leaf ⟨0, 1, 0⟩ q49)
   have q51 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q25)
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
   have q53 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q45 q47 q50) q52 (@Cash.Proof.aj ℝ _ _ _)
   have q54 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 b) (Cash.Proof.normAdd _ _ _ _ _ q37 q35 q43) q53
   have q55 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q56 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 b) q55
   have q57 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
   have q58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) q56 q57
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q51 rfl
   have q60 := Cash.Proof.mulL _ _ _ _ _ _ q26 q59 (@Cash.Proof.ajs ℝ _ _ _)
   have q61 := Cash.Proof.normMul _ _ _ _ _ q58 (Eq.trans (@Cash.Rules.div_rule ℝ q7 1 (d K)) q27) q60
   have q62 := Cash.Proof.normAdd _ _ _ _ _ q54 q61 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q63 := @Cash.Proof.preL ℝ _ (d K) Cash.Proof.eps q48 q48 1 (@Cash.Proof.epsL ℝ q7 q48)
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 (@Eq.refl Bool true)
   have q65 := @Cash.Proof.preL ℝ _ (d K) Cash.Proof.eps q49 q49 1 (@Cash.Proof.epsL ℝ q7 q49)
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q65 (@Eq.refl Bool true)
   let q67 := Cash.Proof.pre (d K) 1 q48
   let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q67
   let q69 := Cash.Proof.pre (d K) 1 q49
   let q70 := Cash.Proof.leaf ⟨0, 1, 0⟩ q69
   have q71 := Cash.Proof.mulR _ _ _ _ _ _ q64 q66 (@Cash.Proof.ajs ℝ q7 q68 q70)
   have q72 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q25)
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
   let q74 := Cash.Proof.pre (d K) 1 q25
   let q75 := Cash.Proof.leaf ⟨1, 0, 0⟩ q74
   have q76 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q70 q68) q75
   have q77 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (d K)) q62 (Cash.Proof.mulR _ _ _ _ _ _ q71 q73 q76)
   have q78 := @Cash.Proof.cLeaf ℝ q7 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q79 := @Cash.Proof.cLeaf ℝ q7 q69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q80 := @Cash.Proof.cLeaf ℝ q7 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q81 := Cash.Proof.leaf ⟨1, 0, 0⟩ q69
   have q82 := @Cash.Proof.both ℝ _ q70 q68 q81 (Cash.Proof.leaf ⟨0, 1, 0⟩ q67) Cash.Proof.z Cash.Proof.z Cash.Proof.z q79 q80 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q83 := Cash.Proof.both _ _ _ _ _ _ _ q82 q78 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q84 := Cash.Proof.normSub _ _ _ _ _ q24 (Cash.Proof.normNeg _ _ _ q77 q83) (@Cash.Proof.both ℝ _ _ q18 _ _ _ _ _ (@Cash.Proof.both ℝ _ _ q68 q81 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q81) q80 (@Cash.Proof.azr ℝ _ _))
     (@Cash.Proof.aj ℝ _ q18 _) (@Cash.Proof.aj ℝ _ _ _))
   have q85 := fun (q6 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q5) => Cash.Proof.certify _ _ _ _ q84 q6
   have q87 := @Cash.Proof.cLeaf ℝ q7 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q88 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q89 := Cash.Proof.both _ _ _ _ _ _ _ q88 q80 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q90 := Cash.Proof.both _ _ _ _ _ _ _ q89 q87 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q91 := Cash.Proof.normSub _ _ _ _ _ q77 (Cash.Proof.normNeg _ _ _ q24 q90) (@Cash.Proof.both ℝ _ _ q75 _ _ _ _ _ (@Cash.Proof.both ℝ _ q70 q68 _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q70 _) q80 (@Cash.Proof.azr ℝ _ _))
     (@Cash.Proof.ajs ℝ _ q75 _) (@Cash.Proof.aj ℝ _ _ _))
   have q92 := fun (q86 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q4) => Cash.Proof.certify _ _ _ _ q91 q86
   let q94 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q81
   let q95 := Cash.Proof.leaf ⟨0, 1, 0⟩ q74
   let q96 := Cash.Proof.node q18 q95
   let q97 := Cash.Proof.node q94 q96
   let q99 := Cash.Proof.pre (d K) 1 Cash.Proof.eps
   have q100 := @Cash.Proof.cLeaf ℝ q7 q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q101 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (d K)) q100
   have q102 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q99)
   have q103 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q101 q102
   have q105 := fun (q98 : d K = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q103 q98
   have q108 := fun (q106 : d K * (d K)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q95 _ (@Cash.Proof.normOne ℝ q7) (@Cash.Proof.normNeg ℝ _ _ q75 q95 (@Cash.Proof.normMul ℝ _ _ _ _ _ q75
     (@Cash.Proof.normAtom ℝ q7 (d K)) (@Cash.Proof.normAtom ℝ q7 ((d K)⁻¹)) q73) q78) (@Cash.Proof.aj ℝ _ _ q95)) q106
   have q109 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 (d K)))
   have q111 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q112 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q99)
   have q113 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (d K)) q111 q112
   have q114 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q113 (@d_pos _ _ qi2)
   have q115 := @Cash.Proof.cLeaf ℝ q7 q99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q117 := fun (q110 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q99)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q110 q114 q115)
   have q118 := Or.resolve_left (Or.imp q105 q108 (And.right (And.right q109))) q117
   have q119 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q74) (@Eq.refl Bool true)
   have q120 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q25)
   have q121 := Cash.Proof.preL (d K) _ _ _ 1 (Cash.Proof.preR b _ _ _ 1 q120)
   have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q121 rfl
   have q123 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q18 q95 q95 q81 (Cash.Proof.node q81 q95) q119 q122 (@Cash.Proof.ajs ℝ q7 q95 q81)
   have q124 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q81
   have q125 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q18 q81 q95 q94 q96 q97 q124 (@Cash.Proof.aj ℝ q7 q18 q95) (@Cash.Proof.aj ℝ q7 q94 q96)
   have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q7 q16) rfl
   have q127 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q21 q126 q19) q123 q125
   have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q69) (@Eq.refl Bool true)
   have q130 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q70
   let q131 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q70
   have q132 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q81 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q70 q131 q128 q129 q130
   have q133 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q16) rfl
   have q134 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q74) rfl
   have q135 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) q75
   have q136 := @Cash.Proof.aj ℝ q7 q131 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) q75)
   have q137 := Cash.Proof.mulL _ _ _ _ _ _ q132 (Cash.Proof.mulL _ _ _ _ _ _ q133 q134 q135) q136
   have q138 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q118 q127) q137
   have q140 := fun (q93 : Cash.Proof.Holds Cash.Proof.Kind.gt q97) => have q139 := (Cash.Proof.hadd _ _ _ _ _ q93 q138 (@Cash.Proof.both ℝ _ q94 q96 q131 _ _ _ _ (@Cash.Proof.both ℝ _ _ q81 _ q70 _ _ _ q88 (@Cash.Proof.cLeaf ℝ _ q69 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.both ℝ _ q18 q95 _ q75 _ _ _ q87 (@Cash.Proof.cLeaf ℝ _ q74 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q139 :)
   have q143 := fun (q1 : ¬q4 = q5) => have q141 := (Or.resolve_left (Or.imp q85 q92 (Cash.Proof.neCases _ _ _ q1)) q140 :); have q142 := (Cash.Proof.hadd _ _ _ _ _ q141 (Cash.Proof.heqMul _ _ _ q118 q127)
     (@Cash.Proof.both ℝ _ q131 _ q94 q96 _ _ _ (@Cash.Proof.both ℝ _ _ q70 _ q81 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q79 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.both ℝ _ _ q75 q18 q95 _ _ _ q17 q78
     (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q142 :)
   exact Classical.byContradiction q143)

variable {F : Type} [Field F] [NumberField F] (ι : K →+* F)

omit [NumberField F] in
lemma match_step {p} (v : FinEmb F p) (hp : Unram K p) (j : ℕ+) :
    d K * matchFee (step ι v j) 1 1 = coeff K (p,j) := by
  classical
  have iff : step ι v j = 1 ↔ ffac K p ∣ j.val := by
    rw [step, ← orderOf_dvd_iff_pow_eq_one, hp.orderOf_frobeniusAt]
    rfl
  have he : efac K p = 1 := unram_iff_padE.mp hp
  simp only [matchFee, mul_one, iff, coeff, PP.p, PP.k]
  split <;> (first
             | (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 qi2 qi3 _ _
                let q2 := d K * 1
                let q3 : ℝ := Nat.cast (ffac K p)
                let q4 : ℝ := Nat.cast (gfac K p)
                let q5 := q3 * q4
                let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                have q8 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre q4 1 Cash.Proof.eps)
                have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q8) rfl
                have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) (@Cash.Proof.normAtom ℝ q7 q4) q9
                have q11 := @to_charZero _ _ qi2
                let q12 : ℝ := Cash.Proof.pre (Nat.cast (finrank ℚ K)) 1 Cash.Proof.eps
                have q13 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q14 := Cash.Proof.normNeg q2 _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsR ℝ _ _) rfl)) q13
                have q15 := Cash.Proof.normSub _ _ _ _ _ q10 q14 (@Cash.Proof.aj ℝ _ _ _)
                have q16 := fun (q6 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q5) => Cash.Proof.certify _ _ _ _ q15 q6
                have q18 := @Cash.Proof.normAtom ℝ q7 (Nat.cast (finrank ℚ K))
                have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q12) rfl
                have q20 := Cash.Proof.normMul _ _ _ _ _ q18 (@Cash.Proof.normOne ℝ q7) q19
                let q21 := Cash.Proof.pre q3 1 (Cash.Proof.pre q4 1 Cash.Proof.eps)
                have q22 := @Cash.Proof.cLeaf ℝ q7 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                let q24 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
                have q25 := Cash.Proof.normSub q2 _ _ _ _ q20 (Cash.Proof.normNeg _ _ _ q10 q22) (@Cash.Proof.ajs ℝ q7 q23 q24)
                have q26 := fun (q17 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q2) => Cash.Proof.certify _ _ _ _ q25 q17
                let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
                let q29 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                have q30 := @Cash.Proof.sendCmp ℝ q7 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.eq (efac K p) 1 he
                let q31 : ℝ := Cash.Proof.pre (Nat.cast (efac K p)) 1 Cash.Proof.eps
                have q32 := @Cash.Proof.cLeaf ℝ q7 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (Nat.cast (efac K p))) q32
                have q34 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q31)
                have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 1) q33 q34
                have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q21) (@Eq.refl Bool true)
                have q37 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q31)
                have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q3 _ _ _ 1 q37) (@Eq.refl Bool true)
                let q39 := Cash.Proof.pre q3 1 (Cash.Proof.pre q4 1 q31)
                have q40 := @Cash.Proof.aj ℝ q7 q28 (Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
                have q41 := Cash.Proof.heqMul _ _ _ (Cash.Proof.certify _ _ _ _ q35 q30) (Cash.Proof.mulL _ _ _ _ _ _ q36 q38 q40)
                have q42 := @Cash.Rules.castNatMul ℝ q7 (efac K p) (ffac K p * gfac K p)
                have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q3 _ _ _ 1 q37) rfl
                have q44 := @Cash.Rules.castNatMul ℝ q7 (ffac K p) (gfac K p)
                have q45 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Nat.cast (efac K p))) (Eq.trans q44 q10) q43
                have q46 := @Cash.Proof.cLeaf ℝ q7 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q47 := @Cash.Proof.normNeg ℝ _ (Nat.cast (efac K p * (ffac K p * gfac K p))) (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) (Cash.Proof.leaf ⟨0, 1, 0⟩ q39) (Eq.trans q42 q45) q46
                have q48 := Cash.Proof.normSub _ _ _ _ _ q18 q47 (@Cash.Proof.ajs ℝ _ q23 _)
                have q49 := @Cash.Proof.sendCmp ℝ q7 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.eq (efac K p * (ffac K p * gfac K p)) (finrank ℚ K) (@factor_count _ _ qi2 qi3 p)
                have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q39) (@Eq.refl Bool true)
                have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q12) rfl
                have q52 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) q29
                have q53 := Cash.Proof.heqMul _ _ _ (Cash.Proof.certify _ _ _ _ q48 q49) (Cash.Proof.mulL _ _ _ _ _ _ q50 q51 q52)
                have q54 := Cash.Proof.hadd _ _ _ _ _ q41 q53 (@Cash.Proof.left1 ℝ _ q28 _ _ q29 _ (@Cash.Proof.right0 ℝ _ _ q29 _ _ q29 (@Cash.Proof.cLeaf ℝ _ q39 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q29))
                  (@Cash.Proof.aj ℝ _ q28 q29))
                have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q21) (@Eq.refl Bool true)
                have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q12) rfl
                have q57 := @Cash.Proof.mulL ℝ _ q28 q29 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q24 q23 (Cash.Proof.node q24 q23) q55 q56 (@Cash.Proof.aj ℝ q7 q24 q23)
                have q58 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q59 := Cash.Proof.both _ _ _ _ _ _ _ q22 q58 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                have q61 := fun (q27 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q28 q29)) => have q60 := (Cash.Proof.hadd _ _ _ _ _ q27 (Cash.Proof.heqMul _ _ _ q54 q57) q59 :); (Cash.Proof.hfalse q60 :)
                have q63 := @Cash.Proof.cLeaf ℝ q7 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q64 := Cash.Proof.both _ _ _ _ _ _ _ q63 q13 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                have q66 := fun (q1 : ¬q2 = q5) => have q62 := (Or.resolve_left (Or.imp q16 q26 (Cash.Proof.neCases _ _ _ q1)) q61 :); have q65 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q62 q54 q64 :); (Cash.Proof.hfalse q65 :)
                exact Classical.byContradiction q66)
             | (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 qi2 _ _ _
                let q2 := d K * 0
                let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                have q5 := Cash.Proof.normNeg q2 _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.mzr ℝ _ _)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q5 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                have q7 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 0) => Cash.Proof.certify _ _ _ _ q6 q3
                have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                have q10 := Cash.Proof.normSub q2 _ _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.mzr ℝ _ _)) q9 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                have q11 := fun (q8 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 q2) => Cash.Proof.certify _ _ _ _ q10 q8
                have q13 := @Cash.Proof.mzl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                have q14 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q4) q13
                have q16 := fun (q12 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q15 := (Cash.Proof.hadd _ _ _ _ _ q12 q14 (@Cash.Proof.azl ℝ q4 Cash.Proof.z) :); (Cash.Proof.hfalse q15 :)
                have q19 := fun (q1 : ¬q2 = 0) => have q17 := (Or.resolve_left (Or.imp q7 q11 (Cash.Proof.neCases _ _ _ q1)) q16 :); have q18 := (Cash.Proof.hadd _ _ _ _ _ q17 (@Cash.Proof.hz ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z) :);
                  (Cash.Proof.hfalse q18 :)
                exact Classical.byContradiction q19))

/-- A prime rectangle applied to a pair of bands. -/
def stubs (L : Type) [Field L] (ps : Finset Nat.Primes) (js : Finset ℕ+) (A B : Band) :=
  ∑ p ∈ ps, ∑ j ∈ js, von L (p,j) * A.overlapMu B ((p.val : ℝ)^j.val)

/- Degree times expected saving on one slice is independent of the place. -/
omit [NumberField F] in
lemma slice_avg (ha : Hue K a) (hb : Hue K b)
    (c : Cut) (A B : Band) {p : Nat.Primes} (hp : Unram K p) (v : FinEmb F p) :
    d K * (law ha).avg (fun σ => (law hb).avg (slice ι c A B v σ)) =
      ∑ j ∈ c.js, blend (a*b) (von ℚ (p,j)) (von K (p,j)) *
        A.overlapMu B ((p.val : ℝ)^j.val) := by
  unfold slice
  simp only [← Prob.mul_avg, Prob.avg_sum, ← Prob.avg_mul]
  (suffices q0 : ∀ (i : ℕ+), @Eq ℝ (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (d K) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ
     (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (log (Nat.cast p.val)) (((law ha).avg fun x => (law hb).avg (matchFee (step ι v i) x)) * Band.overlapMu A B (Nat.cast p.val ^ PNat.val i)))) (blend (a * b)
     (von ℚ (p, i)) (von K (p, i)) * Band.overlapMu A B (Nat.cast p.val ^ PNat.val i)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      exact @Sums.pointwise _ _ _ _ _ _ false (sumEq c.js) _ _ _ _ (@Sums.mul_left ℝ _ (ℕ+) _ _ _ _ _ (@Sums.mul_left ℝ _ (ℕ+) _ _ _ _ _ (@Sums.self ℝ _ (ℕ+) _ _ _ True.intro))) (@Sums.self ℝ _ (ℕ+) _ _ _ True.intro) True.intro q0))
  intro j
  have h := match_avg ha hb (step ι v j)
  rw [match_step ι v hp] at h
  rw [von, von, coeff_rat]
  simp only [PNT.logp, PP.p]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   let q2 := log (Nat.cast p.val)
   have q3 := @to_charZero _ _ qi2
   let q4 := (law ha).avg fun x => (law hb).avg (matchFee (step ι v j) x)
   let q5 := Band.overlapMu A B (Nat.cast p.val ^ PNat.val j)
   let q6 := q2 * (q4 * q5)
   let q7 := d K * q6
   let q8 := blend (a * b) (1 * q2) (coeff K (p, j) * q2) * q5
   let q9 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q10 := @Cash.Proof.epsL ℝ q9 (Cash.Proof.pre b 1 Cash.Proof.eps)
   have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q10) rfl
   have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 a) (@Cash.Proof.normAtom ℝ q9 b) q11
   let q13 := Cash.Proof.pre (coeff K (p, j)) 1 Cash.Proof.eps
   have q14 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q13)
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q14) (@Eq.refl Bool true)
   have q16 := Cash.Proof.normMul _ _ _ _ _ q12 (@Cash.Proof.normAtom ℝ q9 (coeff K (p, j))) q15
   let q17 := Cash.Proof.pre a 1 (Cash.Proof.pre b 1 Cash.Proof.eps)
   have q18 := @Cash.Proof.cLeaf ℝ q9 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q19 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
   have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q9) (Cash.Proof.normNeg _ _ _ q12 q18) q19
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q17) rfl
   have q23 := Cash.Proof.normMul _ _ _ _ _ q20 (@Cash.Proof.normOne ℝ q9) (Cash.Proof.mulL _ _ _ _ _ _ q21 q22 q19)
   have q24 := Cash.Proof.normAdd _ _ _ _ _ q16 q23 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   let q25 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q26 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q25)
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 (@Eq.refl Bool true)
   have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (d K)) (@Cash.Proof.normAtom ℝ q9 q4) q27
   have q29 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (d K) 1 q25) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q30 := Cash.Proof.normSub _ _ _ _ _ q24 (Cash.Proof.normNeg _ _ _ q28 q29) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q31 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q30 h
   let q32 := Cash.Proof.pre a 1 (Cash.Proof.pre b 1 q13)
   have q33 := Cash.Proof.preR q5 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q32)
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q33) (@Eq.refl Bool true)
   let q35 := Cash.Proof.pre q5 1 Cash.Proof.eps
   let q36 := Cash.Proof.pre q2 1 q35
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q36) (@Eq.refl Bool true)
   let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
   let q39 := Cash.Proof.pre q2 1 (Cash.Proof.pre q5 1 q32)
   let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
   have q41 := Cash.Proof.mulL _ _ _ _ _ _ q37 q34 (@Cash.Proof.ajs ℝ q9 q38 q40)
   have q42 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.preR ℝ _ q2 q25 q35 _ 1 (@Cash.Proof.preL ℝ _ q4 _ q35 q35 1 (@Cash.Proof.epsL ℝ _ q35)))
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q42 rfl
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preR ℝ _ q2 q17 q35 _ 1 (@Cash.Proof.preR ℝ _ q5 q17 _ q17 1 (@Cash.Proof.epsR ℝ q9 q17))) rfl
   let q45 := Cash.Proof.pre q2 1 (Cash.Proof.pre q5 1 q17)
   let q46 := Cash.Proof.leaf ⟨0, 1, 0⟩ q45
   let q47 := Cash.Proof.pre q4 1 q35
   let q48 := Cash.Proof.pre q2 1 q47
   let q49 := Cash.Proof.pre (d K) 1 q48
   let q50 := Cash.Proof.leaf ⟨0, 1, 0⟩ q49
   have q51 := Cash.Proof.mulL _ _ _ _ _ _ q44 q43 (@Cash.Proof.ajs ℝ q9 q46 q50)
   have q52 := Cash.Proof.mulL _ _ _ _ _ _ q41 q51 (@Cash.Proof.ajs ℝ _ _ _)
   have q54 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q13)
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
   have q56 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (coeff K (p, j))) (@Cash.Proof.normAtom ℝ q9 q2) q55
   have q57 := Cash.Proof.preR q2 _ _ _ 1 (Cash.Proof.preL a _ _ _ 1 q14)
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
   have q59 := @Cash.Proof.epsL ℝ q9 (Cash.Proof.pre q2 1 Cash.Proof.eps)
   have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
   have q61 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q9) (@Cash.Proof.normAtom ℝ q9 q2) q60
   have q62 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q17)
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q62 rfl
   have q64 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 q17))
   have q65 := Cash.Proof.normMul _ _ _ _ _ q20 q61 (Cash.Proof.mulL _ _ _ _ _ _ q60 q63 q64)
   have q66 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q12 q56 q58) q65 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q67 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q35)
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
   have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q2 q32 q35 _ 1 q33) rfl
   have q70 := Cash.Proof.mulL _ _ _ _ _ _ q69 q68 (@Cash.Proof.aj ℝ q9 q40 q38)
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q2 q17 q35 _ 1 (@Cash.Proof.preR ℝ _ q5 q17 _ q17 1 (@Cash.Proof.epsR ℝ q9 q17))) rfl
   let q72 := Cash.Proof.node q40 q38
   have q73 := Cash.Proof.mulL _ _ _ _ _ _ q70 q71 (@Cash.Proof.ajs ℝ q9 q72 q46)
   have q74 := Cash.Proof.normMul _ _ _ _ _ q66 (@Cash.Proof.normAtom ℝ q9 q5) q73
   have q75 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q47 q47 1 (@Cash.Proof.epsL ℝ q9 q47)
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q75 (@Eq.refl Bool true)
   have q77 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q35)
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 rfl
   have q79 := @Cash.Proof.normMul ℝ _ q4 q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q25) (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) (Cash.Proof.leaf ⟨1, 0, 0⟩ q47) (@Cash.Proof.normAtom ℝ q9 q4) (@Cash.Proof.normAtom ℝ q9 q5) q78
   have q80 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q2) q79 q76
   have q81 := @Cash.Proof.preL ℝ _ (d K) Cash.Proof.eps q48 q48 1 (@Cash.Proof.epsL ℝ q9 q48)
   have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 (@Eq.refl Bool true)
   let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
   have q84 := @Cash.Proof.normMul ℝ _ (d K) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q48) q83 (@Cash.Proof.normAtom ℝ q9 (d K)) q80 q82
   have q85 := @Cash.Proof.cLeaf ℝ q9 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q86 := Cash.Proof.normSub q8 _ _ _ _ q74 (@Cash.Proof.normNeg ℝ _ q7 q83 q50 q84 q85) (@Cash.Proof.left0 ℝ _ q46 q72 q50 _ _ (@Cash.Proof.ajs ℝ q9 q46 q50) (@Cash.Proof.aj ℝ _ _ q72))
   have q87 := fun (q53 : Cash.Proof.cmp Cash.Proof.Kind.gt q7 q8) => Cash.Proof.certify _ _ _ _ q86 q53
   have q89 := @Cash.Proof.cLeaf ℝ q9 q45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q90 := @Cash.Proof.cLeaf ℝ q9 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q91 := @Cash.Proof.cLeaf ℝ q9 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q92 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
   let q93 := Cash.Proof.leaf ⟨0, 1, 0⟩ q36
   have q94 := @Cash.Proof.both ℝ _ q40 q38 q92 q93 Cash.Proof.z Cash.Proof.z Cash.Proof.z q90 q91 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q95 := Cash.Proof.both _ _ _ _ _ _ _ q89 q94 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q96 := Cash.Proof.normSub _ _ _ _ _ q84 (Cash.Proof.normNeg q8 _ _ q74 q95) (@Cash.Proof.right0 ℝ _ _ _ q83 _ _ (@Cash.Proof.aj ℝ _ q83 _) (@Cash.Proof.aj ℝ _ _ _))
   have q97 := fun (q88 : Cash.Proof.cmp Cash.Proof.Kind.gt q8 q7) => Cash.Proof.certify _ _ _ _ q96 q88
   let q99 := Cash.Proof.node q50 q46
   let q100 := Cash.Proof.node q99 q72
   have q101 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q49) (@Eq.refl Bool true)
   have q102 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q45) (@Eq.refl Bool true)
   let q103 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
   have q104 := Cash.Proof.mulL _ _ _ _ _ _ q101 q102 (@Cash.Proof.aj ℝ q9 q83 q103)
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q39) (@Eq.refl Bool true)
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q36) (@Eq.refl Bool true)
   let q107 := Cash.Proof.node q92 q93
   have q108 := @Cash.Proof.mulL ℝ _ q40 q38 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q92 q93 q107 q105 q106 (@Cash.Proof.aj ℝ q9 q92 q93)
   let q109 := Cash.Proof.node q83 q103
   have q110 := Cash.Proof.mulL _ _ _ _ _ _ q104 q108 (@Cash.Proof.aj ℝ q9 q109 q107)
   have q111 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q31 q52) q110
   have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q49) rfl
   have q113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q45) rfl
   have q114 := @Cash.Proof.mulL ℝ _ q83 q103 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q50 q46 q99 q112 q113 (@Cash.Proof.aj ℝ q9 q50 q46)
   have q115 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q39) rfl
   have q116 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q36) rfl
   have q117 := @Cash.Proof.mulL ℝ _ q92 q93 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q40 q38 q72 q115 q116 (@Cash.Proof.aj ℝ q9 q40 q38)
   have q118 := @Cash.Proof.mulL ℝ _ q109 q107 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q99 q72 q100 q114 q117 (@Cash.Proof.aj ℝ q9 q99 q72)
   have q119 := @Cash.Proof.heqMul ℝ _ (Cash.Proof.node q109 q107) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q100 q111 q118
   have q120 := @Cash.Proof.cLeaf ℝ q9 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q121 := Cash.Proof.both _ _ _ _ _ _ _ q120 q89 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q122 := Cash.Proof.both _ _ _ _ _ _ _ q121 q94 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q124 := fun (q98 : Cash.Proof.Holds Cash.Proof.Kind.gt q100) => have q123 := (Cash.Proof.hadd _ _ _ _ _ q98 (Cash.Proof.heqMul _ _ _ q119 q110) q122 :); (Cash.Proof.hfalse q123 :)
   have q127 := fun (q1 : ¬q7 = q8) => have q125 := (Or.resolve_left (Or.imp q87 q97 (Cash.Proof.neCases _ _ _ q1)) q124 :); have q126 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q31 q52) q125 q122 :); (Cash.Proof.hfalse q126 :)
   exact Classical.byContradiction q127)

lemma prob_expect {U V : Type} [Fintype V] (q : Prob U) (f : U → V → ℝ) :
    q.avg (fun x => 𝔼 v, f x v) = 𝔼 v, q.avg (fun x => f x v) := by
  simp_rw [Finset.expect_eq_sum_div_card, div_eq_inv_mul, ← Prob.mul_avg, Prob.avg_sum]

lemma saving_avg (ha : Hue K a) (hb : Hue K b)
    (c : Cut) (A B : Band) :
    d K * (law ha).avg (fun σ => (law hb).avg (saving ι c A B σ)) =
      blend (a*b)
        (stubs ℚ (c.unram K) c.js A B)
        (stubs K (c.unram K) c.js A B) := by
  unfold saving blend stubs
  simp_rw [Prob.avg_sum, prob_expect]
  (suffices q0 : ∀ (i : Nat.Primes), (i ∈ Cut.unram c K) → @Eq ℝ (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (d K) (@Finset.expect (FinEmb F i) ℝ _ _
     (@Finset.univ (FinEmb F i) (@Embeddings.instFintypeRingHom F _ (Cp i) (@UniformSpace.Completion.instField (PadicAlgCl i.val) _ _ (saving._proof_2 i) (saving._proof_3 i) (saving._proof_4 i)) (saving._proof_6 i) _)) (fun v =>
     (law ha).avg fun x => (law hb).avg fun x_1 => slice ι c A B v x x_1))) (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ (@Distrib.toAdd ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ
     (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (a * b) (∑ j ∈ c.js, von K (i, j) * Band.overlapMu A B (Nat.cast i.val ^ PNat.val j))) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ
     (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (1 - a * b) (∑ j ∈ c.js, von ℚ (i, j) * Band.overlapMu A B (Nat.cast i.val ^ PNat.val j)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4 qi5
      exact @Sums.along _ _ _ _ _ Eq false (sumEq (Cut.unram c K)) _ _ _ _ (@Sums.mul_left ℝ _ _ _ _ _ _ _ (@Sums.self ℝ _ _ _ _ _ True.intro)) (@Sums.add ℝ _ _ _ _ _ _ _ _ (@Sums.mul_left ℝ _ _ _ _ _ _ _
        (@Sums.self ℝ _ _ _ _ _ True.intro)) (@Sums.mul_left ℝ _ _ _ _ _ _ _ (@Sums.self ℝ _ _ _ _ _ True.intro))) True.intro q0))
  intro p hp
  (suffices q0 : ∀ (i : FinEmb F p), @Eq ℝ (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (d K) ((law ha).avg fun x => (law hb).avg fun x_1 =>
     slice ι c A B i x x_1)) (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ (@Distrib.toAdd ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ
     (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (a * b) (∑ j ∈ c.js, von K (p, j) * Band.overlapMu A B (Nat.cast p.val ^ PNat.val j))) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ
     (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (1 - a * b) (∑ j ∈ c.js, von ℚ (p, j) * Band.overlapMu A B (Nat.cast p.val ^ PNat.val j)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4 qi5
      have q1 := @FloorSemiring.instCharZero ℝ semiring partialOrder FloorRing.toFloorSemiring
      have q2 := primeFact p
      have q3 := @Valued.isTopologicalDivisionRing (PadicAlgCl p.val) ((AlgebraicClosure.instField ℚ_[p.val]).toDivisionRing) NNReal NNReal.instLinearOrderedCommGroupWithZero (PadicAlgCl.valued p.val)
      have q4 := @Valued.completable (PadicAlgCl p.val) (AlgebraicClosure.instField ℚ_[p.val]) NNReal NNReal.instLinearOrderedCommGroupWithZero (PadicAlgCl.valued p.val)
      have q5 := @Valued.toIsUniformAddGroup (PadicAlgCl p.val) ((AlgebraicClosure.instField ℚ_[p.val]).toDivisionRing.toRing) NNReal NNReal.instLinearOrderedCommGroupWithZero (PadicAlgCl.valued p.val)
      have q6 := @PadicComplex.charZero _ q2
      have q7 := @Embeddings.instNonemptyRingHom _ _ _ _ q6 qi5 (@PadicComplex.isAlgClosed _ q2)
      have q8 := @instHasMemberUnivOfNonempty _ _ q7
      exact @Sums.pointwise _ _ _ _ _ _ false (expectEq Finset.univ) _ _ _ _ (@Sums.mul_left ℝ _ _ _ _ _ _ _ (@Sums.self ℝ _ _ _ _ _ True.intro)) (@Display.probability ℝ _ _ _ _ _ (@display_std ℝ _ _ _ _) _ rfl) True.intro q0))
  intro v
  rw [slice_avg ι ha hb c A B ((Finset.mem_filter.mp hp).2) v]
  (suffices q0 : ∀ (i : ℕ+), @Eq ℝ (blend (a * b) (von ℚ (p, i)) (von K (p, i)) * Band.overlapMu A B (Nat.cast p.val ^ PNat.val i)) (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ (@Distrib.toAdd ℝ
     (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (a * b) (von K
     (p, i) * Band.overlapMu A B (Nat.cast p.val ^ PNat.val i))) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (1 - a * b) (von ℚ (p, i) * Band.overlapMu A B
     (Nat.cast p.val ^ PNat.val i)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _ _ _ _
      exact @Sums.pointwise _ _ _ _ _ _ false (sumEq c.js) _ _ _ _ (@Sums.self ℝ _ (ℕ+) _ _ _ True.intro) (@Sums.add ℝ _ (ℕ+) _ _ _ _ _ _ (@Sums.mul_left ℝ _ (ℕ+) _ _ _ _ _ (@Sums.self ℝ _ (ℕ+) _ _ _ True.intro)) (@Sums.mul_left ℝ _
        (ℕ+) _ _ _ _ _ (@Sums.self ℝ _ (ℕ+) _ _ _ True.intro))) True.intro q0)); intro; 
                    (set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1 _ _ _ _ qi2
                     let q2 := von ℚ (p, qi2)
                     let q3 := von K (p, qi2)
                     let q4 := Band.overlapMu A B (Nat.cast p.val ^ PNat.val qi2)
                     let q5 := blend (a * b) q2 q3 * q4
                     let q6 := a * b * (q3 * q4) + (1 - a * b) * (q2 * q4)
                     let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                     have q9 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre b 1 Cash.Proof.eps)
                     have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q9) rfl
                     have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 a) (@Cash.Proof.normAtom ℝ q8 b) q10
                     let q12 := Cash.Proof.pre q4 1 Cash.Proof.eps
                     have q13 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q12)
                     have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 (@Eq.refl Bool true)
                     have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q3) (@Cash.Proof.normAtom ℝ q8 q4) q14
                     let q16 := Cash.Proof.pre q3 1 q12
                     have q17 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q16)
                     have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q17) (@Eq.refl Bool true)
                     let q19 := Cash.Proof.pre q2 1 q12
                     have q20 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q19)
                     have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL a _ _ _ 1 q20) (@Eq.refl Bool true)
                     have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q19) rfl
                     let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
                     let q24 := Cash.Proof.pre a 1 (Cash.Proof.pre b 1 q19)
                     let q25 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
                     have q26 := Cash.Proof.mulL _ _ _ _ _ _ q22 q21 (@Cash.Proof.aj ℝ q8 q23 q25)
                     have q27 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre a 1 (Cash.Proof.pre b 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q28 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 (Cash.Proof.pre b 1 Cash.Proof.eps)))
                     have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) (Cash.Proof.normNeg _ _ _ q11 q27) q28
                     have q30 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q12)
                     have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
                     let q32 := Cash.Proof.pre q2 1 Cash.Proof.eps
                     let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ q32
                     have q34 := @Cash.Proof.normMul ℝ _ q2 q4 q33 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) q23 (@Cash.Proof.normAtom ℝ q8 q2) (@Cash.Proof.normAtom ℝ q8 q4) q31
                     have q35 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q11 q15 q18) (Cash.Proof.normMul _ _ _ _ _ q29 q34 q26) (@Cash.Proof.right0 ℝ _ q23 q25 _ _ _ (@Cash.Proof.aj ℝ _ _ q23) (@Cash.Proof.aj ℝ _ _ q25))
                     have q36 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre q3 1 Cash.Proof.eps)
                     have q37 := Cash.Proof.preL a _ _ _ 1 (Cash.Proof.preL b _ _ _ 1 q36)
                     have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 (@Eq.refl Bool true)
                     have q39 := Cash.Proof.normMul _ _ _ _ _ q11 (@Cash.Proof.normAtom ℝ q8 q3) q38
                     have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q32) rfl
                     have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ a _ q32 _ 1 (@Cash.Proof.preL ℝ _ b _ q32 q32 1 (@Cash.Proof.epsL ℝ q8 q32))) rfl
                     have q42 := @Cash.Proof.ajs ℝ q8 q33 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 (Cash.Proof.pre b 1 q32)))
                     have q43 := Cash.Proof.normMul _ _ _ _ _ q29 (@Cash.Proof.normAtom ℝ q8 q2) (Cash.Proof.mulL _ _ _ _ _ _ q40 q41 q42)
                     have q44 := Cash.Proof.normAdd _ _ _ _ _ q39 q43 (@Cash.Proof.right1 ℝ _ _ q33 _ _ _ (@Cash.Proof.aj ℝ _ _ q33) (@Cash.Proof.aj ℝ _ _ _))
                     have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ a _ q12 _ 1 (@Cash.Proof.preL ℝ _ b _ q12 q16 1 q13)) rfl
                     let q46 := Cash.Proof.pre a 1 (Cash.Proof.pre b 1 q16)
                     let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
                     have q48 := Cash.Proof.mulL _ _ _ _ _ _ q45 q31 (@Cash.Proof.aj ℝ q8 q47 q23)
                     have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ a _ q12 _ 1 (@Cash.Proof.preL ℝ _ b q32 q12 q19 1 q30)) rfl
                     have q50 := @Cash.Proof.ajs ℝ q8 q25 (Cash.Proof.node q47 q23)
                     have q51 := Cash.Proof.normMul _ _ _ _ _ q44 (@Cash.Proof.normAtom ℝ q8 q4) (Cash.Proof.mulL _ _ _ _ _ _ q49 q48 q50)
                     have q52 := @Cash.Proof.cLeaf ℝ q8 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q53 := @Cash.Proof.cLeaf ℝ q8 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q54 := @Cash.Proof.cLeaf ℝ q8 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q55 := @Cash.Proof.both ℝ _ q47 q23 (Cash.Proof.leaf ⟨0, 1, 0⟩ q46) (Cash.Proof.leaf ⟨0, 1, 0⟩ q19) Cash.Proof.z Cash.Proof.z Cash.Proof.z q53 q54 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                     have q56 := Cash.Proof.both _ _ _ _ _ _ _ q55 q52 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                     have q57 := Cash.Proof.normSub _ _ _ _ _ q35 (Cash.Proof.normNeg q5 _ _ q51 q56) q56
                     have q58 := fun (q7 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q6) => Cash.Proof.certify _ _ _ _ q57 q7
                     have q61 := fun (q59 : Cash.Proof.cmp Cash.Proof.Kind.gt q6 q5) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q5 q6 _ _ _ q51 (@Cash.Proof.normNeg ℝ _ q6 _ _ q35 q56) q56) q59
                     have q63 := @Cash.Proof.mzl ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                     have q64 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q8) q63
                     have q66 := fun (q62 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q65 := (Cash.Proof.hadd _ _ _ _ _ q62 q64 (@Cash.Proof.azl ℝ q8 Cash.Proof.z) :); (Cash.Proof.hfalse q65 :)
                     have q69 := fun (q1 : ¬q5 = q6) => have q67 := (Or.resolve_left (Or.imp q58 q61 (Cash.Proof.neCases _ _ _ q1)) q66 :); have q68 := (Cash.Proof.hadd _ _ _ _ _ q67 (@Cash.Proof.hz ℝ q8)
                       (@Cash.Proof.azl ℝ q8 Cash.Proof.z) :); (Cash.Proof.hfalse q68 :)
                     exact Classical.byContradiction q69)

def pole (A B : Band) := A.ell * B.mu + B.ell * A.mu

/-- Pairing with primes, excluding ramification of K. -/
def pre (K : Type) [Field K] [NumberField K] (c : Cut) (a : ℝ) (A B : Band) :=
  pole A B - blend a
    (stubs ℚ (c.unram K) c.js A B)
    (stubs K (c.unram K) c.js A B)

variable {S : Scene} {P : Setup F S} [Laws P] [Rebates P] [Harvest P] [Spectrum.WAPI]
variable {b : ℝ → Band} {m : ℝ → ℕ} {x : ℝ → Batch P K}
    {c : ℝ → Cut} {t : Finset ℝ} {w : ℝ} {ι}

/-- Master profile inequality before estimates or spectral rewriting. -/
lemma Offered.profile (h : Offered ι b m x c t (rate K b m t) w)
    (a : ℝ → ℝ) (ha : ∀ i ∈ insert 0 t, Hue K (a i)) :
    0 ≤
      (d K * tray (rate K b m t) w x t -
        ∑ i ∈ insert 0 t, m i * (b i).ell * (spanU b m t - south (m i) (b i))) +
      ∑ p ∈ pairs (insert 0 t), m p.1 * (m p.2 : ℝ) *
        pre K (c p.2) (a p.1 * a p.2) (b p.1) (b p.2) := by
  let q (i : ℝ) := if hi : i ∈ insert 0 t then law (ha i hi) else Prob.point 1
  unfold spanU
  rw [← pairs_cross (insert 0 t) (fun i => m i * (b i).ell) (fun i => south (m i) (b i))]
  rw [sub_add_eq_add_sub, sub_nonneg, ← sub_le_iff_le_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.price_avg q) (d_pos K).le)
  (suffices qqq0 : ∀ (i : ℝ × ℝ), (i ∈ pairs (insert 0 t)) → @LE.le ℝ instPreorder.toLE (@HSub.hSub ℝ ℝ ℝ (@instHSub ℝ instField.toDivisionRing.toAddGroupWithOne.toAddGroup.toSub) (Nat.cast (m i.1) * Band.ell (b i.1) * south (m i.2)
     (b i.2) + Nat.cast (m i.2) * Band.ell (b i.2) * south (m i.1) (b i.1)) (Nat.cast (m i.1) * Nat.cast (m i.2) * pre K (c i.2) (a i.1 * a i.2) (b i.1) (b i.2))) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ
     (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (d K) (Nat.cast (m i.1) * Nat.cast (m i.2) * (q i.1).avg fun σ => (q i.2).avg (saving ι (c i.2) (b i.1) (b i.2) σ))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qqi1 qqi2 qqi3 qqi4 qqi5 _ _ _ _
      exact @Sums.along _ _ _ _ _ LE.le false (sumLe (pairs (insert 0 t))) _ _ _ _ (@Sums.sub ℝ _ _ _ _ _ _ _ _ (@Sums.self ℝ _ _ _ _ _ True.intro) (@Sums.self ℝ _ _ _ _ _ True.intro)) (@Sums.mul_left ℝ _ _ _ _ _ _ _
        (@Sums.self ℝ _ _ _ _ _ True.intro)) True.intro qqq0))
  intro p hp
  obtain ⟨hi,hj,_⟩ := mem_pairs.mp hp
  rw [mul_left_comm]
  simp only [q, dif_pos hi, dif_pos hj]
  rw [saving_avg]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 qqi2 _ _ _ _ _ _ _ _
   let qq2 : ℝ := Nat.cast (m p.1)
   let qq3 := b p.1
   let qq4 := Band.ell qq3
   let qq5 := b p.2
   let qq6 : ℝ := Nat.cast (m p.2)
   let qq7 := Band.ell qq5
   let qq8 := qq2 * qq4 * south (m p.2) qq5 + qq6 * qq7 * south (m p.1) qq3
   let qq9 := qq8 - qq2 * qq6 * pre K (c p.2) (a p.1 * a p.2) qq3 qq5
   let qq10 := blend (a p.1 * a p.2) (stubs ℚ (Cut.unram (c p.2) K) (c p.2).js qq3 qq5) (stubs K (Cut.unram (c p.2) K) (c p.2).js qq3 qq5)
   let qq11 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have qq12 := @Cash.Proof.epsL ℝ qq11 (Cash.Proof.pre qq4 1 Cash.Proof.eps)
   have qq13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq2 _ _ _ 1 qq12) rfl
   have qq14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq2) (@Cash.Proof.normAtom ℝ qq11 qq4) qq13
   have qq15 := @Cash.Proof.epsL ℝ qq11 (Cash.Proof.pre (Band.mu qq5) 1 Cash.Proof.eps)
   have qq16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq6 _ _ _ 1 qq15) rfl
   have qq17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq6) (@Cash.Proof.normAtom ℝ qq11 (Band.mu qq5)) qq16
   have qq18 := Cash.Proof.preR qq6 _ _ _ 1 (Cash.Proof.preL qq4 _ _ _ 1 qq15)
   have qq19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq2 _ _ _ 1 qq18) (@Eq.refl Bool true)
   have qq20 := @Cash.Proof.epsL ℝ qq11 (Cash.Proof.pre qq7 1 Cash.Proof.eps)
   have qq21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq6 _ _ _ 1 qq20) rfl
   have qq22 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq6) (@Cash.Proof.normAtom ℝ qq11 qq7) qq21
   have qq23 := @Cash.Proof.epsL ℝ qq11 (Cash.Proof.pre (Band.mu qq3) 1 Cash.Proof.eps)
   have qq24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq2 _ _ _ 1 qq23) rfl
   have qq25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq2) (@Cash.Proof.normAtom ℝ qq11 (Band.mu qq3)) qq24
   have qq26 := Cash.Proof.preL qq6 _ _ _ 1 (Cash.Proof.preL qq7 _ _ _ 1 qq23)
   have qq27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR qq2 _ _ _ 1 qq26) (@Eq.refl Bool true)
   have qq28 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ qq14 qq17 qq19) (Cash.Proof.normMul _ _ _ _ _ qq22 qq25 qq27) (@Cash.Proof.ajs ℝ _ _ _)
   let qq29 := Cash.Proof.pre qq6 1 Cash.Proof.eps
   have qq30 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq11 qq29)
   have qq31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq30 rfl
   have qq32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq2) (@Cash.Proof.normAtom ℝ qq11 qq6) qq31
   have qq33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq4 _ _ _ 1 qq15) rfl
   have qq34 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq4) (@Cash.Proof.normAtom ℝ qq11 (Band.mu qq5)) qq33
   have qq35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq7 _ _ _ 1 qq23) rfl
   have qq36 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq7) (@Cash.Proof.normAtom ℝ qq11 (Band.mu qq3)) qq35
   let qq37 := Cash.Proof.pre qq4 1 (Cash.Proof.pre (Band.mu qq5) 1 Cash.Proof.eps)
   let qq38 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq37
   let qq39 := Cash.Proof.pre qq7 1 (Cash.Proof.pre (Band.mu qq3) 1 Cash.Proof.eps)
   let qq40 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq39
   have qq41 := Cash.Proof.normAdd _ _ _ _ _ qq34 qq36 (@Cash.Proof.aj ℝ qq11 qq38 qq40)
   let qq42 := Cash.Proof.pre qq10 1 Cash.Proof.eps
   have qq43 := @Cash.Proof.cLeaf ℝ qq11 qq42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq44 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq10) qq43
   let qq45 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq42
   have qq46 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq45 qq38) qq40
   have qq47 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq38 qq45) qq46
   have qq48 := @Cash.Proof.preL ℝ _ qq6 Cash.Proof.eps qq42 qq42 1 (@Cash.Proof.epsL ℝ qq11 qq42)
   let qq49 := Cash.Proof.pre qq6 1 qq42
   have qq50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ qq2 qq29 qq42 qq49 1 qq48) (@Eq.refl Bool true)
   have qq51 := @Cash.Proof.preL ℝ _ qq6 Cash.Proof.eps qq37 qq37 1 (@Cash.Proof.epsL ℝ qq11 qq37)
   let qq52 := Cash.Proof.pre qq6 1 qq37
   have qq53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ qq2 qq29 qq37 qq52 1 qq51) (@Eq.refl Bool true)
   have qq54 := Cash.Proof.mulR _ _ _ _ _ _ qq50 qq53 (@Cash.Proof.aj ℝ _ _ _)
   have qq55 := @Cash.Proof.preL ℝ _ qq6 Cash.Proof.eps qq39 qq39 1 (@Cash.Proof.epsL ℝ qq11 qq39)
   let qq56 := Cash.Proof.pre qq6 1 qq39
   have qq57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ qq2 qq29 qq39 qq56 1 qq55) (@Eq.refl Bool true)
   have qq58 := Cash.Proof.mulR _ _ _ _ _ _ qq54 qq57 (@Cash.Proof.ajs ℝ _ _ _)
   have qq59 := Cash.Proof.normMul _ (pole qq3 qq5 - qq10) _ _ _ qq32 (Cash.Proof.normSub _ _ _ _ _ qq41 qq44 qq47) qq58
   have qq60 := @Cash.Proof.cLeaf ℝ qq11 (Cash.Proof.pre qq2 1 qq56) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq61 := Cash.Proof.pre qq2 1 qq49
   have qq62 := @Cash.Proof.cLeaf ℝ qq11 qq61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq63 := @Cash.Proof.cLeaf ℝ qq11 (Cash.Proof.pre qq2 1 qq52) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq64 := Cash.Proof.both _ _ _ _ _ _ _ qq62 qq63 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
   have qq65 := Cash.Proof.both _ _ _ _ _ _ _ qq60 qq64 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
   have qq66 := Cash.Proof.normSub qq8 _ _ _ _ qq28 (Cash.Proof.normNeg _ _ _ qq59 qq65) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ qq60 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ qq63 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.azl ℝ _ _))
   have qq67 := @Cash.Proof.cLeaf ℝ qq11 qq61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ qq2 qq29 qq42 qq49 1 qq48) rfl
   have qq69 := Cash.Proof.normMul _ _ _ _ _ qq32 (@Cash.Proof.normAtom ℝ qq11 qq10) qq68
   have qq70 := Cash.Proof.normSub qq9 _ _ _ _ qq66 (Cash.Proof.normNeg _ _ _ qq69 qq67) qq67
   have qq73 := fun (qq1 : ¬qq9 ≤ qq2 * qq6 * qq10) => have qq71 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq70 (@Cash.Proof.negLE ℝ _ qq9 _ qq1) :); have qq72 := (Cash.Proof.hadd _ _ _ _ _ qq71 (@Cash.Proof.hz ℝ qq11)
     (@Cash.Proof.azl ℝ qq11 Cash.Proof.z) :); (Cash.Proof.hfalse qq72 :)
   exact Classical.byContradiction qq73)

end OAI.NumberTheory.RankCircuits.DES
