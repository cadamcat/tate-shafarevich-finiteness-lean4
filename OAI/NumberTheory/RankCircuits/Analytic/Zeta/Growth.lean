-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Edge

/-! Order-one growth from factorial moments. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta


open Real
variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

def bill (j : ℕ) : ℝ := (j+1 : ℝ) * 2^j

lemma le_bill (j : ℕ) : (2 : ℝ)^j ≤ bill j := by (set_option backward.isDefEq.respectTransparency false in
                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                  have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                  have q5 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast j) 1 Cash.Proof.eps))
                                                  have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast j)) q4 q5
                                                  have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (@Cash.Rules.natNonneg ℝ q3 j)
                                                  have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q9
                                                  have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ((2 ^ j : ℝ) :)) q10 (@Cash.Proof.ajs ℝ _ _ _)
                                                  have q13 := fun (q8 : (@LE.le ℝ _ 1 (2 ^ j) :)) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 q8
                                                  have q15 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                  have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q15
                                                  have q17 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q16 q17
                                                  have q20 := fun (q14 : @LT.lt ℝ _ 2 1) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 q14
                                                  have q21 := And.right (And.right (@Cash.Rules.powFacts ℝ q3 2 j))
                                                  have q23 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q25 := fun (q22 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } Cash.Proof.eps)) =>
                                                    have q24 := (Cash.Proof.hadd _ _ _ _ _ q22 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q23 :); (Cash.Proof.hfalse q24 :)
                                                  have q26 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Nat.cast j) 1 Cash.Proof.eps)
                                                  have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q26 rfl
                                                  have q28 := @Cash.Proof.epsL ℝ q3 ((Cash.Proof.pre (2 ^ j) 1 Cash.Proof.eps : ℝ) :)
                                                  have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast j) _ _ _ 1 q28) rfl
                                                  have q30 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast j) 1 Cash.Proof.eps)) ((Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast j) 1 (Cash.Proof.pre
                                                    (2 ^ j) 1 Cash.Proof.eps)) : ℝ) :)
                                                  have q31 := Cash.Proof.hmul _ _ _ _ _ q7 (Or.resolve_right (Or.imp q13 q20 q21) q25) (Cash.Proof.mulR _ _ _ _ _ _ q27 q29 q30)
                                                  have q32 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast j) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                  have q33 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast j)) (@Cash.Proof.normOne ℝ q3) q32
                                                  have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                                  have q35 := Cash.Proof.mulL _ _ _ _ _ _ q34 q29 (@Cash.Proof.aj ℝ _ _ _)
                                                  have q36 := Cash.Proof.normMul _ _ _ _ _ q33 (@Cash.Proof.normAtom ℝ q3 ((2 ^ j : ℝ) :)) q35
                                                  have q37 := @Cash.Proof.cLeaf ℝ q3 ((Cash.Proof.pre (2 ^ j) 1 Cash.Proof.eps : ℝ) :) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q38 := @Cash.Proof.cLeaf ℝ q3 ((Cash.Proof.pre (Nat.cast j) 1 (Cash.Proof.pre (2 ^ j) 1 Cash.Proof.eps) : ℝ) :) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q39 := Cash.Proof.both _ _ _ _ _ _ _ q37 q38 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                  have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ((2 ^ j : ℝ) :)) (Cash.Proof.normNeg _ _ _ q36 q39) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q37 (@Cash.Proof.azl ℝ _ _))
                                                  have q44 := fun (q1 : (¬2 ^ j ≤ bill j :)) => have q41 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q40 (Cash.Proof.negLE _ _ _ q1) :); have q42 := (Cash.Proof.hadd _ _ _ _ _ q41 q7
                                                    (@Cash.Proof.aj ℝ _ _ _) :); have q43 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q31 q42 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q38 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                    (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q43 :)
                                                  exact Classical.byContradiction q44)

lemma one_le_bill (j : ℕ) : 1 ≤ bill j :=
  (one_le_pow₀ (by norm_num)).trans (le_bill j)

private lemma fac (j : ℕ) :
    Gamma (((2 : ℝ)^(j+2)) + 1) ≤ exp (8 * bill j) := by
  let n := 2^(j+2)
  have hn : (n : ℝ) = 2^(j+2) := by simp [n]
  rw [← hn, Gamma_nat_eq_factorial]
  calc
    _ ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    _ ≤ exp (j+2) ^ n := by
      gcongr
      rw [hn, ← Nat.cast_ofNat (R := ℝ) (n := 2)]
      simpa [← exp_nat_mul] using
        pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num)
          (show 2 ≤ exp 1 by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                              have q6 := fun (q1 : ¬2 ≤ rexp 1) => have q3 : ((rexp 1) : ℝ) < 2 := ((not_le.mp q1) :); have q4 : ((1 + 1) : ℝ) ≤ (rexp 1) := ((add_one_le_exp 1) :);
                                (lt_irrefl _ (by linear_combination q3 + q4 : (0 : ℝ) < 0) :)
                              exact Classical.byContradiction q6)) (j+2)
    _ ≤ _ := by rw [← exp_nat_mul, hn, exp_le_exp]; (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                                     let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                     have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                     have q6 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast j) 1 Cash.Proof.eps))
                                                     have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast j)) q5 q6
                                                     have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (@Cash.Rules.natNonneg ℝ q4 j)
                                                     have q10 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q4) q10
                                                     have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ((2 ^ j : ℝ) :)) q11 (@Cash.Proof.ajs ℝ _ _ _)
                                                     have q14 := fun (q9 : (@LE.le ℝ _ 1 (2 ^ j) :)) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 q9
                                                     have q16 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                     have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 2) q16
                                                     have q18 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q17 q18
                                                     have q21 := fun (q15 : @LT.lt ℝ _ 2 1) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19 q15
                                                     have q22 := And.right (And.right (@Cash.Rules.powFacts ℝ q4 2 j))
                                                     have q24 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q26 := fun (q23 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } Cash.Proof.eps)) =>
                                                       have q25 := (Cash.Proof.hadd _ _ _ _ _ q23 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) q24 :); (Cash.Proof.hfalse q25 :)
                                                     have q27 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Nat.cast j) 1 Cash.Proof.eps)
                                                     have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q27 rfl
                                                     have q29 := @Cash.Proof.epsL ℝ q4 ((Cash.Proof.pre (2 ^ j) 1 Cash.Proof.eps : ℝ) :)
                                                     have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast j) _ _ _ 1 q29) rfl
                                                     have q31 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast j) 1 Cash.Proof.eps)) ((Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast j) 1 (Cash.Proof.pre
                                                       (2 ^ j) 1 Cash.Proof.eps)) : ℝ) :)
                                                     have q32 := Cash.Proof.hmul _ _ _ _ _ q8 (Or.resolve_right (Or.imp q14 q21 q22) q26) (Cash.Proof.mulR _ _ _ _ _ _ q28 q30 q31)
                                                     have q33 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q4 2)
                                                     have q34 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                     have q35 := @Cash.Proof.epsR ℝ q4 ((Cash.Proof.pre (2 ^ j) 1 Cash.Proof.eps : ℝ) :)
                                                     have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q35 rfl
                                                     have q37 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ((2 ^ j : ℝ) :)) (Cash.Proof.powDouble _ _ _ _ q33 q34) q36
                                                     have q38 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast j) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                     have q39 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast j)) (@Cash.Proof.normNat ℝ q4 2) q38
                                                     have q40 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q35 rfl
                                                     have q41 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (Cash.Proof.preR (Nat.cast j) _ _ _ 1 q35) rfl
                                                     have q42 := @Cash.Proof.aj ℝ q4 ((Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre (2 ^ j) 1 Cash.Proof.eps) : ℝ) :) ((Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Nat.cast j) 1 (Cash.Proof.pre
                                                       (2 ^ j) 1 Cash.Proof.eps)) : ℝ) :)
                                                     have q43 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.powAdd ℝ q4 2 j 2) q37) q39 (Cash.Proof.mulR _ _ _ _ _ _ q40 q41 q42)
                                                     have q44 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast j) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                     have q45 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast j)) (@Cash.Proof.normOne ℝ q4) q44
                                                     have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                                                     have q47 := Cash.Proof.mulL _ _ _ _ _ _ q46 q30 (@Cash.Proof.aj ℝ _ _ _)
                                                     have q48 := Cash.Proof.normMul _ _ _ _ _ q45 (@Cash.Proof.normAtom ℝ q4 ((2 ^ j : ℝ) :)) q47
                                                     have q49 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) q29 rfl
                                                     have q50 := @Cash.Proof.epsL ℝ q4 ((Cash.Proof.pre (Nat.cast j) 1 (Cash.Proof.pre (2 ^ j) 1 Cash.Proof.eps) : ℝ) :)
                                                     have q51 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) q50 (@Eq.refl Bool true)
                                                     have q52 := @Cash.Proof.aj ℝ q4 ((Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre (2 ^ j) 1 Cash.Proof.eps) : ℝ) :) ((Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre (Nat.cast j) 1 (Cash.Proof.pre
                                                       (2 ^ j) 1 Cash.Proof.eps)) : ℝ) :)
                                                     have q53 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 8) q48 (Cash.Proof.mulR _ _ _ _ _ _ q49 q51 q52)
                                                     have q54 := @Cash.Proof.cLeaf ℝ q4 ((Cash.Proof.pre (2 ^ j) 1 Cash.Proof.eps : ℝ) :) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                                     have q55 := @Cash.Proof.cLeaf ℝ q4 ((Cash.Proof.pre (Nat.cast j) 1 (Cash.Proof.pre (2 ^ j) 1 Cash.Proof.eps) : ℝ) :) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                                     have q56 := Cash.Proof.both _ _ _ _ _ _ _ q54 q55 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                     have q57 := @Cash.Proof.aLeaf ℝ q4 ((Cash.Proof.pre (Nat.cast j) 1 (Cash.Proof.pre (2 ^ j) 1 Cash.Proof.eps) : ℝ) :) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 4, 0⟩) rfl
                                                     have q58 := @Cash.Proof.azl ℝ q4 ((Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Nat.cast j) 1 (Cash.Proof.pre (2 ^ j) 1 Cash.Proof.eps)) : ℝ) :)
                                                     have q59 := Cash.Proof.normSub _ _ _ _ _ q43 (Cash.Proof.normNeg _ _ _ q53 q56) (Cash.Proof.both _ _ _ _ _ _ _ q54 q57 q58)
                                                     have q61 := @Cash.Proof.epsR ℝ q4 ((Cash.Proof.pre (Nat.cast j) 1 (Cash.Proof.pre (2 ^ j) 1 Cash.Proof.eps) : ℝ) :)
                                                     have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) q61 (@Eq.refl Bool true)
                                                     have q66 := fun (q1 : (¬2 ^ (j + 2) * (Nat.cast j + 2) ≤ 8 * bill j :)) => have q60 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q59 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                       have q63 := (Cash.Proof.hmul _ _ _ _ _ q60 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 3⟩) rfl) q62 :); have q64 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q63 q8 (@Cash.Proof.aj ℝ _ _ _) :);
                                                       have q65 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q32 q64 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                                       (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q65 :)
                                                     exact Classical.byContradiction q66)

private lemma moment_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ j : ℕ, ∃ x : ℝ, 4 * 2^j + 1 ≤ x ∧
      (moment K x).toReal ≤ exp (A * bill j) := by
  refine ⟨|C K| * 10 + copies K * 8 + |(logits K 2).re|, by positivity, fun j ↦ ?_⟩
  have hj : 1 ≤ (2 : ℝ)^j := one_le_pow₀ (by norm_num)
  let x := ((2 : ℝ)^(j+2) + 1) * k K
  have hlo : 4 * 2^j + 1 ≤ x := by (set_option backward.isDefEq.respectTransparency false in
                                    rename_i qi1 qi2 _
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                    have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                    let q7 : ℝ := Cash.Proof.pre (Nat.cast (k K)) 1 Cash.Proof.eps
                                    have q8 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast (k K))) q8
                                    let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                    have q11 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q10
                                    have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 1) q9 q11
                                    have q13 := fun (q4 : k K = 1) => have q6 := (@Cash.Proof.sendCmp ℝ q5 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.eq (k K) 1 q4 :); (Cash.Proof.certify _ _ _ _ q12 q6 :)
                                    have q17 := fun (q14 : k K = 2) => have q15 := (@Cash.Proof.sendCmp ℝ q5 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.eq (k K) 2 q14 :);
                                      (Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q10 _ (@Cash.Proof.normNat ℝ _ 2) q9 (@Cash.Proof.aj ℝ _ _ q10)) q15 :)
                                    let q19 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q10
                                    have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                    have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q7) rfl
                                    let q22 : ℝ := 2 ^ j
                                    let q23 := Cash.Proof.pre q22 1 Cash.Proof.eps
                                    have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q23) rfl
                                    have q25 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q7)
                                    have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) q25 rfl
                                    let q27 := Cash.Proof.leaf ⟨4, 0, 0⟩ q23
                                    let q28 := Cash.Proof.pre q22 1 q7
                                    let q29 := Cash.Proof.leaf ⟨0, 4, 0⟩ q28
                                    have q30 := Cash.Proof.mulL _ _ _ _ _ _ q24 q26 (@Cash.Proof.ajs ℝ q5 q27 q29)
                                    have q31 := @Cash.Proof.aj ℝ q5 q19 (Cash.Proof.node q29 q27)
                                    have q32 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q20 q21 q11) q30 q31
                                    have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                    have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q7) rfl
                                    have q35 := Cash.Proof.mulL _ _ _ _ _ _ q33 q34 (@Cash.Proof.aj ℝ _ _ _)
                                    have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q28) (@Eq.refl Bool true)
                                    have q37 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q5 q23) rfl
                                    let q38 := Cash.Proof.leaf ⟨4, 0, 0⟩ q28
                                    let q39 := Cash.Proof.leaf ⟨0, 4, 0⟩ q23
                                    have q40 := Cash.Proof.mulL _ _ _ _ _ _ q36 q37 (@Cash.Proof.aj ℝ q5 q38 q39)
                                    have q41 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)) (Cash.Proof.node q38 q39)
                                    have q43 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q5 2)
                                    have q44 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                    have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q23) rfl
                                    have q46 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q22) (Cash.Proof.powDouble _ _ _ _ q43 q44) q45
                                    have q47 := @Cash.Proof.ajs ℝ q5 q27 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                    have q48 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans (@Cash.Rules.powAdd ℝ q5 2 j 2) q46) (@Cash.Proof.normOne ℝ q5) q47
                                    have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q7) rfl
                                    have q50 := Cash.Proof.preL q22 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q7)
                                    have q51 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q50 rfl
                                    have q52 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q38
                                    have q53 := Cash.Proof.normMul _ _ _ _ _ q48 (@Cash.Proof.normAtom ℝ q5 (Nat.cast (k K))) (Cash.Proof.mulL _ _ _ _ _ _ q49 q51 q52)
                                    have q54 := @Cash.Proof.cLeaf ℝ q5 q28 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                    have q55 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q38 q10 q29 Cash.Proof.z Cash.Proof.z Cash.Proof.z q8 q54 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                    have q56 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q23) rfl
                                    have q57 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 4) (@Cash.Proof.normAtom ℝ q5 q22) q56
                                    have q58 := Cash.Proof.normAdd _ _ _ _ _ q57 (@Cash.Proof.normOne ℝ q5) q47
                                    have q59 := Cash.Proof.both _ _ _ _ _ _ _ q11 (@Cash.Proof.ajs ℝ q5 q27 q29) q31
                                    have q60 := Cash.Proof.normSub _ _ _ _ _ q58 (Cash.Proof.normNeg _ _ _ q53 q55) q59
                                    have q65 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                    have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q7) rfl
                                    have q67 := Cash.Proof.mulL _ _ _ _ _ _ q65 q66 (@Cash.Proof.aj ℝ _ _ _)
                                    have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q7) rfl
                                    have q69 := Cash.Proof.mulL _ _ _ _ _ _ q20 q68 (@Cash.Proof.aj ℝ _ _ _)
                                    have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) q25 rfl
                                    let q71 := Cash.Proof.leaf ⟨0, 2, 0⟩ q28
                                    have q72 := Cash.Proof.mulL _ _ _ _ _ _ q24 q70 (@Cash.Proof.ajs ℝ q5 q27 q71)
                                    let q73 := Cash.Proof.node q71 q27
                                    have q74 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q7)) q73
                                    have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q7) rfl
                                    have q77 := Cash.Proof.mulL _ _ _ _ _ _ q33 q76 (@Cash.Proof.aj ℝ _ _ _)
                                    have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q28) rfl
                                    let q79 := Cash.Proof.leaf ⟨2, 0, 0⟩ q28
                                    have q80 := Cash.Proof.mulL _ _ _ _ _ _ q78 q37 (@Cash.Proof.aj ℝ q5 q79 q39)
                                    have q81 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q7)) (Cash.Proof.node q79 q39)
                                    have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                    have q84 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl) q83
                                    have q85 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 5, 1⟩) (⟨0, 5, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                    have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 5, 1⟩) (⟨5, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q7) rfl
                                    have q87 := Cash.Proof.mulL _ _ _ _ _ _ q85 q86 (@Cash.Proof.aj ℝ _ _ _)
                                    have q88 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
                                    have q89 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨5, 0, 1⟩ q7)
                                    have q91 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q92 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q91
                                    have q93 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q22) q92 (@Cash.Proof.ajs ℝ _ _ _)
                                    have q94 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q93 hj
                                    have q95 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast (k K))) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                      (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q5 (k K))
                                    have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q7) rfl
                                    have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q50 rfl
                                    have q98 := @Cash.Proof.aj ℝ q5 q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q28)
                                    have q99 := Cash.Proof.hmul _ _ _ _ _ q94 q95 (Cash.Proof.mulL _ _ _ _ _ _ q96 q97 q98)
                                    have q100 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q7) rfl
                                    have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q28) rfl
                                    have q102 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ q7) q79
                                    have q103 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q99 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q100 q101 q102)
                                    have q104 := @Cash.Proof.aLeaf ℝ q5 q28 (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                    have q105 := @Cash.Proof.left0 ℝ _ q29 q27 q79 q71 q73 q104 (@Cash.Proof.aj ℝ q5 q71 q27)
                                    have q106 := @Cash.Proof.aLeaf ℝ q5 q7 (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨0, 3, 0⟩) rfl
                                    have q107 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 3, 0⟩ q7)
                                    have q108 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 3, 0⟩ q7)) q73
                                    have q109 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q106 q107) q105 q108
                                    have q111 := @Cash.Proof.aLeaf ℝ q5 q7 (⟨5, 0, 1⟩) (⟨0, 3, 0⟩) (⟨0, 1, 1⟩) rfl
                                    have q112 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q7)
                                    have q113 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q111 q112) q74
                                    have q118 := fun (q1 : (¬4 * 2 ^ j + 1 ≤ x :)) => have q61 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q60 (@Cash.Proof.negLE ℝ _ _ x q1) :); have q63 := (fun
                                      (q18 : Cash.Proof.Holds Cash.Proof.Kind.eq q19) => have q42 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q18 q32) (Cash.Proof.mulL _ _ _ _ _ _ q35 q40 q41) :);
                                      have q62 := (Cash.Proof.hadd _ _ _ _ _ q42 q61 (@Cash.Proof.both ℝ _ _ _ q19 _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ q10 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q8
                                      (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.both ℝ _ q38 q39 q29 q27 _ _ _ q54 (@Cash.Proof.cLeaf ℝ _ q23 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
                                      (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q62 :) :); have q110 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q61 q103 q109 :); have q116 := (fun
                                      (q64 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q10)) => have q75 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q64 q67)
                                      (Cash.Proof.mulR _ _ _ _ _ _ q69 q72 q74) :); have q82 := (Cash.Proof.heqMul _ _ _ q75 (Cash.Proof.mulL _ _ _ _ _ _ q77 q80 q81) :); have q90 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q84
                                      (Cash.Proof.heqMul _ _ _ q64 q87) (Cash.Proof.right0 _ _ _ _ _ q88 q89) :); have q114 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q90 q110 q113 :);
                                      have q115 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q82 q114 (@Cash.Proof.both ℝ _ _ _ _ q73 _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                      (@Cash.Proof.cLeaf ℝ _ q7 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.both ℝ _ q79 q39 q71 q27 _ _ _ (@Cash.Proof.cLeaf ℝ _ q28 _ _ (@Eq.refl Bool true))
                                      (@Cash.Proof.cLeaf ℝ _ q23 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q115 :) :);
                                      (Or.elim (Or.imp q13 q17 (@k_cases _ _ qi2)) q63 q116 :)
                                    exact Classical.byContradiction q118)
  have hhi : x ≤ 10 * bill j := by (set_option backward.isDefEq.respectTransparency false in
                                    rename_i qi1 qi2 _
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                    let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                    let q6 : ℝ := Cash.Proof.pre (Nat.cast (k K)) 1 Cash.Proof.eps
                                    have q7 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast (k K))) q7
                                    let q9 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                    have q10 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q9
                                    have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 1) q8 q10
                                    have q12 := fun (q3 : k K = 1) => have q5 := (@Cash.Proof.sendCmp ℝ q4 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.eq (k K) 1 q3 :); (Cash.Proof.certify _ _ _ _ q11 q5 :)
                                    have q16 := fun (q13 : k K = 2) => have q14 := (@Cash.Proof.sendCmp ℝ q4 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.eq (k K) 2 q13 :);
                                      (Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q9 _ (@Cash.Proof.normNat ℝ _ 2) q8 (@Cash.Proof.aj ℝ _ _ q9)) q14 :)
                                    let q18 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q9
                                    have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                    have q20 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
                                    have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    let q22 : ℝ := 2 ^ j
                                    let q23 := Cash.Proof.pre q22 1 Cash.Proof.eps
                                    have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 8⟩) (⟨0, 4, 8⟩) (@Cash.Proof.epsL ℝ q4 q23) rfl
                                    have q25 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q6)
                                    have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 8⟩) (⟨4, 0, 8⟩) q25 rfl
                                    let q27 := Cash.Proof.leaf ⟨0, 4, 8⟩ q23
                                    let q28 := Cash.Proof.pre q22 1 q6
                                    let q29 := Cash.Proof.leaf ⟨4, 0, 8⟩ q28
                                    have q30 := Cash.Proof.mulL _ _ _ _ _ _ q24 q26 (@Cash.Proof.ajs ℝ q4 q27 q29)
                                    let q31 := Cash.Proof.node q29 q27
                                    have q32 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q19 q20 q10) q30 (@Cash.Proof.aj ℝ q4 q18 q31)
                                    have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                    have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
                                    have q35 := Cash.Proof.mulL _ _ _ _ _ _ q33 q34 (@Cash.Proof.aj ℝ _ _ _)
                                    have q36 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 8⟩) (⟨0, 1, 0⟩) (⟨0, 4, 8⟩) (@Cash.Proof.epsR ℝ q4 q28) (@Eq.refl Bool true)
                                    have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 8⟩) (⟨0, 1, 0⟩) (⟨4, 0, 8⟩) (@Cash.Proof.epsR ℝ q4 q23) rfl
                                    let q38 := Cash.Proof.leaf ⟨0, 4, 8⟩ q28
                                    let q39 := Cash.Proof.leaf ⟨4, 0, 8⟩ q23
                                    have q40 := Cash.Proof.mulL _ _ _ _ _ _ q36 q37 (@Cash.Proof.aj ℝ q4 q38 q39)
                                    have q41 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)) (Cash.Proof.node q38 q39)
                                    have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 8⟩) (⟨5, 0, 8⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                    have q44 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 8⟩) rfl) q43
                                    have q45 := @Cash.Proof.cLeaf ℝ q4 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q46 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q22) q45
                                    let q47 := Cash.Proof.pre (bill j) 1 Cash.Proof.eps
                                    have q48 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q47) (Cash.Proof.leaf ⟨0, 1, 0⟩ q23)
                                    have q49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (bill j)) q46 q48
                                    have q50 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q49 (le_bill j)
                                    have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 8⟩) (⟨0, 10, 8⟩) (@Cash.Proof.epsR ℝ q4 q23) rfl
                                    have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 8⟩) (⟨10, 0, 8⟩) (@Cash.Proof.epsR ℝ q4 q47) rfl
                                    have q53 := Cash.Proof.mulL _ _ _ _ _ _ q51 q52 (@Cash.Proof.aj ℝ _ _ _)
                                    have q54 := Cash.Proof.hmul _ _ _ _ _ q50 (@Cash.Proof.hpos ℝ q4 (⟨10, 0, 8⟩) rfl) q53
                                    have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 8⟩) (⟨10, 0, 8⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                    have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 8⟩) (⟨0, 10, 8⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
                                    have q57 := Cash.Proof.mulL _ _ _ _ _ _ q55 q56 (@Cash.Proof.aj ℝ _ _ _)
                                    let q58 := Cash.Proof.leaf ⟨0, 10, 8⟩ q23
                                    let q59 := Cash.Proof.leaf ⟨0, 10, 8⟩ q6
                                    let q60 := Cash.Proof.node (Cash.Proof.leaf ⟨10, 0, 8⟩ Cash.Proof.eps) q59
                                    have q61 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q60 q58) (Cash.Proof.leaf ⟨10, 0, 8⟩ q47)
                                    have q62 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q58 q60) q61
                                    have q64 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨5, 0, 8⟩) (⟨10, 0, 8⟩) (⟨5, 0, 2⟩) rfl
                                    have q65 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨5, 0, 2⟩ Cash.Proof.eps) q59
                                    let q66 := Cash.Proof.node (Cash.Proof.leaf ⟨5, 0, 2⟩ Cash.Proof.eps) q59
                                    have q67 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨10, 0, 8⟩ Cash.Proof.eps) q59 (Cash.Proof.leaf ⟨5, 0, 8⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨5, 0, 2⟩ Cash.Proof.eps) q66 q64 q65
                                    have q68 := Cash.Proof.right0 _ _ _ _ _ q67 (@Cash.Proof.aj ℝ q4 q66 q58)
                                    have q69 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q66 q58) (Cash.Proof.leaf ⟨10, 0, 8⟩ q47)
                                    have q71 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q4 2)
                                    have q72 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                    have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q23) rfl
                                    have q74 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q22) (Cash.Proof.powDouble _ _ _ _ q71 q72) q73
                                    have q75 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans (@Cash.Rules.powAdd ℝ q4 2 j 2) q74) (@Cash.Proof.normOne ℝ q4) (@Cash.Proof.ajs ℝ _ _ _)
                                    have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q6) rfl
                                    have q77 := Cash.Proof.preL q22 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q6)
                                    have q78 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q77 rfl
                                    have q79 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨4, 0, 0⟩ q28)
                                    have q80 := Cash.Proof.normMul _ _ _ _ _ q75 (@Cash.Proof.normAtom ℝ q4 (Nat.cast (k K))) (Cash.Proof.mulL _ _ _ _ _ _ q76 q78 q79)
                                    have q81 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q47) rfl
                                    have q82 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 10) (@Cash.Proof.normAtom ℝ q4 (bill j)) q81
                                    have q83 := @Cash.Proof.cLeaf ℝ q4 q47 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                    have q84 := Cash.Proof.normSub _ _ _ _ _ q80 (Cash.Proof.normNeg _ _ _ q82 q83) (@Cash.Proof.aj ℝ _ _ _)
                                    have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 8⟩) (⟨0, 10, 8⟩) (@Cash.Proof.epsR ℝ q4 q47) rfl
                                    have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 8⟩) (⟨1, 0, 8⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
                                    have q88 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 8⟩) (⟨4, 0, 8⟩) (@Cash.Proof.epsR ℝ q4 q28) rfl
                                    have q89 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 8⟩ q6) q29
                                    have q90 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 8⟩ q6) q29) (Cash.Proof.leaf ⟨0, 10, 8⟩ q47)
                                    have q91 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q87 q88 q89) q86 q90
                                    have q93 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q94 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q4) q93
                                    have q95 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q22) q94 (@Cash.Proof.ajs ℝ _ _ _)
                                    have q96 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q95 hj
                                    have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 2⟩) (⟨0, 2, 2⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                    have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 2⟩) (⟨2, 0, 2⟩) (@Cash.Proof.epsR ℝ q4 q23) rfl
                                    have q99 := Cash.Proof.mulL _ _ _ _ _ _ q97 q98 (@Cash.Proof.aj ℝ _ _ _)
                                    have q100 := Cash.Proof.hmul _ _ _ _ _ q96 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 2⟩) rfl) q99
                                    have q102 := @Cash.Proof.cLeaf ℝ q4 q47 (⟨10, 0, 8⟩) (⟨0, 10, 8⟩) rfl
                                    have q103 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨5, 0, 2⟩) (⟨0, 2, 2⟩) (⟨1, 0, 0⟩) rfl
                                    have q104 := @Cash.Proof.aLeaf ℝ q4 q6 (⟨0, 10, 8⟩) (⟨1, 0, 8⟩) (⟨0, 1, 0⟩) rfl
                                    have q105 := @Cash.Proof.aLeaf ℝ q4 q23 (⟨0, 10, 8⟩) (⟨2, 0, 2⟩) (⟨0, 4, 8⟩) rfl
                                    have q106 := @Cash.Proof.right1 ℝ _ q29 (Cash.Proof.leaf ⟨2, 0, 2⟩ q23) q58 q27 q31 q105 (@Cash.Proof.aj ℝ q4 q29 q27)
                                    have q107 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q103 q104 q10) q106 (@Cash.Proof.aj ℝ q4 q18 q31)
                                    have q108 := Cash.Proof.both _ _ _ _ _ _ _ q107 q102 (@Cash.Proof.azr ℝ q4 (Cash.Proof.node q18 q31))
                                    have q113 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                    have q114 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
                                    have q115 := Cash.Proof.mulL _ _ _ _ _ _ q113 q114 (@Cash.Proof.aj ℝ _ _ _)
                                    have q116 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
                                    have q117 := Cash.Proof.mulL _ _ _ _ _ _ q19 q116 (@Cash.Proof.aj ℝ _ _ _)
                                    have q118 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 8⟩) (⟨2, 0, 8⟩) q25 rfl
                                    let q119 := Cash.Proof.leaf ⟨2, 0, 8⟩ q28
                                    have q120 := Cash.Proof.mulL _ _ _ _ _ _ q24 q118 (@Cash.Proof.ajs ℝ q4 q27 q119)
                                    let q121 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q6)
                                    let q122 := Cash.Proof.node q119 q27
                                    have q123 := Cash.Proof.mulR _ _ _ _ _ _ q117 q120 (@Cash.Proof.aj ℝ q4 q121 q122)
                                    have q125 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
                                    have q126 := Cash.Proof.mulL _ _ _ _ _ _ q33 q125 (@Cash.Proof.aj ℝ _ _ _)
                                    have q127 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 8⟩) (⟨0, 1, 0⟩) (⟨0, 2, 8⟩) (@Cash.Proof.epsR ℝ q4 q28) rfl
                                    let q128 := Cash.Proof.leaf ⟨0, 2, 8⟩ q28
                                    have q129 := Cash.Proof.mulL _ _ _ _ _ _ q127 q37 (@Cash.Proof.aj ℝ q4 q128 q39)
                                    have q130 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q6)) (Cash.Proof.node q128 q39)
                                    have q132 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 8⟩) (⟨0, 5, 8⟩) (@Cash.Proof.epsR ℝ q4 q23) rfl
                                    have q133 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 8⟩) (⟨5, 0, 8⟩) (@Cash.Proof.epsR ℝ q4 q47) rfl
                                    have q134 := Cash.Proof.mulL _ _ _ _ _ _ q132 q133 (@Cash.Proof.aj ℝ _ _ _)
                                    have q135 := Cash.Proof.hmul _ _ _ _ _ q50 (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 8⟩) rfl) q134
                                    have q136 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨5, 0, 8⟩) (⟨10, 0, 8⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                    have q137 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 8⟩) (⟨0, 5, 8⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
                                    have q138 := Cash.Proof.mulL _ _ _ _ _ _ q136 q137 (@Cash.Proof.aj ℝ _ _ _)
                                    let q139 := Cash.Proof.leaf ⟨0, 5, 8⟩ q23
                                    let q140 := Cash.Proof.node (Cash.Proof.leaf ⟨10, 0, 8⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 5, 8⟩ q6)
                                    have q141 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q140 q139) (Cash.Proof.leaf ⟨5, 0, 8⟩ q47)
                                    have q142 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q139 q140) q141
                                    have q144 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 17⟩) (⟨0, 5, 8⟩) (@Cash.Proof.epsR ℝ q4 q47) rfl
                                    have q145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 17⟩) (⟨1, 0, 17⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
                                    have q146 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 17⟩) (⟨2, 0, 8⟩) (@Cash.Proof.epsR ℝ q4 q28) rfl
                                    let q147 := Cash.Proof.leaf ⟨1, 0, 17⟩ q6
                                    have q148 := Cash.Proof.mulL _ _ _ _ _ _ q145 q146 (@Cash.Proof.aj ℝ q4 q147 q119)
                                    have q149 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q147 q119) (Cash.Proof.leaf ⟨0, 5, 8⟩ q47)
                                    have q151 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 8⟩) (⟨0, 1, 8⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                    have q152 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 8⟩) (⟨1, 0, 8⟩) (@Cash.Proof.epsR ℝ q4 q23) rfl
                                    have q153 := Cash.Proof.mulL _ _ _ _ _ _ q151 q152 (@Cash.Proof.aj ℝ _ _ _)
                                    have q154 := Cash.Proof.hmul _ _ _ _ _ q96 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 8⟩) rfl) q153
                                    have q155 := @Cash.Proof.ajs ℝ q4 q147 (Cash.Proof.leaf ⟨0, 1, 8⟩ Cash.Proof.eps)
                                    let q156 := Cash.Proof.leaf ⟨1, 0, 8⟩ q23
                                    let q157 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 8⟩ Cash.Proof.eps) q147
                                    let q158 := Cash.Proof.node q119 q156
                                    have q159 := Cash.Proof.both _ _ _ _ _ _ _ q155 (@Cash.Proof.aj ℝ q4 q119 q156) (@Cash.Proof.aj ℝ q4 q157 q158)
                                    have q160 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q157 q158) (Cash.Proof.leaf ⟨0, 5, 8⟩ q47)
                                    have q162 := @Cash.Proof.cLeaf ℝ q4 q47 (⟨5, 0, 8⟩) (⟨0, 5, 8⟩) rfl
                                    have q163 := @Cash.Proof.aLeaf ℝ q4 q23 (⟨0, 5, 8⟩) (⟨1, 0, 8⟩) (⟨0, 4, 8⟩) rfl
                                    have q164 := @Cash.Proof.right1 ℝ _ q119 q156 q139 q27 q122 q163 (@Cash.Proof.aj ℝ q4 q119 q27)
                                    have q165 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨10, 0, 8⟩) (⟨0, 1, 8⟩) (⟨1, 0, 0⟩) rfl
                                    have q166 := @Cash.Proof.aLeaf ℝ q4 q6 (⟨0, 5, 8⟩) (⟨1, 0, 17⟩) (⟨0, 1, 1⟩) rfl
                                    have q167 := Cash.Proof.both _ _ _ _ _ _ _ q165 q166 (@Cash.Proof.aj ℝ _ _ _)
                                    have q168 := Cash.Proof.both _ _ _ _ _ _ _ q167 q164 (@Cash.Proof.aj ℝ q4 q121 q122)
                                    have q169 := Cash.Proof.both _ _ _ _ _ _ _ q168 q162 (@Cash.Proof.azr ℝ q4 (Cash.Proof.node q121 q122))
                                    have q174 := fun (q1 : ¬x ≤ 10 * bill j) => have q85 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q84 (Cash.Proof.negLE _ _ _ q1) :); have q92 := (Cash.Proof.hmul _ _ _ _ _ q85 (@Cash.Proof.hpos ℝ q4
                                      (⟨1, 0, 8⟩) rfl) q91 :); have q101 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q92 q100 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ q29 _ _ _ _ _
                                      (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ q29 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q111 := (fun (q17 : Cash.Proof.Holds Cash.Proof.Kind.eq q18) =>
                                      have q42 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q17 q32) (Cash.Proof.mulL _ _ _ _ _ _ q35 q40 q41) :); have q63 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q54
                                      (Cash.Proof.heqMul _ _ _ q17 q57) q62 :); have q70 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q44 q63 (Cash.Proof.right0 _ _ _ _ _ q68 q69) :);
                                      have q109 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q70 q101 q108 :); have q110 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q42 q109 (@Cash.Proof.both ℝ _ _ _ q18 q31 _ _ _
                                      (@Cash.Proof.both ℝ _ _ _ _ q9 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q7 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.both ℝ _ q38 q39 q29 q27 _ _ _ (@Cash.Proof.cLeaf ℝ _ q28 _ _
                                      (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q23 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q110 :) :);
                                      have q150 := (Cash.Proof.hmul _ _ _ _ _ q85 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 17⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q148 q144 q149) :);
                                      have q161 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q150 q154 (Cash.Proof.left0 _ _ _ _ _ q159 q160) :); have q172 := (fun (q112 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                      (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q9)) => have q124 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q112 q115) q123 :); have q131 := (Cash.Proof.heqMul _ _ _ q124
                                      (Cash.Proof.mulL _ _ _ _ _ _ q126 q129 q130) :); have q143 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q135 (Cash.Proof.heqMul _ _ _ q112 q138) q142 :);
                                      have q170 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q143 q161 q169 :); have q171 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q131 q170 (@Cash.Proof.both ℝ _ _ _ q121 q122 _ _ _
                                      (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q6 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _))
                                      (@Cash.Proof.both ℝ _ q128 q39 q119 q27 _ _ _ (@Cash.Proof.cLeaf ℝ _ q28 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q23 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _))
                                      (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q171 :) :); (Or.elim (Or.imp q12 q16 (@k_cases _ _ qi2)) q111 q172 :)
                                    exact Classical.byContradiction q174)
  refine ⟨x,hlo,?_⟩
  rw [moment_real K (by (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1 qi2 _
                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                         have q8 := fun (q1 : ¬1 < x) => have q3 : ((((2 ^ (j + 2) + 1) * Nat.cast (k K) : ℝ) :) : ℝ) ≤ 1 := ((by have h := (not_lt.mp q1); push_cast at h; linarith) :); have q4 : (1 : ℝ) ≤ ((2 ^ j : ℝ) :) := (hj :);
                           have q6 : (((4 * 2 ^ j + 1 : ℝ) :) : ℝ) ≤ (((2 ^ (j + 2) + 1) * Nat.cast (k K) : ℝ) :) := ((by have h := hlo; push_cast at h; linarith) :); (lt_irrefl _ (by linear_combination q3 + 4 * q4 + q6 : (0 : ℝ) < 0) :)
                         exact Classical.byContradiction q8)), infFactor,
    show x / k K = 2^(j+2)+1 from mul_div_cancel_right₀ _ (k_pos K).ne']
  have hp : 0 < Gamma (((2 : ℝ)^(j+2)) + 1) := Gamma_pos_of_pos (by positivity)
  calc
    _ ≤ exp (|C K| * (10 * bill j)) * exp (8 * bill j)^copies K *
        exp (|(logits K 2).re| * bill j) := by
      gcongr
      · (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1 qi2 _
         have q2 := @Cash.Rules.abs_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (C K)
         have q6 := fun (q1 : ¬C K ≤ |C K|) => have q3 : ((C K) : ℝ) ≤ (|C K|) := ((And.left (And.right q2)) :); have q4 : ((|C K|) : ℝ) < (C K) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 + q4 : (0 : ℝ) < 0) :)
         exact Classical.byContradiction q6)
      · (set_option backward.isDefEq.respectTransparency false in
         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
         have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
         have q7 := fun (q1 : (¬Gamma (2 ^ (j + 2) + 1) / 2 ≤ rexp (8 * bill j) :)) => have q4 : ((rexp (8 * bill j)) : ℝ) < (Gamma (2 ^ (j + 2) + 1) / 2 :) := ((not_le.mp q1) :);
           have q5 : ((Gamma (2 ^ (j + 2) + 1) :) : ℝ) ≤ (rexp (8 * bill j)) := ((fac j) :); (lt_irrefl _ (by linear_combination hp + 2 * q4 + 2 * q5 : (0 : ℝ) < 0) :)
         exact Classical.byContradiction q7)
      · have h := logits_anti K (by norm_num) (show 2 ≤ x by (set_option backward.isDefEq.respectTransparency false in
                                                              rename_i qi1 qi2 _
                                                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                              have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                              have q8 := fun (q1 : ¬2 ≤ x) => have q3 : ((((2 ^ (j + 2) + 1) * Nat.cast (k K) : ℝ) :) : ℝ) < 2 := ((by have h := (not_le.mp q1); push_cast at h; linarith) :);
                                                                have q4 : (1 : ℝ) ≤ ((2 ^ j : ℝ) :) := (hj :);
                                                                have q6 : (((4 * 2 ^ j + 1 : ℝ) :) : ℝ) ≤ (((2 ^ (j + 2) + 1) * Nat.cast (k K) : ℝ) :) := ((by have h := hlo; push_cast at h; linarith) :);
                                                                (lt_irrefl _ (by linear_combination q3 + 4 * q4 + q6 : (0 : ℝ) < 0) :)
                                                              exact Classical.byContradiction q8))
        norm_num at h
        (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1 _ _
         let q2 := (logits K (Complex.ofReal x)).re
         have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
         let q4 := (logits K 2).re
         let q5 := |q4|
         let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
         let q8 := Cash.Proof.pre q5 1 Cash.Proof.eps
         have q9 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q9
         let q11 := Cash.Proof.pre (logits K 2).re 1 Cash.Proof.eps
         let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
         let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
         have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 ((logits K 2).re)) q10 (@Cash.Proof.ajs ℝ q7 q12 q13)
         have q16 := fun (q6 : |q4| = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q14 q6
         have q18 := @Cash.Proof.cLeaf ℝ q7 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
         have q20 := @Cash.Proof.normNeg ℝ _ ((logits K 2).re) q12 q19 (@Cash.Proof.normAtom ℝ q7 ((logits K 2).re)) q18
         have q21 := Cash.Proof.normSub _ _ _ _ _ q20 q10 (@Cash.Proof.ajs ℝ q7 q19 q13)
         have q23 := fun (q17 : |q4| = -q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q21 q17
         have q24 := And.right (And.right (@Cash.Rules.abs_rule ℝ q7 q4))
         let q26 := Cash.Proof.node q13 q19
         have q27 := And.left (And.right (@Cash.Rules.abs_rule ℝ q7 q4))
         have q28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ q19 _ (@Cash.Proof.normAtom ℝ q7 q5) q20 (@Cash.Proof.aj ℝ _ _ q19)) q27
         let q29 := Cash.Proof.pre (bill j) 1 Cash.Proof.eps
         have q30 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q29)
         have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
         have q32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) (@Cash.Proof.normAtom ℝ q7 (bill j)) q31
         let q33 := Cash.Proof.pre q5 1 q29
         have q34 := @Cash.Proof.cLeaf ℝ q7 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) (Cash.Proof.normNeg _ _ _ q32 q34) (@Cash.Proof.aj ℝ _ _ _)
         have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q33) (@Eq.refl Bool true)
         let q38 := Cash.Proof.pre q2 1 Cash.Proof.eps
         have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q38) (@Eq.refl Bool true)
         let q40 := Cash.Proof.leaf ⟨2, 0, 0⟩ q38
         have q41 := @Cash.Proof.aj ℝ q7 q40 (Cash.Proof.leaf ⟨0, 2, 0⟩ q33)
         have q43 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
           (And.left (@Cash.Rules.abs_rule ℝ q7 q4))
         have q44 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q45 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q7) q44
         have q46 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
         have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (bill j)) q45 q46
         have q48 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q47 (one_le_bill j)
         have q49 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q29)
         have q50 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl) q48 (Cash.Proof.right0 _ _ _ _ _ q44 q49)
         have q51 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q43 q50 q31
         have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q33) rfl
         let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
         have q54 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.ge Cash.Proof.Kind.gt q53 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q33) q51 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q52
         have q55 := @Cash.Proof.cLeaf ℝ q7 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q56 := @Cash.Proof.normNeg ℝ _ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q38) (Cash.Proof.leaf ⟨0, 1, 0⟩ q38) (@Cash.Proof.normAtom ℝ q7 q2) q55
         have q57 := @Cash.Proof.ajs ℝ q7 q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q38)
         have q58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 ((logits K 2).re)) q56 q57
         have q59 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q58 h
         have q60 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q38) rfl
         have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q11) (@Eq.refl Bool true)
         have q62 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 2, 0⟩ q38) (Cash.Proof.leaf ⟨2, 0, 0⟩ q11)
         have q63 := Cash.Proof.hmul _ _ _ _ _ q59 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q60 q61 q62)
         have q64 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q54 q63 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
         have q66 := @Cash.Proof.aLeaf ℝ q7 q11 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
         let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
         have q68 := Cash.Proof.left1 _ _ _ _ _ q66 (@Cash.Proof.aj ℝ q7 q67 q12)
         have q70 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q71 := @Cash.Proof.cLeaf ℝ q7 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q72 := Cash.Proof.both _ _ _ _ _ _ _ q70 q71 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
         have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q8) (@Eq.refl Bool true)
         have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q11) rfl
         have q78 := @Cash.Proof.mulL ℝ _ q13 q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q67 q19 (Cash.Proof.node q67 q19) q76 q77 (@Cash.Proof.aj ℝ q7 q67 q19)
         have q79 := Cash.Proof.preR (bill j) _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q11)
         have q80 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q79 (@Eq.refl Bool true)
         let q81 := Cash.Proof.pre (bill j) 1 q11
         have q82 := @Cash.Proof.ajs ℝ q7 q53 (Cash.Proof.leaf ⟨0, 1, 0⟩ q81)
         have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
         have q85 := @Cash.Proof.mulL ℝ _ q67 q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q13 q19 q26 q84 q77 (@Cash.Proof.aj ℝ q7 q13 q19)
         have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 rfl
         let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q81
         have q88 := Cash.Proof.mulL _ _ _ _ _ _ q31 q86 (@Cash.Proof.ajs ℝ q7 q53 q87)
         have q89 := @Cash.Proof.ajs ℝ q7 q26 (Cash.Proof.node q87 q53)
         have q91 := @Cash.Proof.aLeaf ℝ q7 q33 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
         let q92 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
         have q93 := Cash.Proof.left1 _ _ _ _ _ q91 (@Cash.Proof.aj ℝ q7 q87 q92)
         let q94 := Cash.Proof.node q87 q92
         have q95 := Cash.Proof.left0 _ _ _ _ _ q93 (@Cash.Proof.aj ℝ q7 q94 q26)
         have q96 := @Cash.Proof.aj ℝ q7 q40 (Cash.Proof.node q94 q26)
         have q98 := @Cash.Proof.cLeaf ℝ q7 q38 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
         let q99 := Cash.Proof.node q13 q12
         have q100 := @Cash.Proof.left1 ℝ _ q13 q19 (Cash.Proof.leaf ⟨2, 0, 0⟩ q11) q12 q99 q66 (@Cash.Proof.aj ℝ q7 q13 q12)
         have q101 := Cash.Proof.left1 _ _ _ _ _ q100 (@Cash.Proof.aj ℝ q7 q94 q99)
         have q102 := Cash.Proof.both _ _ _ _ _ _ _ q98 q101 (@Cash.Proof.azl ℝ q7 (Cash.Proof.node q94 q99))
         have q106 := fun (q1 : ¬q2 ≤ q5 * bill j) => have q36 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q35 (@Cash.Proof.negLE ℝ _ q2 _ q1) :); have q42 := (Cash.Proof.hmul _ _ _ _ _ q36 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl)
           (Cash.Proof.mulL _ _ _ _ _ _ q39 q37 q41) :); have q65 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q42 q64 (@Cash.Proof.both ℝ _ q40 _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q38 _ _ (@Eq.refl Bool true))
           (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q33 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) :); have q69 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q28 q65 q68 :); have q74 := (fun
           (q25 : Cash.Proof.Holds Cash.Proof.Kind.eq q26) => have q73 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 q69 q72 :); (Cash.Proof.hfalse q73 :) :); have q75 := (Or.resolve_right (Or.imp q16 q23 (And.right q24)) q74 :);
           have q83 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q75 q78) (Cash.Proof.mulL _ _ _ _ _ _ q31 q80 q82) :); have q90 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q69 q48 (Cash.Proof.mulR _ _ _ _ _ _ q85 q88 q89) :);
           have q97 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q90 q42 (Cash.Proof.right1 _ _ _ _ _ q95 q96) :); have q103 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q97 q63 q102 :);
           have q104 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q28 q103 (@Cash.Proof.right1 ℝ _ q94 q99 _ _ q94 (@Cash.Proof.both ℝ _ q67 q19 q13 q12 _ _ _ q9 q71 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ q94)) :);
           have q105 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q83 q104 (@Cash.Proof.both ℝ _ _ q53 q87 q92 _ _ _ (@Cash.Proof.cLeaf ℝ _ q81 _ _ (@Eq.refl Bool true)) q34 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :);
           (Cash.Proof.hfalse q105 :)
         exact Classical.byContradiction q106)
    _ ≤ _ := by rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]; (set_option backward.isDefEq.respectTransparency false in
                                                                       rename_i qi1 qi2 _
                                                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                                                       have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                       have q7 := fun (q1 : ¬|C K| * (10 * bill j) + Nat.cast (copies K) * (8 * bill j) + |(logits K 2).re| * bill j ≤ (|C K| * 10 + Nat.cast
                                                                         (copies K) * 8 + |(logits K 2).re|) * bill j) =>
                                                                         have q5 : (((|C K| * 10 + Nat.cast (copies K) * 8 + |(logits K 2).re|) * bill j) : ℝ) < (|C K| * (10 * bill j) + Nat.cast
                                                                           (copies K) * (8 * bill j) + |(logits K 2).re| * bill j) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q5 : (0 : ℝ) < 0) :)
                                                                       exact Classical.byContradiction q7)

lemma growth : ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (s : ℂ), ‖s‖ ≤ 4 * 2^j →
    ‖xi K s‖ ≤ exp (C * bill j) := by
  obtain ⟨A,hA,h⟩ := moment_bound K
  have hp := pole_positive K
  refine ⟨A + 8 + (pole K + 2), by positivity, fun j s hs ↦ ?_⟩
  obtain ⟨x,hx,hm⟩ := h j
  have hj := one_le_bill j
  have hi := le_bill j
  have hs' : ‖s-1‖ ≤ ‖s‖ + 1 := by simpa using norm_sub_le s 1
  have hB := Real.add_one_le_exp (4*bill j)
  have he := core_bound K s (x := x) (by (set_option backward.isDefEq.respectTransparency false in
                                          let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                          have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          have q6 := fun (q2 : (@LT.lt ℝ _ 0 (2 ^ j) :)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                            (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q2
                                          have q8 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                          have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q8
                                          have q10 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                          have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q9 q10
                                          have q13 := fun (q7 : @LE.le ℝ _ 2 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 q7
                                          have q14 := And.left (And.right (@Cash.Rules.powFacts ℝ q3 2 j))
                                          have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                          have q17 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q16
                                          have q18 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q20 := fun (q15 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.ge (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } Cash.Proof.eps)) =>
                                            have q19 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15 q17 q18 :); (Cash.Proof.hfalse q19 :)
                                          have q21 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 x) q21
                                          have q23 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                                          have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q22 q23
                                          have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                          have q27 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre x 1 Cash.Proof.eps)
                                          have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) q27 rfl
                                          have q29 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 3⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                                          have q31 := @Cash.Proof.epsL ℝ q3 ((Cash.Proof.pre (2 ^ j) 1 Cash.Proof.eps : ℝ) :)
                                          have q32 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q31 rfl
                                          have q33 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 4) (@Cash.Proof.normAtom ℝ q3 ((2 ^ j : ℝ) :)) q32
                                          have q34 := @Cash.Proof.ajs ℝ q3 ((Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (2 ^ j) 1 Cash.Proof.eps) : ℝ) :) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                          have q35 := Cash.Proof.normAdd _ _ _ _ _ q33 (@Cash.Proof.normOne ℝ q3) q34
                                          have q36 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q37 := @Cash.Proof.cLeaf ℝ q3 ((Cash.Proof.pre (2 ^ j) 1 Cash.Proof.eps : ℝ) :) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                          have q38 := Cash.Proof.both _ _ _ _ _ _ _ q36 q37 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                          have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 x) (Cash.Proof.normNeg _ _ _ q35 q38) (@Cash.Proof.ajs ℝ _ _ _)
                                          have q40 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q39 hx
                                          have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) q27 rfl
                                          have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                          have q43 := @Cash.Proof.epsR ℝ q3 ((Cash.Proof.pre (2 ^ j) 1 Cash.Proof.eps : ℝ) :)
                                          have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) q43 rfl
                                          have q45 := Cash.Proof.mulL _ _ _ _ _ _ q42 q44 (@Cash.Proof.aj ℝ _ _ _)
                                          have q46 := @Cash.Proof.aj ℝ q3 ((Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 3⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (2 ^ j) 1 Cash.Proof.eps)) : ℝ) :) (Cash.Proof.leaf ⟨1, 0, 3⟩
                                            (Cash.Proof.pre x 1 Cash.Proof.eps))
                                          have q47 := Cash.Proof.hmul _ _ _ _ _ q40 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q45 q41 q46)
                                          have q49 := @Cash.Proof.cLeaf ℝ q3 ((Cash.Proof.pre (2 ^ j) 1 Cash.Proof.eps : ℝ) :) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q51 := fun (q1 : ¬1 < x) => have q25 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 (Cash.Proof.negLT _ _ _ q1) :); have q30 := (Cash.Proof.hmul _ _ _ _ _ q25 (@Cash.Proof.hpos ℝ q3
                                            (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q26 q28 q29) :); have q48 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q30 q47 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                            (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :);
                                            have q50 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Or.resolve_right (Or.imp q6 q13 q14) q20) q48 q49 :); (Cash.Proof.hfalse q50 :)
                                          exact Classical.byContradiction q51))
    (by (set_option backward.isDefEq.respectTransparency false in
         have q5 := fun (q1 : ¬s.re ≤ x) => have q2 : (x : ℝ) < s.re := ((not_le.mp q1) :); have q3 : (s.re : ℝ) ≤ ‖s‖ := ((Complex.re_le_norm s) :); (lt_irrefl _ (by linear_combination hs + hx + q2 + q3 : (0 : ℝ) < 0) :)
         exact Classical.byContradiction q5)) (by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @Cash.Rules.abs_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) s.re
                                                   have q7 := fun (q1 : ¬1 - s.re ≤ x) => have q3 : ((-s.re) : ℝ) ≤ (|s.re|) := ((And.left (And.right (And.right q2))) :); have q4 : ((|s.re|) : ℝ) ≤ ‖s‖ := ((Complex.abs_re_le_norm s) :);
                                                     have q5 : (x : ℝ) < (1 - s.re) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 + q4 + q5 + hx + hs : (0 : ℝ) < 0) :)
                                                   exact Classical.byContradiction q7))
  have he' : ‖xi K s - pole K‖ ≤ 2 * exp ((A+8)*bill j) := by
    calc
      _ ≤ exp (4*bill j) * exp (4*bill j) * (exp (A*bill j) + exp (A*bill j)) :=
        he.trans (by gcongr <;> (first
                                 | (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                    have q5 := fun (q1 : ¬‖s‖ ≤ rexp (4 * bill j)) => have q3 : ((rexp (4 * bill j)) : ℝ) < ‖s‖ := ((not_le.mp q1) :);
                                      (lt_irrefl _ (by linear_combination hi + (1 / 4) * q3 + (1 / 4) * hs + (1 / 4) * hB : (0 : ℝ) < 0) :)
                                    exact Classical.byContradiction q5)
                                 | (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                    have q5 := fun (q1 : ¬‖s - 1‖ ≤ rexp (4 * bill j)) => have q3 : ((rexp (4 * bill j)) : ℝ) < (‖s - 1‖) := ((not_le.mp q1) :);
                                      (lt_irrefl _ (by linear_combination hi + (1 / 4) * q3 + (1 / 4) * hs + (1 / 4) * hB + (1 / 4) * hs' : (0 : ℝ) < 0) :)
                                    exact Classical.byContradiction q5)))
      _ = _ := by rw [← two_mul, mul_left_comm _ 2, ← exp_add, ← exp_add]; ring_nf
  have h1 : 1 ≤ exp ((A+8)*bill j) := Real.one_le_exp_iff.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                                                   have q5 := fun (q1 : ¬0 ≤ (A + 8) * bill j) => have q3 : (((A + 8) * bill j) : ℝ) < 0 := ((not_le.mp q1) :);
                                                                     (lt_irrefl _ (by linear_combination (mul_pos (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (mul_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 8)) (sub_nonneg.mpr hA)))
                                                                                        (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (sub_nonneg.mpr hj))) + (1 / 8) * q3 : (0 : ℝ) < 0) :)
                                                                   exact Classical.byContradiction q5))
  have h2 : pole K + 2 ≤ exp ((pole K + 2) * bill j) := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q6 := fun (q1 : ¬pole K + 2 ≤ rexp ((pole K + 2) * bill j)) => have q3 : (((pole K + 2) * bill j + 1) : ℝ) ≤ (rexp ((pole K + 2) * bill j)) := ((add_one_le_exp ((pole K + 2) * bill j)) :);
       have q4 : ((rexp ((pole K + 2) * bill j)) : ℝ) < (pole K + 2) := ((not_le.mp q1) :);
       (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (add_pos (by norm_num : (0 : ℝ) < 1) (mul_pos (by norm_num : (0 : ℝ) < (1 / 2)) (sub_pos.mpr hp)))) (sub_nonneg.mpr hj)) + (1 / 2) * q3 + (1 / 2) * q4 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q6)
  have ht := norm_add_le (xi K s - pole K) (pole K)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg hp.le] at ht
  rw [add_mul, exp_add]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q11 := fun (q1 : ¬‖xi K s‖ ≤ rexp ((A + 8) * bill j) * rexp ((pole K + 2) * bill j)) => have q4 : ((rexp ((A + 8) * bill j) * rexp ((pole K + 2) * bill j)) : ℝ) < (‖xi K s‖) := ((not_le.mp q1) :);
     have q5 : ((‖xi K s‖) : ℝ) ≤ (‖xi K s - Complex.ofReal (pole K)‖ + pole K) := (ht :); have q6 : ((‖xi K s - Complex.ofReal (pole K)‖) : ℝ) ≤ (2 * rexp ((A + 8) * bill j)) := (he' :);
     have q7 : ((rexp ((A + 8) * bill j) * rexp ((pole K + 2) * bill j)) : ℝ) < (‖xi K s‖) := ((not_le.mp q1) :); have q8 : ((‖xi K s‖) : ℝ) ≤ (‖xi K s - Complex.ofReal (pole K)‖ + pole K) := (ht :);
     have q9 : ((‖xi K s - Complex.ofReal (pole K)‖) : ℝ) ≤ (2 * rexp ((A + 8) * bill j)) := (he' :);
     (lt_irrefl _ (by linear_combination (mul_pos (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0 : ℝ) < (1 / 2)) (sub_pos.mpr q4)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 2)) (sub_nonneg.mpr h2)))
                        (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 2)) (sub_nonneg.mpr q5)) (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 2)) (sub_nonneg.mpr q6)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 2)) (mul_nonneg
                        (sub_nonneg.mpr h1) (le_of_lt (add_pos (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)) (sub_nonneg.mpr h2)) (sub_pos.mpr hp)))))))) (sub_pos.mpr hp)) + q7 + (mul_nonneg
                        (le_of_lt (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (sub_nonneg.mpr h1))) (sub_nonneg.mpr h2)) + q8 + q9 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q11)

end OAI.NumberTheory.RankCircuits.Zeta
