-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Shares

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Real

namespace Token

variable {t : ℝ} {k : ℕ}

set_option maxHeartbeats 4000000 in
/-- A small net in log center space. -/
lemma centers (ht : 32 ≤ t) (hk : 1 ≤ k) :
    ∃ s : Finset ℝ, s.card ≤ exp (20*(t + log k)) ∧
      (∀ a ∈ s, Center k a) ∧
      ∀ a, Center k a → ∃ a' ∈ s, |a' - a| ≤ 0.001 * radius t k := by
  classical
  let d := 0.001 * radius t k
  let h := (2 + 10^5/k : ℝ)
  let b (i : ℕ) := log k - h + i*d
  have d0 : 0 < d := by (set_option backward.isDefEq.respectTransparency false in
                         have q5 := fun (q1 : ¬0 < d) => have q2 : ((0.001 * radius t k) : ℝ) ≤ 0 := ((by exact_mod_cast (not_lt.mp q1)) :); have q3 : (0 : ℝ) < (radius t k) := ((radius_pos t hk) :);
                           (lt_irrefl _ (by linear_combination q2 + (1 / 1000) * q3 : (0 : ℝ) < 0) :)
                         exact Classical.byContradiction q5)
  have h0 : 0 < h := by (set_option backward.isDefEq.respectTransparency false in
                         let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                         have q5 := fun (q2 : @LE.le ℝ _ 0 ((Nat.cast k)⁻¹)) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                           (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q2
                         let q7 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
                         have q8 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast k)) q8
                         have q10 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                         have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q9 q10
                         have q13 := fun (q6 : @LT.lt ℝ _ (Nat.cast k) 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 q6
                         have q14 := And.left (@Cash.Rules.inv_rule ℝ q3 (Nat.cast k))
                         have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                         have q17 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
                         have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast k)) q16 q17
                         have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 (@Cash.Rules.natNonneg ℝ q3 k)
                         have q20 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q22 := fun (q15 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q15 q19 q20)
                         have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 49999⟩) (⟨1, 0, 49999⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                         have q24 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 49999⟩) rfl) q23
                         have q25 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                         have q26 := @Cash.Rules.div_rule ℝ q3 ((10 ^ 5 : ℝ) :) (Nat.cast k)
                         have q27 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q3 10)
                         have q28 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                         have q29 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                         have q30 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q27 q28) q29
                         have q31 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                         have q32 := Cash.Proof.powSucc _ _ _ _ _ q30 (@Cash.Proof.normNat ℝ q3 10) q31
                         have q33 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (Nat.cast k)⁻¹ 1 Cash.Proof.eps)
                         have q34 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) q33 rfl
                         have q35 := Cash.Proof.normMul _ _ _ _ _ q32 (@Cash.Proof.normAtom ℝ q3 ((Nat.cast k)⁻¹)) q34
                         have q36 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (Eq.trans q26 q35) (@Cash.Proof.aj ℝ _ _ _)
                         have q37 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                         have q38 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast k)⁻¹ 1 Cash.Proof.eps) (⟨100000, 0, 0⟩) (⟨0, 100000, 0⟩) rfl
                         have q39 := Cash.Proof.both _ _ _ _ _ _ _ q37 q38 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                         have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q36 q39) (@Cash.Proof.azl ℝ _ _)
                         have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 99999⟩) (⟨0, 1, 49999⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                         have q43 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Nat.cast k)⁻¹ 1 Cash.Proof.eps)
                         have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000, 0⟩) (⟨1, 0, 99999⟩) (⟨0, 1, 0⟩) q43 rfl
                         have q45 := Cash.Proof.mulL _ _ _ _ _ _ q42 q44 (@Cash.Proof.aj ℝ _ _ _)
                         have q48 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast k)⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q50 := fun (q1 : ¬0 < h) => have q41 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q40 (Cash.Proof.negLT _ _ _ q1) :); have q46 := (Cash.Proof.hmul _ _ _ _ _ q41 (@Cash.Proof.hpos ℝ q3
                           (⟨1, 0, 99999⟩) rfl) q45 :); have q47 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q24 q46 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :);
                           have q49 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_right (Or.imp q5 q13 q14) q22) q47 q48 :); (Cash.Proof.hfalse q49 :)
                         exact Classical.byContradiction q50)
  refine ⟨(Finset.range (⌊2*h/d⌋₊ + 1)).image b, ?_, ?_, ?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    rw [Finset.card_range]
    have : h ≤ 10^6 := by (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                           let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                           have q4 := @Cash.Proof.sendCmp ℝ q3 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 1 k hk
                           have q5 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 1) q5
                           let q7 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
                           have q8 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                           have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast k)) q6 q8
                           have q10 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
                           have q11 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q9 q4) (Cash.Proof.right0 _ _ _ _ _ q5 q10)
                           have q12 := @Cash.Rules.div_rule ℝ q3 ((10 ^ 5 : ℝ) :) (Nat.cast k)
                           have q13 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q3 10)
                           have q14 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q15 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q16 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q13 q14) q15
                           have q17 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q18 := Cash.Proof.powSucc _ _ _ _ _ q16 (@Cash.Proof.normNat ℝ q3 10) q17
                           have q19 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (Nat.cast k)⁻¹ 1 Cash.Proof.eps)
                           have q20 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) q19 rfl
                           have q21 := Cash.Proof.normMul _ _ _ _ _ q18 (@Cash.Proof.normAtom ℝ q3 ((Nat.cast k)⁻¹)) q20
                           have q22 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (Eq.trans q12 q21) (@Cash.Proof.aj ℝ _ _ _)
                           have q23 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q24 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q13 q14) (@Cash.Proof.normNat ℝ q3 10) q23
                           have q25 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q26 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                           have q27 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q24 q25) q26
                           have q28 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 999998, 0⟩) rfl
                           have q29 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 999998, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨100000, 0, 0⟩ (Cash.Proof.pre (Nat.cast k)⁻¹ 1 Cash.Proof.eps))
                           have q30 := Cash.Proof.normSub _ _ _ _ _ q22 q27 (Cash.Proof.left0 _ _ _ _ _ q28 q29)
                           have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 999998, 0⟩) (⟨1, 0, 999997⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q33 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Nat.cast k)⁻¹ 1 Cash.Proof.eps)
                           have q34 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨1, 0, 999997⟩) (⟨50000, 0, 499998⟩) q33 rfl
                           have q35 := Cash.Proof.mulL _ _ _ _ _ _ q32 q34 (@Cash.Proof.aj ℝ _ _ _)
                           have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q7) rfl
                           have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50000, 0, 499998⟩) (⟨50000, 0, 499998⟩) (Cash.Proof.preL (Nat.cast k) _ _ _ 1 q19) rfl
                           have q39 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) (Cash.Proof.leaf ⟨50000, 0, 499998⟩ (Cash.Proof.pre (Nat.cast k) 1 (Cash.Proof.pre (Nat.cast k)⁻¹ 1 Cash.Proof.eps)))
                           have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨449999, 0, 499998⟩) (⟨449999, 0, 499998⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q42 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨449999, 0, 499998⟩) rfl) q41
                           have q44 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q45 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast k)) q44
                           have q46 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                           have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q45 q46
                           have q49 := fun (q43 : @Eq ℝ (Nat.cast k) 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q47 q43
                           have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast k) _ _ _ 1 q19) rfl
                           have q52 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast k)) (@Cash.Proof.normAtom ℝ q3 ((Nat.cast k)⁻¹)) q51
                           have q53 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast k) 1 (Cash.Proof.pre (Nat.cast k)⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q54 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 (Cash.Proof.pre (Nat.cast k)⁻¹ 1 Cash.Proof.eps)))
                           have q55 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q52 q53) q54
                           have q57 := fun (q50 : HMul.hMul (α := ℝ) (Nat.cast k) (Nat.cast k)⁻¹ = OfNat.ofNat (nat_lit 1)) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q55 q50
                           have q58 := And.right (@Cash.Rules.inv_rule ℝ q3 (Nat.cast k))
                           have q59 := Or.imp q49 q57 (And.right (And.right (And.right q58)))
                           have q61 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q63 := fun (q60 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)) => have q62 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q60 q11 q61 :); (Cash.Proof.hfalse q62 :)
                           have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50000, 0, 499998⟩) (⟨50000, 0, 499998⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q65 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Nat.cast k) 1 (Cash.Proof.pre (Nat.cast k)⁻¹ 1 Cash.Proof.eps))
                           have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000, 0, 499998⟩) (⟨0, 50000, 499998⟩) q65 (@Eq.refl Bool true)
                           have q67 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨50000, 0, 499998⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 50000, 499998⟩ (Cash.Proof.pre (Nat.cast k) 1 (Cash.Proof.pre (Nat.cast k)⁻¹ 1 Cash.Proof.eps)))
                           have q68 := Cash.Proof.heqMul _ _ _ (Or.resolve_left q59 q63) (Cash.Proof.mulL _ _ _ _ _ _ q64 q66 q67)
                           have q69 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨50000, 0, 499998⟩) (⟨0, 1, 0⟩) (⟨0, 449999, 499998⟩) rfl
                           have q70 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 50000, 499998⟩ (Cash.Proof.pre (Nat.cast k) 1 (Cash.Proof.pre (Nat.cast k)⁻¹ 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
                           have q71 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 449999, 499998⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 50000, 499998⟩ (Cash.Proof.pre (Nat.cast k) 1 (Cash.Proof.pre
                             (Nat.cast k)⁻¹ 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ q7))
                           have q72 := Cash.Proof.hadd _ _ _ _ _ q68 (Cash.Proof.certify _ _ _ _ q9 q4) (Cash.Proof.both _ _ _ _ _ _ _ q69 q70 q71)
                           have q73 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q42 q72 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _))
                           have q75 := fun (q1 : (¬h ≤ 10 ^ 6 :)) => have q31 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q30 (Cash.Proof.negLE _ _ _ q1) :); have q36 := (Cash.Proof.hmul _ _ _ _ _ q31 (@Cash.Proof.hpos ℝ q3
                             (⟨1, 0, 999997⟩) rfl) q35 :); have q40 := (Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q11 q36 (Cash.Proof.mulR _ _ _ _ _ _ q37 q38 q39) :);
                             have q74 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q40 q73 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q61 (@Cash.Proof.azl ℝ _ _)) :);
                             (Cash.Proof.hfalse q74 :)
                           exact Classical.byContradiction q75)
    have q : 2*h/d ≤ exp (20*(t + log k))/2 := by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
                                                   let q4 := rexp (20 * (t + log (Nat.cast k)))
                                                   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                   have q6 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
                                                   have q7 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                   have q8 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                   have q9 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q8 rfl
                                                   have q10 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                   have q11 := Cash.Proof.mLeaf _ _ _ (⟨193494, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193494, 0, 0⟩) q10 rfl
                                                   have q12 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 0⟩) (⟨83333, 0, 0⟩) rfl
                                                   have q13 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨193494, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q14 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q6 q7 (@Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q9 q11 (Cash.Proof.left1 _ _ _ _ _ q12 q13)
                                                     (@Eq.refl Bool true)
                                                   have q15 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                   have q16 := Cash.Proof.mLeaf _ _ _ (⟨193494, 0, 0⟩) (⟨1, 0, 193493⟩) (⟨1, 0, 0⟩) q15 rfl
                                                   have q17 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                   have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 0⟩) (⟨1, 0, 193493⟩) (⟨0, 83333, 193493⟩) q17 rfl
                                                   have q19 := Cash.Proof.mulL _ _ _ _ _ _ q16 q18 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q20 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 193493⟩) rfl) q19 (Cash.L.packD _ _ q14)
                                                   have q21 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                     ⟨0, 83333, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q20
                                                   have q22 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                                                   have q23 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q24 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                   have q25 := Cash.L.log2Upper _ _ q7 (Cash.Proof.left1 _ _ _ _ _ q23 q24)
                                                   have q26 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q15 rfl
                                                   have q28 := Cash.Proof.mulL _ _ _ _ _ _ q26 q27 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q29 := Cash.L.posScaleD _ _ _ 1 q22 q28 (Cash.L.packD _ _ q25)
                                                   have q30 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q29
                                                   have q31 := @Cash.Proof.hpos ℝ q5 (⟨44081133666192084121937, 0, 29024099999999⟩) rfl
                                                   have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨44081133666192084121937, 0, 29024099999999⟩) (⟨44081133666192084121937, 0, 29024099999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨44081133666192084121937, 0, 29024099999999⟩) (⟨0, 635956320708623, 290240⟩) q15 rfl
                                                   have q34 := Cash.Proof.mulL _ _ _ _ _ _ q32 q33 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q36 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                                   let q37 := Cash.Proof.leaf ⟨1, 0, 1⟩ q36
                                                   let q38 := Cash.Proof.pre (Cash.L.Lg q37) 1 Cash.Proof.eps
                                                   let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
                                                   let q40 := Cash.Proof.pre (log q4) 1 Cash.Proof.eps
                                                   let q41 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
                                                   let q42 := Cash.Proof.node (Cash.Proof.node q39 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q41
                                                   have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q36) (@Eq.refl Bool true)
                                                   have q44 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (@Cash.Proof.normAtom ℝ _ _)
                                                   have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q46 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q7 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q45 q23
                                                   have q47 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q40) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q48 := @Cash.Proof.cLeaf ℝ q5 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q49 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q50 := Cash.Proof.left1 _ _ _ _ _ q49 (@Cash.Proof.azr ℝ q5 q39)
                                                   have q51 := Cash.Proof.both _ _ _ _ _ _ _ q50 q48 (@Cash.Proof.azr ℝ q5 q39)
                                                   have q52 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q44 q46 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q37) q43 q47 q51
                                                   have q53 := And.left (Cash.L.Rules.exp (20 * (t + log (Nat.cast k))))
                                                   have q54 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q53
                                                   have q55 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q43 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q54))
                                                   have q56 := fun (q35 : Cash.L.D q42 3) => Cash.L.orClash _ _ _ _ q52 q55 q35
                                                   have q57 := @Cash.L.unpackD ℝ q5 q42 Cash.Proof.Kind.eq (Cash.L.refute _ _ q56)
                                                   have q58 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨83333, 0, 1741445⟩) (⟨0, 83333, 1741445⟩) (@Cash.Proof.epsR ℝ q5 q40) rfl
                                                   have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 1741445⟩) (⟨83333, 0, 1741445⟩) (@Cash.Proof.epsR ℝ q5 q38) rfl
                                                   have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 1741445⟩) (⟨83333, 0, 1741445⟩) q15 rfl
                                                   have q61 := Cash.Proof.mulL _ _ _ _ _ _ q59 q60 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q62 := Cash.Proof.leaf ⟨0, 83333, 1741445⟩ q40
                                                   have q63 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨83333, 0, 1741445⟩ q38) (Cash.Proof.leaf ⟨83333, 0, 1741445⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q62
                                                   have q64 := Cash.Proof.heqMul _ _ _ q57 (Cash.Proof.mulL _ _ _ _ _ _ q61 q58 q63)
                                                   let q66 : ℝ := (Nat.cast k)⁻¹
                                                   let q67 := 0.001 * radius t k
                                                   let q68 := q67⁻¹
                                                   let q69 := Cash.Proof.pre q68 1 Cash.Proof.eps
                                                   let q70 := Cash.Proof.pre q66 1 q69
                                                   let q71 := Cash.Proof.leaf ⟨200000, 0, 0⟩ q70
                                                   let q72 := Cash.Proof.leaf ⟨4, 0, 0⟩ q69
                                                   let q73 := Cash.Proof.node q71 q72
                                                   let q74 := Cash.Proof.pre (Cash.L.Lg q73) 1 Cash.Proof.eps
                                                   have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨200000, 0, 0⟩) (⟨200000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q70) rfl
                                                   have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 49999⟩) (⟨200000, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q69) rfl
                                                   have q77 := Cash.Proof.mulL _ _ _ _ _ _ q75 q76 (@Cash.Proof.aj ℝ q5 q71 q72)
                                                   let q78 := Cash.Proof.leaf ⟨1, 0, 0⟩ q70
                                                   let q79 := Cash.Proof.leaf ⟨1, 0, 49999⟩ q69
                                                   let q80 := Cash.Proof.node q78 q79
                                                   have q81 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨200000, 0, 0⟩) rfl) q77 (@Cash.L.topD ℝ q5 q80)
                                                   have q82 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                   have q83 := @Cash.Rules.div_rule ℝ q5 ((10 ^ 5 : ℝ) :) (Nat.cast k)
                                                   have q84 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q5 10)
                                                   have q85 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q86 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q87 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q84 q85) q86
                                                   have q88 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q89 := Cash.Proof.powSucc _ _ _ _ _ q87 (@Cash.Proof.normNat ℝ q5 10) q88
                                                   let q90 := Cash.Proof.pre q66 1 Cash.Proof.eps
                                                   have q91 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q90) rfl
                                                   have q92 := Cash.Proof.normMul _ _ _ _ _ q89 (@Cash.Proof.normAtom ℝ q5 q66) q91
                                                   have q93 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (Eq.trans q83 q92) (@Cash.Proof.aj ℝ _ _ _)
                                                   have q94 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q95 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨200000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q90) rfl
                                                   have q96 := Cash.Proof.mulR _ _ _ _ _ _ q94 q95 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q97 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) q93 q96
                                                   have q98 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q69) rfl
                                                   have q99 := Cash.Proof.preL q66 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q69)
                                                   have q100 := Cash.Proof.mLeaf _ _ _ (⟨200000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨200000, 0, 0⟩) q99 rfl
                                                   have q101 := Cash.Proof.mulL _ _ _ _ _ _ q98 q100 (@Cash.Proof.ajs ℝ q5 q72 q71)
                                                   have q102 := Cash.Proof.normMul _ _ _ _ _ q97 (@Cash.Proof.normAtom ℝ q5 q68) q101
                                                   have q103 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (2 * h) q67) q102
                                                   have q104 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q105 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 2) q104
                                                   have q106 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q105 q43
                                                   have q107 := @Cash.Proof.cLeaf ℝ q5 q36 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                   let q108 := Cash.Proof.leaf ⟨0, 1, 1⟩ q36
                                                   have q109 := @Cash.Proof.normNeg ℝ _ (q4 / 2) q37 q108 (Eq.trans (@Cash.Rules.div_rule ℝ q5 q4 2) q106) q107
                                                   have q110 := Cash.Proof.normSub _ _ _ _ _ q103 q109 (@Cash.Proof.left1 ℝ _ q71 q72 q108 _ _ (@Cash.Proof.ajs ℝ _ q72 q108) (@Cash.Proof.aj ℝ _ q71 _))
                                                   have q112 := Cash.Proof.mLeaf _ _ _ (⟨200000, 0, 0⟩) (⟨1, 0, 199999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q70) rfl
                                                   have q113 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 199999⟩) (⟨0, 1, 399999⟩) (@Cash.Proof.epsR ℝ q5 q36) rfl
                                                   have q114 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 199999⟩) (⟨1, 0, 49999⟩) (@Cash.Proof.epsR ℝ q5 q69) rfl
                                                   let q115 := Cash.Proof.leaf ⟨0, 1, 399999⟩ q36
                                                   have q116 := Cash.Proof.mulL _ _ _ _ _ _ q113 q114 (@Cash.Proof.aj ℝ q5 q115 q79)
                                                   have q117 := @Cash.Proof.aj ℝ q5 q78 (Cash.Proof.node q115 q79)
                                                   have q119 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 399999⟩) (⟨200000, 0, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q36) rfl
                                                   have q120 := @Cash.Proof.mulL ℝ _ q115 q79 (Cash.Proof.leaf ⟨200000, 0, 0⟩ Cash.Proof.eps) q108 q72 (Cash.Proof.node q108 q72) q119 q76 (@Cash.Proof.aj ℝ q5 q108 q72)
                                                   have q121 := @Cash.Proof.aj ℝ q5 q71 (Cash.Proof.node q108 q72)
                                                   have q123 := @Cash.Proof.cLeaf ℝ q5 q36 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                   have q124 := @Cash.Proof.left0 ℝ _ q108 q72 q37 Cash.Proof.z q72 q123 (@Cash.Proof.azl ℝ q5 q72)
                                                   have q125 := @Cash.Proof.left1 ℝ _ q71 (Cash.Proof.node q108 q72) q37 q72 q73 q124 (@Cash.Proof.aj ℝ q5 q71 q72)
                                                   have q126 := @Cash.Proof.cLeaf ℝ q5 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q127 := Cash.Proof.leaf ⟨1, 0, 0⟩ q74
                                                   have q128 := Cash.Proof.left0 _ _ _ _ _ q126 (@Cash.Proof.azl ℝ q5 q127)
                                                   have q129 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q43 (Cash.L.packD _ _ q54)
                                                   have q130 := @Cash.Proof.cLeaf ℝ q5 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q131 := @Cash.Proof.cLeaf ℝ q5 q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q132 := Cash.Proof.both _ _ _ _ _ _ _ q130 q131 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q136 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨83333, 0, 1741445⟩) (⟨0, 83333, 1741445⟩) (@Cash.Proof.epsR ℝ q5 q38) rfl
                                                   have q137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 1741445⟩) (⟨83333, 0, 1741445⟩) (@Cash.Proof.epsR ℝ q5 q74) rfl
                                                   have q138 := Cash.Proof.mulL _ _ _ _ _ _ q136 q137 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q141 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 635956320708623, 290240⟩) (⟨83333, 0, 1741445⟩)
                                                     (⟨0, 3815737924168405, 1741445⟩) rfl
                                                   let q142 := Cash.Proof.leaf ⟨83333, 0, 1741445⟩ q74
                                                   have q143 := @Cash.Proof.aj ℝ q5 q142 (Cash.Proof.leaf ⟨0, 3815737924168405, 1741445⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   let q144 := Cash.Proof.node q142 (Cash.Proof.leaf ⟨0, 3815737924168405, 1741445⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q145 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨44081133666192084121937, 0, 29024099999999⟩ Cash.Proof.eps) q144
                                                   have q146 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q141 q143) q145
                                                   have q147 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨44081133666192084121937, 0, 29024099999999⟩ Cash.Proof.eps) q144) q62
                                                   have q149 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
                                                   have q150 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 5) q149
                                                   let q151 := Cash.Proof.pre t 1 Cash.Proof.eps
                                                   have q152 := Cash.Proof.mLeaf _ _ _ (⟨0, 5, 0⟩) (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) (@Cash.Proof.epsL ℝ q5 q151) rfl
                                                   have q153 := Cash.Proof.normMul _ _ _ _ _ q150 (@Cash.Proof.normAtom ℝ q5 t) q152
                                                   let q154 := rexp (-5 * t)
                                                   let q155 := Cash.Proof.pre (log q154) 1 Cash.Proof.eps
                                                   have q156 := @Cash.Proof.cLeaf ℝ q5 q155 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q157 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q154)) q156
                                                   have q158 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 5, 0⟩ q151) (Cash.Proof.leaf ⟨0, 1, 0⟩ q155)
                                                   have q159 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q153 q157 q158) (And.right (Cash.L.Rules.exp (-5 * t)))
                                                   have q160 := @Cash.Proof.cLeaf ℝ q5 q155 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q161 := @Cash.Proof.cLeaf ℝ q5 q151 (⟨0, 5, 0⟩) (⟨5, 0, 0⟩) rfl
                                                   let q162 := Cash.Proof.leaf ⟨1, 0, 0⟩ q155
                                                   have q163 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q155) (Cash.Proof.leaf ⟨0, 5, 0⟩ q151) q162 (Cash.Proof.leaf ⟨5, 0, 0⟩ q151) Cash.Proof.z Cash.Proof.z Cash.Proof.z q160 q161
                                                     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q164 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q162 (Cash.Proof.leaf ⟨5, 0, 0⟩ q151)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q163 (Cash.L.packD _ _ q159))
                                                   have q165 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 1741445⟩) (⟨83333, 0, 1741445⟩) (@Cash.Proof.epsR ℝ q5 q155) (@Eq.refl Bool true)
                                                   have q166 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨83333, 0, 1741445⟩) (⟨416665, 0, 1741445⟩) (@Cash.Proof.epsR ℝ q5 q151) rfl
                                                   let q167 := Cash.Proof.leaf ⟨83333, 0, 1741445⟩ q155
                                                   have q168 := @Cash.Proof.aj ℝ q5 q167 (Cash.Proof.leaf ⟨416665, 0, 1741445⟩ q151)
                                                   have q169 := Cash.Proof.heqMul _ _ _ q164 (Cash.Proof.mulL _ _ _ _ _ _ q165 q166 q168)
                                                   have q170 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q171 := @Cash.Proof.cLeaf ℝ q5 q151 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                                                   have q172 := Cash.Proof.both _ _ _ _ _ _ _ q170 q171 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q173 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                   have q174 := @Cash.Proof.cLeaf ℝ q5 q151 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q175 := Cash.Proof.both _ _ _ _ _ _ _ q173 q174 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q176 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                   have q177 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 32) q176
                                                   let q178 := Cash.Proof.leaf ⟨1, 0, 0⟩ q151
                                                   have q179 := @Cash.Proof.ajs ℝ q5 q178 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                   have q180 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t) q177 q179
                                                   have q181 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q180 ht
                                                   have q182 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q183 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q5 q151) rfl
                                                   have q184 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 31⟩ q151)
                                                   have q185 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q182 q183 q184) (Cash.L.negD _ _ 5 q175 (Cash.L.packD _ _ q181))
                                                   have q186 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q151)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q172 q185)
                                                   have q187 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6666640, 0, 290240⟩) (⟨0, 6666640, 290240⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q188 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨6666640, 0, 290240⟩) (⟨416665, 0, 580481⟩) (@Cash.Proof.epsR ℝ q5 q151) rfl
                                                   have q189 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 6666640, 290240⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨416665, 0, 580481⟩ q151)
                                                   have q190 := Cash.Proof.hmul _ _ _ _ _ q186 (@Cash.Proof.hpos ℝ q5 (⟨6666640, 0, 290240⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q187 q188 q189)
                                                   have q191 := @Cash.Proof.aLeaf ℝ q5 q151 (⟨416665, 0, 1741445⟩) (⟨416665, 0, 580481⟩) (⟨833330, 0, 870722⟩) rfl
                                                   have q192 := @Cash.Proof.aj ℝ q5 q167 (Cash.Proof.leaf ⟨833330, 0, 870722⟩ q151)
                                                   let q193 := Cash.Proof.node q167 (Cash.Proof.leaf ⟨833330, 0, 870722⟩ q151)
                                                   have q194 := @Cash.Proof.left1 ℝ _ q167 (Cash.Proof.leaf ⟨416665, 0, 1741445⟩ q151) (Cash.Proof.leaf ⟨416665, 0, 580481⟩ q151) (Cash.Proof.leaf ⟨833330, 0, 870722⟩ q151) q193 q191 q192
                                                   have q195 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 6666640, 290240⟩ Cash.Proof.eps) q193
                                                   have q196 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q169 q190 (Cash.Proof.right1 _ _ _ _ _ q194 q195)
                                                   let q198 := Cash.Proof.leaf ⟨100000, 0, 0⟩ q90
                                                   let q199 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q198
                                                   let q200 := Cash.Proof.pre (Cash.L.Lg q199) 1 Cash.Proof.eps
                                                   let q201 := Cash.Proof.leaf ⟨1, 0, 0⟩ q200
                                                   have q202 := Cash.Proof.mLeaf _ _ _ (⟨125, 0, 0⟩) (⟨125, 0, 0⟩) (⟨15625, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q203 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                                   have q204 := Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨5, 0, 0⟩) (⟨125, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q205 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                   have q206 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨25, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q207 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q208 := Cash.L.assemble _ _ _ _ _ _ q6 q6 (@Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl) q206 q207
                                                   have q209 := Cash.L.assemble _ _ _ _ _ _ q208 q6 (@Cash.Proof.hpos ℝ q5 (⟨25, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl) q204 q205
                                                   have q210 := Cash.L.assemble _ _ _ _ _ _ q209 q209 (@Cash.Proof.hpos ℝ q5 (⟨125, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨125, 0, 0⟩) rfl) q202 q203
                                                   have q211 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q212 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                                   have q213 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q214 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                   have q215 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q216 := Cash.L.assemble _ _ _ _ _ _ q7 q7 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q94 q215
                                                   have q217 := Cash.L.assemble _ _ _ _ _ _ q216 q7 (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q213 q214
                                                   have q218 := Cash.L.assemble _ _ _ _ _ _ q217 q217 (@Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl) q211 q212
                                                   have q219 := Cash.Proof.mLeaf _ _ _ (⟨15625, 0, 0⟩) (⟨64, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q220 := Cash.L.assemble _ _ _ _ _ _ q210 q218 (@Cash.Proof.hpos ℝ q5 (⟨15625, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨64, 0, 0⟩) rfl) q219 (@Cash.Proof.ajs ℝ _ _ _)
                                                   have q221 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨0, 999998, 0⟩) (⟨1000000, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q222 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q198
                                                   have q223 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 999998, 0⟩ Cash.Proof.eps) q198 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                     ⟨2, 0, 0⟩ Cash.Proof.eps) q199 q221 q222
                                                   have q224 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q199 _ q199 q93 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ q199)) h0
                                                   have q225 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨1, 0, 1⟩) (⟨50000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q90) rfl
                                                   have q226 := Cash.Proof.mulL _ _ _ _ _ _ q104 q225 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q227 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q226 (Cash.L.packD _ _ q224)
                                                   have q228 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q229 := Cash.Proof.mLeaf _ _ _ (⟨50000, 0, 0⟩) (⟨2, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q90) rfl
                                                   have q230 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q228 q229 q222) q227
                                                   have q231 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q232 := @Cash.L.topD ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                   have q233 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1000000, 0, 0⟩) rfl) q231 q232
                                                   have q234 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q235 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q84 q85) (@Cash.Proof.normNat ℝ q5 10) q234
                                                   have q236 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q237 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                   have q238 := @Cash.Proof.cLeaf ℝ q5 q90 (⟨100000, 0, 0⟩) (⟨0, 100000, 0⟩) rfl
                                                   have q239 := Cash.Proof.both _ _ _ _ _ _ _ q237 q238 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q240 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 2, 0⟩) (⟨999998, 0, 0⟩) rfl
                                                   have q241 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨999998, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000, 0⟩ q90)
                                                   have q242 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q235 q236) (Cash.Proof.normNeg _ _ _ q93 q239) (Cash.Proof.right0 _ _ _ _ _ q240 q241)
                                                   have q243 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q242 this
                                                   have q244 := Cash.Proof.mLeaf _ _ _ (⟨999998, 0, 0⟩) (⟨1, 0, 999997⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q245 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000, 0⟩) (⟨1, 0, 999997⟩) (⟨0, 50000, 499998⟩) (@Cash.Proof.epsR ℝ q5 q90) rfl
                                                   have q246 := Cash.Proof.mulL _ _ _ _ _ _ q244 q245 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q247 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 999997⟩) rfl) q246 (Cash.L.packD _ _ q243)
                                                   have q248 := @Cash.Proof.cLeaf ℝ q5 q90 (⟨0, 50000, 499998⟩) (⟨50000, 0, 499998⟩) rfl
                                                   have q249 := Cash.Proof.both _ _ _ _ _ _ _ q170 q248 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q250 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨999998, 0, 0⟩) (⟨0, 999998, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q251 := Cash.Proof.mLeaf _ _ _ (⟨50000, 0, 499998⟩) (⟨999998, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q90) rfl
                                                   have q252 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 999998, 0⟩ Cash.Proof.eps) q198
                                                   have q253 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q5 (⟨999998, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q250 q251 q252) (Cash.L.negD _ _ _ q249 q247)
                                                   have q254 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                                   have q255 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                                   have q256 := Cash.Proof.left1 _ _ _ _ _ q255 (@Cash.Proof.azr ℝ q5 q201)
                                                   have q257 := Cash.Proof.both _ _ _ _ _ _ _ q256 q254 (@Cash.Proof.azr ℝ q5 q201)
                                                   have q259 := fun (q197 : Cash.L.D (Cash.Proof.node (Cash.Proof.node q201 (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) 1) =>
                                                     Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q199) q220 q223 q257 _ _ _ _ q230 q233 q253 q197 (@Eq.refl Bool true)
                                                   have q260 := @Cash.Proof.cLeaf ℝ q5 q200 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q261 := Cash.Proof.both _ _ _ _ _ _ _ q260 q255 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q262 := Cash.Proof.both _ _ _ _ _ _ _ q261 q254 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q263 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q200) (Cash.Proof.leaf ⟨6, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨6, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.ge
                                                     (Cash.L.negD _ _ _ q262 (Cash.L.refute _ _ q259))
                                                   have q264 := Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨83333, 0, 1741445⟩) (⟨83333, 0, 290240⟩) q17 rfl
                                                   have q265 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨83333, 0, 1741445⟩) (⟨0, 83333, 1741445⟩) (@Cash.Proof.epsR ℝ q5 q200) rfl
                                                   have q266 := Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨83333, 0, 1741445⟩) (⟨83333, 0, 290240⟩) q15 rfl
                                                   have q267 := Cash.Proof.mulL _ _ _ _ _ _ q265 q266 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q268 := Cash.Proof.leaf ⟨0, 83333, 1741445⟩ q200
                                                   have q269 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q268 (Cash.Proof.leaf ⟨83333, 0, 290240⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                     (Cash.Proof.leaf ⟨83333, 0, 290240⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q270 := Cash.Proof.hmul _ _ _ _ _ q263 (@Cash.Proof.hpos ℝ q5 (⟨83333, 0, 1741445⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q267 q264 q269)
                                                   let q272 := q67⁻¹
                                                   let q273 := Cash.Proof.pre (log q272) 1 Cash.Proof.eps
                                                   let q274 := Cash.Proof.leaf ⟨0, 1, 0⟩ q273
                                                   let q275 := Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨200000, 0, 0⟩ q90)
                                                   let q276 := Cash.Proof.pre (Cash.L.Lg q275) 1 Cash.Proof.eps
                                                   let q277 := Cash.Proof.leaf ⟨0, 1, 0⟩ q276
                                                   let q278 := Cash.Proof.node q127 (Cash.Proof.node q274 q277)
                                                   have q279 := @Cash.Rules.div_rule ℝ q5 (Nat.cast 1) ((10 ^ 3 : ℝ) :)
                                                   have q280 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q5 10)
                                                   have q281 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q280 q85) (@Cash.Proof.normNat ℝ q5 10) q234
                                                   have q282 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q283 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q284 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 1) (Cash.Proof.invConst _ _ _ q281 q282) q283
                                                   have q285 := Eq.trans (@Cash.Rules.decimalNeg ℝ q5 1 3) (Eq.trans q279 q284)
                                                   have q286 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre q154 1 Cash.Proof.eps)
                                                   have q287 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q66 _ _ _ 1 q286) (@Eq.refl Bool true)
                                                   have q288 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q154) (@Cash.Proof.normAtom ℝ q5 q66) q287
                                                   have q289 := Eq.trans (@Cash.Rules.div_rule ℝ q5 q154 (Nat.cast k)) q288
                                                   let q290 := Cash.Proof.pre q66 1 (Cash.Proof.pre q154 1 Cash.Proof.eps)
                                                   have q291 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsL ℝ q5 q290) (@Eq.refl Bool true)
                                                   have q292 := Cash.Proof.invOther _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q285 q289 q291) (Cash.Proof.normMul _ _ _ _ _ q285 q289 q291) (@Cash.Proof.normAtom ℝ q5 q68)
                                                   have q293 := Cash.L.linkGiven q272 _ _ q292 (@Cash.Proof.normAtom ℝ _ _)
                                                   let q294 := Cash.Proof.leaf ⟨1, 0, 0⟩ q276
                                                   let q295 := Cash.Proof.leaf ⟨1, 0, 0⟩ q273
                                                   have q296 := @Cash.Proof.cLeaf ℝ q5 q273 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q297 := @Cash.Proof.cLeaf ℝ q5 q276 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q298 := @Cash.Proof.both ℝ _ q274 q277 q295 q294 Cash.Proof.z Cash.Proof.z Cash.Proof.z q296 q297 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q299 := @Cash.Proof.left1 ℝ _ q127 (Cash.Proof.node q274 q277) (Cash.Proof.node q295 q294) Cash.Proof.z q127 q298 (@Cash.Proof.azr ℝ q5 q127)
                                                   have q300 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q275) q293 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q73) q101
                                                     (@Cash.Proof.ajs ℝ q5 q294 q295) q299
                                                   have q303 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q67))
                                                   have q309 := @Cash.Proof.cLeaf ℝ q5 q290 (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) rfl
                                                   have q310 := @Cash.Proof.normNeg ℝ _ (0.001 * (q154 / Nat.cast k)) (Cash.Proof.leaf ⟨1, 0, 999⟩ q290) (Cash.Proof.leaf ⟨0, 1, 999⟩ q290) (Cash.Proof.normMul _ _ _ _ _ q285 q289 q291) q309
                                                   have q311 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 999⟩ q290)
                                                   have q312 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q310 q311
                                                   have q314 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) (@Cash.Proof.epsR ℝ q5 q290) rfl
                                                   have q315 := @Cash.Proof.cLeaf ℝ q5 q290 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q316 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q290) (@Eq.refl Bool true)
                                                   have q317 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q285 q289 q291) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                     (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) d0
                                                   let q318 := Cash.Proof.leaf ⟨1, 0, 0⟩ q290
                                                   have q319 := @Cash.L.posScaleD ℝ _ (Cash.Proof.leaf ⟨1, 0, 999⟩ q290) q318 (Cash.Proof.leaf ⟨1000, 0, 0⟩ Cash.Proof.eps) 1 (@Cash.Proof.hpos ℝ q5 (⟨1000, 0, 0⟩) rfl) q316
                                                     (Cash.L.packD _ _ q317)
                                                   have q320 := @Cash.L.negD ℝ _ q318 (Cash.Proof.leaf ⟨0, 1, 0⟩ q290) 1 q315 q319
                                                   have q321 := @Cash.L.posScaleD ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q290) (Cash.Proof.leaf ⟨0, 1, 999⟩ q290) (Cash.Proof.leaf ⟨1, 0, 999⟩ Cash.Proof.eps) 2 (@Cash.Proof.hpos ℝ q5
                                                     (⟨1, 0, 999⟩) rfl) q314 q320
                                                   have q323 := fun (q308 : q67 ≤ 0) => have q313 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q312 q308 :); have q322 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ q313) q321 :);
                                                     (Cash.L.botD _ q322 :)
                                                   have q324 := fun (q302 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q69) 6) => have q307 := (fun (q304 : 0 < q68) => have q305 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                                     (@Cash.Proof.normSub ℝ _ q68 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q68) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
                                                     (@Cash.Proof.azr ℝ _ _)) q304 :); have q306 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q305) q302 :); (Cash.L.botD _ q306 :) :); (Or.elim (And.left q303) q307 q323 :)
                                                   have q325 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q69) rfl
                                                   have q326 := Cash.Proof.mLeaf _ _ _ (⟨50000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨50000, 0, 0⟩) q99 rfl
                                                   have q327 := Cash.Proof.mulL _ _ _ _ _ _ q325 q326 (@Cash.Proof.ajs ℝ _ _ _)
                                                   have q328 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50000, 0, 0⟩) (⟨50000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q70) rfl
                                                   have q329 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 49999⟩) (⟨50000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q69) rfl
                                                   have q330 := Cash.Proof.mulL _ _ _ _ _ _ q328 q329 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q333 := fun (q301 : Cash.L.D q80 6) => have q331 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨50000, 0, 0⟩) rfl) q330 q301 :);
                                                     (Cash.L.Product.conflict _ _ _ q327 _ _ _ q227 (Cash.L.refute _ _ q324) q331 (@Eq.refl Bool true) :)
                                                   have q334 := @Cash.L.weaken ℝ _ q80 1 3 rfl (Cash.L.refute _ _ q333)
                                                   have q335 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨200000, 0, 0⟩) rfl) q77 q334
                                                   have q336 := fun (q271 : Cash.L.D q278 3) => Cash.L.orClash _ _ _ _ q300 q335 q271
                                                   have q337 := @Cash.L.unpackD ℝ q5 q278 Cash.Proof.Kind.eq (Cash.L.refute _ _ q336)
                                                   have q338 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 83333, 1741445⟩) (⟨0, 83333, 1741445⟩) (@Cash.Proof.epsR ℝ q5 q74) rfl
                                                   have q339 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 83333, 1741445⟩) (⟨83333, 0, 1741445⟩) (@Cash.Proof.epsR ℝ q5 q273) rfl
                                                   have q340 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 83333, 1741445⟩) (⟨83333, 0, 1741445⟩) (@Cash.Proof.epsR ℝ q5 q276) (@Eq.refl Bool true)
                                                   let q341 := Cash.Proof.leaf ⟨83333, 0, 1741445⟩ q273
                                                   let q342 := Cash.Proof.leaf ⟨83333, 0, 1741445⟩ q276
                                                   have q343 := Cash.Proof.mulL _ _ _ _ _ _ q339 q340 (@Cash.Proof.aj ℝ q5 q341 q342)
                                                   let q344 := Cash.Proof.leaf ⟨0, 83333, 1741445⟩ q74
                                                   have q345 := @Cash.Proof.aj ℝ q5 q344 (Cash.Proof.node q341 q342)
                                                   have q346 := Cash.Proof.heqMul _ _ _ q337 (Cash.Proof.mulL _ _ _ _ _ _ q338 q343 q345)
                                                   let q348 := Cash.Proof.pre (log (Nat.cast k)) 1 Cash.Proof.eps
                                                   let q349 := Cash.Proof.leaf ⟨1, 0, 0⟩ q348
                                                   have q350 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast k)) (@Cash.Proof.normAtom ℝ q5 (log (Nat.cast k)))
                                                   have q351 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q352 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
                                                   have q353 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q352)
                                                   have q354 := @Cash.L.topD ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q352)
                                                   have q355 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
                                                   have q356 := @Cash.Proof.cLeaf ℝ q5 q352 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q357 := Cash.Proof.both _ _ _ _ _ _ _ q170 q356 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q358 := @Cash.Proof.cLeaf ℝ q5 q352 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q359 := Cash.Proof.both _ _ _ _ _ _ _ q351 q358 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q360 := @Cash.Proof.sendCmp ℝ q5 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 1 k hk
                                                   have q361 := Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast k)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normNat ℝ q5 1) q170)
                                                     (@Cash.Proof.ajs ℝ _ _ _)) q360
                                                   have q362 := Cash.L.negD _ _ 6 q357 (Cash.L.negD _ _ 5 q359 (Cash.L.packD _ _ q361))
                                                   have q364 := fun (q347 : Cash.L.D q349 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q350 (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q351 q353)
                                                     (@Cash.Proof.azr ℝ q5 q349) _ 1 5 _ q354 q355 q362 q347 rfl
                                                   have q365 := @Cash.L.unpackD ℝ q5 q349 Cash.Proof.Kind.ge (Cash.L.refute _ _ q364)
                                                   have q366 := @Cash.Proof.hpos ℝ q5 (⟨1583327, 0, 1741445⟩) rfl
                                                   have q367 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1583327, 0, 1741445⟩) (⟨1583327, 0, 1741445⟩) (@Cash.Proof.epsR ℝ q5 q348) rfl
                                                   have q368 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q346 (Cash.Proof.hmul _ _ _ _ _ q365 q366 q367) (@Cash.Proof.left1 ℝ _ q344 _ _ _ _ (@Cash.Proof.left0 ℝ _ q341 q342 _ _ _
                                                     (@Cash.Proof.aj ℝ _ q341 _) (@Cash.Proof.aj ℝ _ _ q342)) (@Cash.Proof.aj ℝ _ q344 _))
                                                   let q370 := log q67
                                                   let q371 := Cash.Proof.pre q370 1 Cash.Proof.eps
                                                   let q372 := Cash.Proof.pre (Cash.L.Lg q318) 1 Cash.Proof.eps
                                                   let q373 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                     ⟨1, 0, 2⟩ q371)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 2⟩ q372) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                   have q374 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q375 := Cash.Proof.mLeaf _ _ _ (⟨125, 0, 0⟩) (⟨8, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q376 := Cash.L.assemble _ _ _ _ _ _ q209 q217 (@Cash.Proof.hpos ℝ q5 (⟨125, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl) q375 (@Cash.Proof.ajs ℝ _ _ _)
                                                   have q377 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                                   have q378 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                                   have q379 := Cash.Proof.both _ _ _ _ _ _ _ q377 q378 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q380 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q376 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 999⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨1000, 0, 0⟩) rfl) q374 q379
                                                   let q381 := Cash.Proof.leaf ⟨1, 0, 0⟩ q371
                                                   have q382 := @Cash.L.linkGiven ℝ _ _ (0.001 * (q154 / Nat.cast k)) (Cash.Proof.leaf ⟨1, 0, 999⟩ q290) q381 (Cash.Proof.normMul _ _ _ _ _ q285 q289 q291) (@Cash.Proof.normAtom ℝ q5 q370)
                                                   let q383 := Cash.Proof.leaf ⟨1, 0, 0⟩ q372
                                                   have q384 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q383
                                                   have q385 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q383 (Cash.Proof.leaf
                                                     ⟨0, 3, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                   have q386 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                                   have q387 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q381 (Cash.Proof.leaf ⟨0, 3, 0⟩
                                                     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q381 q386 (@Cash.Proof.azl ℝ q5 q381)
                                                   have q388 := @Cash.Proof.cLeaf ℝ q5 q372 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q389 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                                   have q390 := Cash.Proof.both _ _ _ _ _ _ _ q388 q389 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q391 := Cash.Proof.both _ _ _ _ _ _ _ q387 q390 (@Cash.Proof.azr ℝ q5 q381)
                                                   have q392 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q380 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q318) q382 q291 (Cash.Proof.left1 _ _ _ _ _ q384 q385) q391
                                                   have q393 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) q15 rfl
                                                   have q394 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q371) rfl
                                                   have q395 := Cash.Proof.mulL _ _ _ _ _ _ q393 q394 (@Cash.Proof.aj ℝ _ _ q381)
                                                   have q396 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q372) rfl
                                                   have q397 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) q17 rfl
                                                   have q398 := Cash.Proof.mulL _ _ _ _ _ _ q396 q397 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q399 := Cash.Proof.leaf ⟨0, 1, 0⟩ q372
                                                   have q400 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q381)
                                                     (Cash.Proof.node q399 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                   have q402 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsR ℝ q5 q290) rfl
                                                   have q403 := @Cash.L.posScaleD ℝ _ q318 (Cash.Proof.leaf ⟨1, 0, 999⟩ q290) (Cash.Proof.leaf ⟨1, 0, 999⟩ Cash.Proof.eps) 3 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 999⟩) rfl) q402
                                                     (@Cash.L.weaken ℝ _ q318 1 3 rfl q319)
                                                   have q404 := fun (q369 : Cash.L.D q373 3) => have q401 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q395 q398 q400) q369 :);
                                                     (Cash.L.orClash _ _ _ _ q392 q403 q401 :)
                                                   have q405 := @Cash.L.unpackD ℝ q5 q373 Cash.Proof.Kind.eq (Cash.L.refute _ _ q404)
                                                   have q406 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 580481⟩) (⟨83333, 0, 580481⟩) q15 rfl
                                                   have q407 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨83333, 0, 580481⟩) (⟨83333, 0, 1741445⟩) (@Cash.Proof.epsR ℝ q5 q371) rfl
                                                   have q408 := Cash.Proof.mulL _ _ _ _ _ _ q406 q407 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q409 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨83333, 0, 580481⟩) (⟨0, 83333, 1741445⟩) (@Cash.Proof.epsR ℝ q5 q372) rfl
                                                   have q410 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 580481⟩) (⟨83333, 0, 580481⟩) q17 rfl
                                                   have q411 := Cash.Proof.mulL _ _ _ _ _ _ q409 q410 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q412 := Cash.Proof.leaf ⟨83333, 0, 1741445⟩ q371
                                                   let q413 := Cash.Proof.leaf ⟨0, 83333, 1741445⟩ q372
                                                   have q414 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨83333, 0, 580481⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q412)
                                                     (Cash.Proof.node q413 (Cash.Proof.leaf ⟨83333, 0, 580481⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                   have q415 := Cash.Proof.heqMul _ _ _ q405 (Cash.Proof.mulL _ _ _ _ _ _ q408 q411 q414)
                                                   have q416 := @Cash.Proof.aj ℝ q5 q344 (Cash.Proof.leaf ⟨83333, 0, 580481⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   let q417 := Cash.Proof.node q344 (Cash.Proof.leaf ⟨83333, 0, 580481⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q418 := Cash.Proof.right0 _ _ _ _ _ q416 (@Cash.Proof.aj ℝ q5 q417 q412)
                                                   let q419 := Cash.Proof.node q342 q413
                                                   have q420 := @Cash.Proof.aj ℝ q5 q419 (Cash.Proof.leaf ⟨83333, 0, 580481⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q421 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q342 q413) q420
                                                   let q422 := Cash.Proof.node q341 (Cash.Proof.leaf ⟨1583327, 0, 1741445⟩ q348)
                                                   let q423 := Cash.Proof.node q419 (Cash.Proof.leaf ⟨83333, 0, 580481⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q424 := Cash.Proof.left1 _ _ _ _ _ q421 (@Cash.Proof.aj ℝ q5 q422 q423)
                                                   have q425 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q417 q412) (Cash.Proof.node q422 q423)
                                                   have q426 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q368 q415 (Cash.Proof.both _ _ _ _ _ _ _ q418 q424 q425)
                                                   have q427 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨83333, 0, 290240⟩) (⟨83333, 0, 580481⟩)
                                                     (⟨83333, 0, 193493⟩) rfl
                                                   have q428 := @Cash.Proof.aj ℝ q5 q344 (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   let q429 := Cash.Proof.node q344 (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q430 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q427 q428) (@Cash.Proof.aj ℝ q5 q429 q412)
                                                   let q431 := Cash.Proof.node q429 q412
                                                   have q432 := Cash.Proof.left1 _ _ _ _ _ q430 (@Cash.Proof.aj ℝ q5 q268 q431)
                                                   have q433 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨83333, 0, 290240⟩) (⟨83333, 0, 580481⟩)
                                                     (⟨83333, 0, 193493⟩) rfl
                                                   have q434 := @Cash.Proof.aj ℝ q5 q419 (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   let q435 := Cash.Proof.node q419 (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q436 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q433 q434) (@Cash.Proof.aj ℝ q5 q422 q435)
                                                   have q437 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q268 q431) (Cash.Proof.node q422 q435)
                                                   have q438 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q270 q426 (Cash.Proof.both _ _ _ _ _ _ _ q432 q436 q437)
                                                   have q439 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q196 q438 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ q193 q268 q431 _ _ _ (@Cash.Proof.aj ℝ _ _ q268)
                                                     (@Cash.Proof.aj ℝ _ q193 q431) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                   have q440 := @Cash.Proof.cLeaf ℝ q5 q74 (⟨83333, 0, 1741445⟩) (⟨0, 83333, 1741445⟩) rfl
                                                   have q441 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3815737924168405, 1741445⟩) (⟨83333, 0, 193493⟩)
                                                     (⟨0, 1907868961709204, 870722⟩) rfl
                                                   have q442 := Cash.Proof.both _ _ _ _ _ _ _ q440 q441 (@Cash.Proof.azl ℝ _ _)
                                                   have q443 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1907868961709204, 870722⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q412
                                                   let q444 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1907868961709204, 870722⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q412
                                                   have q445 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q442 q443) (@Cash.Proof.aj ℝ q5 q193 q444)
                                                   have q446 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨44081133666192084121937, 0, 29024099999999⟩) (⟨0, 6666640, 290240⟩) (⟨44081132999528084121937, 0, 29024099999999⟩) rfl
                                                   have q447 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨44081132999528084121937, 0, 29024099999999⟩ Cash.Proof.eps) q268
                                                   let q448 := Cash.Proof.node (Cash.Proof.leaf ⟨44081132999528084121937, 0, 29024099999999⟩ Cash.Proof.eps) q268
                                                   let q449 := Cash.Proof.node q193 q444
                                                   have q450 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q446 q447) q445 (@Cash.Proof.aj ℝ q5 q448 q449)
                                                   let q451 := Cash.Proof.node q419 q62
                                                   have q452 := @Cash.Proof.aj ℝ q5 q451 (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q453 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q62 q419) q452
                                                   let q454 := Cash.Proof.node q451 (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q455 := Cash.Proof.right1 _ _ _ _ _ q453 (@Cash.Proof.aj ℝ q5 q422 q454)
                                                   have q456 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q448 q449) (Cash.Proof.node q422 q454)
                                                   have q458 := @Cash.Proof.cLeaf ℝ q5 q371 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q459 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q370) q458
                                                   have q460 := @Cash.Proof.cLeaf ℝ q5 q273 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q461 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q460
                                                   have q462 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q371) q274
                                                   have q463 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q459 q461 q462) (And.right (And.right (Cash.L.Rules.inv q67)))
                                                   have q464 := @Cash.Proof.cLeaf ℝ q5 q371 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q465 := Cash.Proof.both _ _ _ _ _ _ _ q464 q296 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q466 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q381 q295) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q465 (Cash.L.packD _ _ q463))
                                                   have q467 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 83333, 1741445⟩) (⟨0, 83333, 1741445⟩) (@Cash.Proof.epsR ℝ q5 q371) rfl
                                                   have q468 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 83333, 1741445⟩) (⟨0, 83333, 1741445⟩) (@Cash.Proof.epsR ℝ q5 q273) rfl
                                                   have q469 := Cash.Proof.mulL _ _ _ _ _ _ q467 q468 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q470 := And.right (And.right (Cash.L.Rules.inv (Nat.cast k)))
                                                   have q471 := @Cash.Proof.cLeaf ℝ q5 q348 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q472 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log (Nat.cast k))) q471
                                                   let q473 := Cash.Proof.pre (log (Nat.cast k)⁻¹) 1 Cash.Proof.eps
                                                   have q474 := @Cash.Proof.cLeaf ℝ q5 q473 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q475 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log (Nat.cast k)⁻¹)) q474
                                                   have q476 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q348) (Cash.Proof.leaf ⟨0, 1, 0⟩ q473)
                                                   have q477 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q472 q475 q476) q470
                                                   have q478 := @Cash.Proof.cLeaf ℝ q5 q348 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q479 := @Cash.Proof.cLeaf ℝ q5 q473 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q480 := Cash.Proof.both _ _ _ _ _ _ _ q478 q479 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   let q481 := Cash.Proof.leaf ⟨1, 0, 0⟩ q473
                                                   have q482 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q349 q481) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q480 (Cash.L.packD _ _ q477))
                                                   have q483 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 1741445⟩) (⟨83333, 0, 1741445⟩) (@Cash.Proof.epsR ℝ q5 q348) rfl
                                                   have q484 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 1741445⟩) (⟨83333, 0, 1741445⟩) (@Cash.Proof.epsR ℝ q5 q473) rfl
                                                   have q485 := Cash.Proof.mulL _ _ _ _ _ _ q483 q484 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q486 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q466 q469) (Cash.Proof.heqMul _ _ _ q482 q485) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                     (@Cash.Proof.aj ℝ _ _ _))
                                                   let q488 := Cash.Proof.node (Cash.Proof.node q201 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q277
                                                   have q489 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q201
                                                   have q490 := @Cash.Proof.cLeaf ℝ q5 q200 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q491 := Cash.Proof.both _ _ _ _ _ _ _ q490 q23 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q492 := Cash.Proof.left0 _ _ _ _ _ q491 (@Cash.Proof.azl ℝ q5 q294)
                                                   have q493 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q7 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q199) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q275) q96 q489 q492
                                                   have q494 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q495 := Cash.Proof.mLeaf _ _ _ (⟨50000, 0, 0⟩) (⟨4, 0, 0⟩) (⟨200000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q90) rfl
                                                   have q496 := Cash.Proof.mulL _ _ _ _ _ _ q494 q495 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q497 := @Cash.L.weaken ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000, 0, 0⟩ q90)) 1 3 rfl q227
                                                   have q498 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q496 q497
                                                   have q500 := fun (q487 : Cash.L.D q488 3) => have q499 := (Cash.L.negD _ _ _ (@Cash.Proof.both ℝ _ _ q277 _ q294 _ _ _ (@Cash.Proof.both ℝ _ q201 _ _ _ _ _ _ q260 q49
                                                     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q297 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q487 :); (Cash.L.orClash _ _ _ _ q493 q498 q499 :)
                                                   have q501 := @Cash.L.unpackD ℝ q5 q488 Cash.Proof.Kind.eq (Cash.L.refute _ _ q500)
                                                   have q502 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨83333, 0, 1741445⟩) (⟨0, 83333, 1741445⟩) (@Cash.Proof.epsR ℝ q5 q276) rfl
                                                   have q503 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 1741445⟩) (⟨83333, 0, 1741445⟩) (@Cash.Proof.epsR ℝ q5 q200) rfl
                                                   have q504 := Cash.Proof.mulL _ _ _ _ _ _ q503 q60 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q505 := Cash.Proof.leaf ⟨83333, 0, 1741445⟩ q200
                                                   let q506 := Cash.Proof.leaf ⟨0, 83333, 1741445⟩ q276
                                                   have q507 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q505 (Cash.Proof.leaf ⟨83333, 0, 1741445⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q506
                                                   have q508 := Cash.Proof.heqMul _ _ _ q501 (Cash.Proof.mulL _ _ _ _ _ _ q504 q502 q507)
                                                   let q510 := Cash.Proof.node q162 (Cash.Proof.node q481 q399)
                                                   have q511 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ q154 _ q162 (@Cash.Proof.normAtom ℝ q5 q154) (@Cash.Proof.normAtom ℝ q5 (log q154)))
                                                     (@Cash.L.linkGiven ℝ _ _ _ _ q481 (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast k)) (@Cash.Proof.normAtom ℝ q5 (Nat.cast k)) (@Cash.Proof.normAtom ℝ q5 q66))
                                                     (@Cash.Proof.normAtom ℝ q5 (log (Nat.cast k)⁻¹))) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q318) q287 (@Cash.Proof.aj ℝ q5 q162 q481)
                                                     (@Cash.Proof.both ℝ _ _ _ q162 q481 _ q383 q383 q160 (@Cash.Proof.left0 ℝ _ _ q383 q481 _ q383 q479 (@Cash.Proof.azl ℝ _ q383)) (@Cash.Proof.azl ℝ _ q383))
                                                   have q513 := fun (q509 : Cash.L.D q510 3) => Cash.L.orClash _ _ _ _ q511 (@Cash.L.weaken ℝ _ q318 1 3 rfl q319) (@Cash.L.negD ℝ _ q510 _ 3 (@Cash.Proof.both ℝ _ q162 _ _ _ _ _ _ q156
                                                     (@Cash.Proof.both ℝ _ q481 q399 _ q383 _ _ _ q474 q388 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q509)
                                                   have q514 := @Cash.L.unpackD ℝ q5 q510 Cash.Proof.Kind.eq (Cash.L.refute _ _ q513)
                                                   have q515 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 83333, 1741445⟩) (⟨0, 83333, 1741445⟩) (@Cash.Proof.epsR ℝ q5 q155) rfl
                                                   have q516 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 83333, 1741445⟩) (⟨0, 83333, 1741445⟩) (@Cash.Proof.epsR ℝ q5 q473) rfl
                                                   have q517 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 83333, 1741445⟩) (⟨83333, 0, 1741445⟩) (@Cash.Proof.epsR ℝ q5 q372) rfl
                                                   have q518 := Cash.Proof.mulL _ _ _ _ _ _ q516 q517 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q519 := Cash.Proof.leaf ⟨0, 83333, 1741445⟩ q155
                                                   let q520 := Cash.Proof.leaf ⟨0, 83333, 1741445⟩ q473
                                                   let q521 := Cash.Proof.leaf ⟨83333, 0, 1741445⟩ q372
                                                   have q522 := @Cash.Proof.aj ℝ q5 q519 (Cash.Proof.node q520 q521)
                                                   have q523 := Cash.Proof.heqMul _ _ _ q514 (Cash.Proof.mulL _ _ _ _ _ _ q515 q518 q522)
                                                   have q524 := Cash.Proof.hadd _ _ _ _ _ q508 q523 (@Cash.Proof.both ℝ _ _ q506 q519 _ _ _ _ (@Cash.Proof.left1 ℝ _ q505 _ q519 _ _ (@Cash.Proof.ajs ℝ _ _ q519) (@Cash.Proof.aj ℝ _ q505 _))
                                                     (@Cash.Proof.right1 ℝ _ q520 q521 q506 _ _ (@Cash.Proof.aj ℝ _ q506 q521) (@Cash.Proof.aj ℝ _ q520 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                   have q525 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t) (@Cash.Proof.normAtom ℝ q5 (log (Nat.cast k))) (@Cash.Proof.aj ℝ q5 q178 q349)
                                                   have q526 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q151) rfl
                                                   have q527 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q348) rfl
                                                   have q528 := Cash.Proof.mulR _ _ _ _ _ _ q526 q527 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q529 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 20) q525 q528
                                                   have q530 := @Cash.Proof.cLeaf ℝ q5 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q531 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q530
                                                   have q532 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨20, 0, 0⟩ q348) q41
                                                   have q533 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨20, 0, 0⟩ q151) (Cash.Proof.node (Cash.Proof.leaf ⟨20, 0, 0⟩ q348) q41)
                                                   have q534 := Cash.Proof.normSub _ _ _ _ _ q529 q531 (Cash.Proof.left1 _ _ _ _ _ q532 q533)
                                                   have q535 := And.right (Cash.L.Rules.exp (20 * (t + log (Nat.cast k))))
                                                   have q536 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q534 q535
                                                   have q537 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q151) rfl
                                                   have q538 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q348) rfl
                                                   have q539 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 19⟩) (⟨0, 1, 19⟩) (@Cash.Proof.epsR ℝ q5 q40) rfl
                                                   have q540 := Cash.Proof.mulL _ _ _ _ _ _ q538 q539 (@Cash.Proof.aj ℝ _ q349 _)
                                                   let q541 := Cash.Proof.node q349 (Cash.Proof.leaf ⟨0, 1, 19⟩ q40)
                                                   have q542 := Cash.Proof.mulL _ _ _ _ _ _ q537 q540 (@Cash.Proof.aj ℝ q5 q178 q541)
                                                   have q543 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 19⟩) rfl) q542 (Cash.L.packD _ _ q536)
                                                   have q544 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q178 q541) Cash.Proof.Kind.eq q543
                                                   have q545 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 833330, 870722⟩) (⟨0, 833330, 870722⟩) (@Cash.Proof.epsR ℝ q5 q151) rfl
                                                   have q546 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 833330, 870722⟩) (⟨0, 833330, 870722⟩) (@Cash.Proof.epsR ℝ q5 q348) rfl
                                                   have q547 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 19⟩) (⟨0, 833330, 870722⟩) (⟨83333, 0, 1741445⟩) (@Cash.Proof.epsR ℝ q5 q40) rfl
                                                   have q548 := Cash.Proof.mulL _ _ _ _ _ _ q546 q547 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q549 := Cash.Proof.leaf ⟨0, 833330, 870722⟩ q151
                                                   let q550 := Cash.Proof.leaf ⟨0, 833330, 870722⟩ q348
                                                   let q551 := Cash.Proof.leaf ⟨83333, 0, 1741445⟩ q40
                                                   have q552 := @Cash.Proof.aj ℝ q5 q549 (Cash.Proof.node q550 q551)
                                                   have q553 := Cash.Proof.heqMul _ _ _ q544 (Cash.Proof.mulL _ _ _ _ _ _ q545 q548 q552)
                                                   let q554 := Cash.Proof.node q519 q549
                                                   have q555 := @Cash.Proof.aj ℝ q5 q554 (Cash.Proof.leaf ⟨83333, 0, 1741445⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q556 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q519 q549) q555
                                                   let q557 := Cash.Proof.node q554 (Cash.Proof.leaf ⟨83333, 0, 1741445⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q558 := Cash.Proof.left1 _ _ _ _ _ q556 (@Cash.Proof.aj ℝ q5 q505 q557)
                                                   let q559 := Cash.Proof.node q506 q521
                                                   let q560 := Cash.Proof.node q550 q520
                                                   let q561 := Cash.Proof.node q559 q551
                                                   have q562 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q520 q550) (@Cash.Proof.aj ℝ q5 q559 q551) (@Cash.Proof.aj ℝ q5 q560 q561)
                                                   let q563 := Cash.Proof.node q560 q561
                                                   have q564 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q505 q557) q563
                                                   have q565 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q524 q553 (Cash.Proof.both _ _ _ _ _ _ _ q558 q562 q564)
                                                   have q566 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                                                   have q567 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                   have q568 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q569 := Cash.L.log2Lower _ _ q7 (Cash.Proof.left0 _ _ _ _ _ q567 q568)
                                                   have q570 := Cash.Proof.both _ _ _ _ _ _ _ q567 q49 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q571 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q572 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q15 rfl
                                                   have q573 := Cash.Proof.mulL _ _ _ _ _ _ q571 q572 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q574 := Cash.L.posScaleD _ _ _ 2 q566 q573 (Cash.L.negD _ _ 1 q570 (Cash.L.packD _ _ q569))
                                                   have q575 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                   have q576 := Cash.Proof.both _ _ _ _ _ _ _ q170 q575 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q577 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q576 q574)
                                                   have q578 := @Cash.Proof.hpos ℝ q5 (⟨44081132999528084121937, 0, 29024099999999⟩) rfl
                                                   have q579 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨44081132999528084121937, 0, 29024099999999⟩) (⟨0, 44081132999528084121937, 29024099999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q580 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨44081132999528084121937, 0, 29024099999999⟩) (⟨3815737921593629, 0, 1741445⟩) q15 rfl
                                                   have q581 := Cash.Proof.mulL _ _ _ _ _ _ q579 q580 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q582 := @Cash.Proof.ajs ℝ q5 q505 (Cash.Proof.leaf ⟨0, 44081132999528084121937, 29024099999999⟩ Cash.Proof.eps)
                                                   have q583 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨83333, 0, 1741445⟩) (⟨3815737921593629, 0, 1741445⟩)
                                                     (⟨1907868960838481, 0, 870722⟩) rfl
                                                   have q584 := @Cash.Proof.aj ℝ q5 q554 (Cash.Proof.leaf ⟨1907868960838481, 0, 870722⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   let q585 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 44081132999528084121937, 29024099999999⟩ Cash.Proof.eps) q505
                                                   let q586 := Cash.Proof.node q554 (Cash.Proof.leaf ⟨1907868960838481, 0, 870722⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q587 := Cash.Proof.both _ _ _ _ _ _ _ q582 (Cash.Proof.left1 _ _ _ _ _ q583 q584) (@Cash.Proof.aj ℝ q5 q585 q586)
                                                   have q588 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q585 q586) q563
                                                   have q589 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q565 (Cash.Proof.hmul _ _ _ _ _ q577 q578 q581) (Cash.Proof.left0 _ _ _ _ _ q587 q588)
                                                   have q590 := @Cash.Proof.aLeaf ℝ q5 q348 (⟨83333, 0, 1741445⟩) (⟨0, 833330, 870722⟩) (⟨0, 1583327, 1741445⟩) rfl
                                                   have q591 := @Cash.Proof.cLeaf ℝ q5 q473 (⟨83333, 0, 1741445⟩) (⟨0, 83333, 1741445⟩) rfl
                                                   have q592 := Cash.Proof.both _ _ _ _ _ _ _ q590 q591 (@Cash.Proof.azr ℝ _ _)
                                                   let q593 := Cash.Proof.leaf ⟨0, 83333, 1741445⟩ q273
                                                   let q594 := Cash.Proof.leaf ⟨0, 1583327, 1741445⟩ q348
                                                   have q595 := Cash.Proof.left1 _ _ _ _ _ q592 (@Cash.Proof.aj ℝ q5 q593 q594)
                                                   let q596 := Cash.Proof.node q593 q594
                                                   have q597 := Cash.Proof.right0 _ _ _ _ _ q595 (@Cash.Proof.aj ℝ q5 q596 q561)
                                                   let q598 := Cash.Proof.leaf ⟨0, 83333, 1741445⟩ q371
                                                   have q599 := @Cash.Proof.ajs ℝ q5 q598 (Cash.Proof.leaf ⟨1907868960838481, 0, 870722⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   let q600 := Cash.Proof.node (Cash.Proof.leaf ⟨1907868960838481, 0, 870722⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q598
                                                   have q601 := Cash.Proof.right1 _ _ _ _ _ q599 (@Cash.Proof.aj ℝ q5 q554 q600)
                                                   let q602 := Cash.Proof.node q554 q600
                                                   have q603 := Cash.Proof.right1 _ _ _ _ _ q601 (@Cash.Proof.aj ℝ q5 q585 q602)
                                                   have q604 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q585 q602) (Cash.Proof.node q596 q561)
                                                   have q605 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q486 q589 (Cash.Proof.both _ _ _ _ _ _ _ q603 q597 q604)
                                                   have q606 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨44081132999528084121937, 0, 29024099999999⟩) (⟨0, 44081132999528084121937, 29024099999999⟩) rfl
                                                   have q607 := @Cash.Proof.cLeaf ℝ q5 q200 (⟨0, 83333, 1741445⟩) (⟨83333, 0, 1741445⟩) rfl
                                                   have q608 := Cash.Proof.both _ _ _ _ _ _ _ q606 q607 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q609 := @Cash.Proof.cLeaf ℝ q5 q155 (⟨83333, 0, 1741445⟩) (⟨0, 83333, 1741445⟩) rfl
                                                   have q610 := @Cash.Proof.cLeaf ℝ q5 q151 (⟨833330, 0, 870722⟩) (⟨0, 833330, 870722⟩) rfl
                                                   have q611 := @Cash.Proof.both ℝ _ q167 (Cash.Proof.leaf ⟨833330, 0, 870722⟩ q151) q519 q549 Cash.Proof.z Cash.Proof.z Cash.Proof.z q609 q610 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q612 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1907868961709204, 870722⟩) (⟨1907868960838481, 0, 870722⟩)
                                                     (⟨0, 1, 0⟩) rfl
                                                   have q613 := @Cash.Proof.cLeaf ℝ q5 q371 (⟨83333, 0, 1741445⟩) (⟨0, 83333, 1741445⟩) rfl
                                                   have q614 := Cash.Proof.both _ _ _ _ _ _ _ q612 q613 (@Cash.Proof.azr ℝ _ _)
                                                   have q615 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q616 := Cash.Proof.both _ _ _ _ _ _ _ q608 (Cash.Proof.both _ _ _ _ _ _ _ q611 q614 q615) q615
                                                   have q617 := @Cash.Proof.cLeaf ℝ q5 q276 (⟨83333, 0, 1741445⟩) (⟨0, 83333, 1741445⟩) rfl
                                                   have q618 := @Cash.Proof.cLeaf ℝ q5 q372 (⟨0, 83333, 1741445⟩) (⟨83333, 0, 1741445⟩) rfl
                                                   have q619 := @Cash.Proof.both ℝ _ q342 q413 q506 q521 Cash.Proof.z Cash.Proof.z Cash.Proof.z q617 q618 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q620 := @Cash.Proof.cLeaf ℝ q5 q40 (⟨0, 83333, 1741445⟩) (⟨83333, 0, 1741445⟩) rfl
                                                   have q621 := @Cash.Proof.both ℝ _ q419 q62 q559 q551 Cash.Proof.z Cash.Proof.z Cash.Proof.z q619 q620 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q622 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q623 := @Cash.Proof.cLeaf ℝ q5 q273 (⟨83333, 0, 1741445⟩) (⟨0, 83333, 1741445⟩) rfl
                                                   have q624 := @Cash.Proof.cLeaf ℝ q5 q348 (⟨1583327, 0, 1741445⟩) (⟨0, 1583327, 1741445⟩) rfl
                                                   have q625 := Cash.Proof.both _ _ _ _ _ _ _ q623 q624 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q626 := Cash.Proof.both _ _ _ _ _ _ _ q625 (Cash.Proof.left0 _ _ _ _ _ q621 q622) q622
                                                   have q627 := Cash.Proof.both _ _ _ _ _ _ _ q616 q626 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q630 := fun (q1 : ¬2 * h / d ≤ q4 / 2) => have q111 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q110 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q118 := (Cash.L.posScaleD _ _ _ 1
                                                     (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 199999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q112 q116 q117) (Cash.L.packD _ _ q111) :); have q122 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5
                                                     (⟨200000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q75 q120 q121) q118 :); have q134 := (fun (q65 : Cash.L.D (Cash.Proof.node q39 (Cash.Proof.leaf ⟨0, 1, 0⟩ q74)) 5) =>
                                                     Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q73) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q37) q125 q128 _ _ _ 6 q81 q129 q122
                                                     (Cash.L.negD _ _ _ q132 q65) (@Eq.refl Bool true) :); have q135 := (@Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q38) q127) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q132
                                                     (Cash.L.refute _ _ q134)) :); have q139 := (Cash.Proof.hmul _ _ _ _ _ q135 (@Cash.Proof.hpos ℝ q5 (⟨83333, 0, 1741445⟩) rfl) q138 :);
                                                     have q140 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q64 q139 (@Cash.Proof.left0 ℝ _ _ q62 _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q38 _ _
                                                     (@Eq.refl Bool true)) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ q62)) :); have q148 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _
                                                     (Cash.Proof.hmul _ _ _ _ _ q30 q31 q34) q140 (Cash.Proof.right0 _ _ _ _ _ q146 q147) :); have q457 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q148 q439
                                                     (Cash.Proof.both _ _ _ _ _ _ _ q450 q455 q456) :); have q628 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q457 q605 q627 :);
                                                     have q629 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q21 q628 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q49 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                                     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q629 :)
                                                   exact Classical.byContradiction q630)
    have : 2 ≤ exp (20*(t + log k)) := by (set_option backward.isDefEq.respectTransparency false in
                                           have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
                                           let qq4 := rexp (20 * (t + log (Nat.cast k)))
                                           let qq6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                           let qq7 := Cash.Proof.pre (log qq4) 1 Cash.Proof.eps
                                           let qq8 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq7)
                                           have qq9 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                           have qq10 := And.left (Cash.L.Rules.exp (20 * (t + log (Nat.cast k))))
                                           have qq11 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ qq4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                             (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) qq10
                                           have qq12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                           have qq13 := @Cash.L.topD ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                           have qq14 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq6 (⟨2, 0, 0⟩) rfl) qq12 qq13
                                           have qq15 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq4 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have qq16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq4) qq15
                                           have qq17 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq4 1 Cash.Proof.eps))
                                           have qq18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ qq6 2) qq16 qq17
                                           have qq20 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                           have qq21 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre qq4 1 Cash.Proof.eps)
                                           have qq22 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq21 (@Eq.refl Bool true)
                                           have qq23 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre qq4 1 Cash.Proof.eps))
                                           have qq25 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have qq26 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq4 1 Cash.Proof.eps) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                           have qq27 := Cash.Proof.both _ _ _ _ _ _ _ qq25 qq26 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                           have qq28 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                           have qq29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) qq21 rfl
                                           have qq30 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 1 Cash.Proof.eps))
                                           have qq32 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq4) (@Cash.Proof.normAtom ℝ _ _)
                                           have qq33 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have qq34 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 1 Cash.Proof.eps))
                                           have qq35 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have qq36 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq7)
                                           have qq37 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have qq38 := @Cash.Proof.cLeaf ℝ qq6 qq7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have qq39 := Cash.Proof.both _ _ _ _ _ _ _ qq37 qq38 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                           let qq43 := Cash.Proof.pre t 1 Cash.Proof.eps
                                           have qq44 := @Cash.Proof.cLeaf ℝ qq6 qq43 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                                           have qq45 := Cash.Proof.both _ _ _ _ _ _ _ qq25 qq44 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                           have qq46 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                           have qq47 := @Cash.Proof.cLeaf ℝ qq6 qq43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have qq48 := Cash.Proof.both _ _ _ _ _ _ _ qq46 qq47 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                           have qq49 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                           have qq50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq6 32) qq49
                                           have qq51 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq43) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                           have qq52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 t) qq50 qq51
                                           have qq53 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq52 ht
                                           have qq54 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                           have qq55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ qq6 qq43) rfl
                                           have qq56 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 31⟩ qq43)
                                           have qq57 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq54 qq55 qq56) (Cash.L.negD _ _ 5 qq48 (Cash.L.packD _ _ qq53))
                                           have qq58 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ qq43)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ qq45 qq57)
                                           have qq59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨640, 0, 0⟩) (⟨0, 640, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                           have qq60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨640, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq43) rfl
                                           have qq61 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 640, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨20, 0, 0⟩ qq43)
                                           have qq62 := Cash.Proof.hmul _ _ _ _ _ qq58 (@Cash.Proof.hpos ℝ qq6 (⟨640, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq59 qq60 qq61)
                                           have qq63 := @Cash.Proof.hpos ℝ qq6 (⟨50000000, 0, 34657358⟩) rfl
                                           have qq64 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                           have qq65 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have qq66 := Cash.L.log2Lower _ _ qq9 (Cash.Proof.left0 _ _ _ _ _ qq64 qq65)
                                           have qq67 := Cash.Proof.both _ _ _ _ _ _ _ qq64 qq37 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                           have qq68 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                           have qq69 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                           have qq70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) qq69 rfl
                                           have qq71 := Cash.Proof.mulL _ _ _ _ _ _ qq68 qq70 (@Cash.Proof.aj ℝ _ _ _)
                                           have qq72 := Cash.L.posScaleD _ _ _ 2 qq63 qq71 (Cash.L.negD _ _ 1 qq67 (Cash.L.packD _ _ qq66))
                                           have qq73 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                           have qq74 := Cash.Proof.both _ _ _ _ _ _ _ qq25 qq73 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                           have qq75 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq74 qq72)
                                           have qq76 := @Cash.Proof.hpos ℝ qq6 (⟨2215668710899632879, 0, 49999999⟩) rfl
                                           have qq77 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2215668710899632879, 0, 49999999⟩) (⟨0, 2215668710899632879, 49999999⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                           have qq78 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨2215668710899632879, 0, 49999999⟩) (⟨63930685281, 0, 0⟩) qq69 rfl
                                           have qq79 := Cash.Proof.mulL _ _ _ _ _ _ qq77 qq78 (@Cash.Proof.aj ℝ _ _ _)
                                           have qq80 := @Cash.Proof.aLeaf ℝ qq6 Cash.Proof.eps (⟨0, 640, 0⟩) (⟨0, 2215668710899632879, 49999999⟩) (⟨0, 2215668742899632879, 49999999⟩) rfl
                                           have qq81 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨20, 0, 0⟩ qq43) (Cash.Proof.leaf ⟨63930685281, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have qq82 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 2215668742899632879, 49999999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨20, 0, 0⟩ qq43) (Cash.Proof.leaf ⟨63930685281, 0, 0⟩
                                             (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                           have qq83 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq62 (Cash.Proof.hmul _ _ _ _ _ qq75 qq76 qq79) (Cash.Proof.both _ _ _ _ _ _ _ qq80 qq81 qq82)
                                           have qq84 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq43) rfl
                                           have qq85 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (log (Nat.cast k)) 1 Cash.Proof.eps)
                                           have qq86 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) qq85 rfl
                                           have qq87 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 19⟩) (⟨0, 1, 19⟩) (@Cash.Proof.epsR ℝ qq6 qq7) rfl
                                           have qq88 := Cash.Proof.mulL _ _ _ _ _ _ qq86 qq87 (@Cash.Proof.aj ℝ _ _ _)
                                           let qq89 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (Nat.cast k)) 1 Cash.Proof.eps)
                                           have qq90 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq43) (Cash.Proof.node qq89 (Cash.Proof.leaf ⟨0, 1, 19⟩ qq7))
                                           have qq91 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq43) qq89
                                           have qq92 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 t) (@Cash.Proof.normAtom ℝ qq6 (log (Nat.cast k))) qq91
                                           have qq93 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq43) rfl
                                           have qq94 := @Cash.Proof.epsL ℝ qq6 (Cash.Proof.pre (log (Nat.cast k)) 1 Cash.Proof.eps)
                                           have qq95 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) qq94 rfl
                                           have qq96 := Cash.Proof.mulR _ _ _ _ _ _ qq93 qq95 (@Cash.Proof.aj ℝ _ _ _)
                                           have qq97 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq6 20) qq92 qq96
                                           have qq98 := @Cash.Proof.cLeaf ℝ qq6 qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have qq99 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) qq98
                                           have qq100 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨20, 0, 0⟩ (Cash.Proof.pre (log (Nat.cast k)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq7)
                                           have qq101 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨20, 0, 0⟩ qq43) (Cash.Proof.node (Cash.Proof.leaf ⟨20, 0, 0⟩ (Cash.Proof.pre (log (Nat.cast k)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                             ⟨0, 1, 0⟩ qq7))
                                           have qq102 := Cash.Proof.normSub _ _ _ _ _ qq97 qq99 (Cash.Proof.left1 _ _ _ _ _ qq100 qq101)
                                           have qq103 := And.right (Cash.L.Rules.exp (20 * (t + log (Nat.cast k))))
                                           have qq104 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq102 qq103
                                           have qq105 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 19⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq84 qq88 qq90) (Cash.L.packD _ _ qq104)
                                           have qq106 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq43) (Cash.Proof.node qq89 (Cash.Proof.leaf ⟨0, 1, 19⟩ qq7))) Cash.Proof.Kind.eq qq105
                                           have qq107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20, 0⟩) (⟨0, 20, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq43) rfl
                                           have qq108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20, 0⟩) (⟨0, 20, 0⟩) qq85 rfl
                                           have qq109 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 19⟩) (⟨0, 20, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq7) rfl
                                           have qq110 := Cash.Proof.mulL _ _ _ _ _ _ qq108 qq109 (@Cash.Proof.aj ℝ _ _ _)
                                           have qq111 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 20, 0⟩ qq43) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 20, 0⟩ (Cash.Proof.pre (log (Nat.cast k)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                             ⟨1, 0, 0⟩ qq7))
                                           have qq112 := Cash.Proof.heqMul _ _ _ qq106 (Cash.Proof.mulL _ _ _ _ _ _ qq107 qq110 qq111)
                                           have qq114 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq6 (Nat.cast k)) (@Cash.Proof.normAtom ℝ qq6 (log (Nat.cast k)))
                                           have qq115 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           let qq116 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
                                           have qq117 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq116)
                                           have qq118 := @Cash.L.topD ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq116)
                                           have qq119 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 0⟩) rfl)
                                           have qq120 := @Cash.Proof.cLeaf ℝ qq6 qq116 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have qq121 := Cash.Proof.both _ _ _ _ _ _ _ qq25 qq120 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                           have qq122 := @Cash.Proof.cLeaf ℝ qq6 qq116 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have qq123 := Cash.Proof.both _ _ _ _ _ _ _ qq115 qq122 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                           have qq124 := @Cash.Proof.sendCmp ℝ qq6 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 1 k hk
                                           have qq125 := Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (Nat.cast k)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normNat ℝ _ 1) qq25)
                                             (@Cash.Proof.ajs ℝ _ _ _)) qq124
                                           have qq126 := Cash.L.negD _ _ 6 qq121 (Cash.L.negD _ _ 5 qq123 (Cash.L.packD _ _ qq125))
                                           have qq128 := fun (qq113 : Cash.L.D qq89 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq114 (@Cash.L.linkOne ℝ qq6 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ qq115 qq117)
                                             (@Cash.Proof.azr ℝ qq6 qq89) _ 1 5 _ qq118 qq119 qq126 qq113 rfl
                                           have qq129 := @Cash.L.unpackD ℝ qq6 qq89 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq128)
                                           have qq130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) qq85 rfl
                                           have qq131 := Cash.Proof.hmul _ _ _ _ _ qq129 (@Cash.Proof.hpos ℝ qq6 (⟨20, 0, 0⟩) rfl) qq130
                                           have qq132 := @Cash.Proof.hpos ℝ qq6 (⟨100000000, 0, 69314718⟩) rfl
                                           have qq133 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                           have qq134 := Cash.L.log2Upper _ _ qq9 (Cash.Proof.left1 _ _ _ _ _ qq35 qq133)
                                           have qq135 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                           have qq136 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) qq69 rfl
                                           have qq137 := Cash.Proof.mulL _ _ _ _ _ _ qq135 qq136 (@Cash.Proof.aj ℝ _ _ _)
                                           have qq138 := Cash.L.posScaleD _ _ _ 1 qq132 qq137 (Cash.L.packD _ _ qq134)
                                           have qq139 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq138
                                           have qq140 := @Cash.Proof.hpos ℝ qq6 (⟨2215668742899632879, 0, 49999999⟩) rfl
                                           have qq141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2215668742899632879, 0, 49999999⟩) (⟨2215668742899632879, 0, 49999999⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                           have qq142 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨2215668742899632879, 0, 49999999⟩) (⟨0, 63930685282, 0⟩) qq69 rfl
                                           have qq143 := Cash.Proof.mulL _ _ _ _ _ _ qq141 qq142 (@Cash.Proof.aj ℝ _ _ _)
                                           have qq144 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq131 (Cash.Proof.hmul _ _ _ _ _ qq139 qq140 qq143) (@Cash.Proof.ajs ℝ _ _ _)
                                           have qq145 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq112 qq144 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                             (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) qq36) (@Cash.Proof.aj ℝ _ _ _))
                                           have qq146 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 2215668742899632879, 49999999⟩) (⟨2215668742899632879, 0, 49999999⟩) rfl
                                           have qq147 := @Cash.Proof.cLeaf ℝ qq6 qq43 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
                                           have qq148 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨63930685281, 0, 0⟩) (⟨0, 63930685282, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have qq149 := Cash.Proof.both _ _ _ _ _ _ _ qq147 qq148 (@Cash.Proof.azl ℝ _ _)
                                           have qq150 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have qq151 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq7)
                                           have qq152 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ qq146 qq149 qq150) qq151
                                           have qq153 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq83 qq145 qq152
                                           have qq155 := fun (qq1 : ¬2 ≤ qq4) => have qq19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq18 (Cash.Proof.negLE _ _ _ qq1) :); have qq24 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq6
                                             (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq20 qq22 qq23) (Cash.L.packD _ _ qq19) :); have qq31 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ qq6 (⟨2, 0, 0⟩) rfl)
                                             (Cash.Proof.mulL _ _ _ _ _ _ qq28 qq29 qq30) (Cash.L.negD _ _ _ qq27 qq24) :); have qq41 := (fun (qq5 : Cash.L.D qq8 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq32 qq9
                                             (Cash.Proof.left0 _ _ _ _ _ qq33 qq34) (Cash.Proof.left0 _ _ _ _ _ qq35 qq36) 1 _ _ 5 (Cash.L.packD _ _ qq11) qq14 qq31 (Cash.L.negD _ _ _ qq39 qq5) (@Eq.refl Bool true) :);
                                             have qq42 := (@Cash.L.unpackD ℝ qq6 qq8 Cash.Proof.Kind.gt (Cash.L.refute _ _ qq41) :); have qq154 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq42 qq153 qq39 :); (Cash.Proof.hfalse qq154 :)
                                           exact Classical.byContradiction qq155)
    (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq3 := 2 * h / d
     have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
     let qq5 := rexp (20 * (t + log (Nat.cast k)))
     let qq6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have qq7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have qq8 := @Cash.Rules.div_rule ℝ qq6 ((10 ^ 5 : ℝ) :) (Nat.cast k)
     have qq9 := @Cash.Proof.normPowOne _ qq6 _ _ (@Cash.Proof.normNat ℝ qq6 10)
     have qq10 := @Cash.Proof.mLeaf _ qq6 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
     have qq11 := @Cash.Proof.mLeaf _ qq6 _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
     have qq12 := @Cash.Proof.powDouble _ qq6 _ _ _ _ (@Cash.Proof.powDouble _ qq6 _ _ _ _ qq9 qq10) qq11
     have qq13 := @Cash.Proof.mLeaf _ qq6 _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
     have qq14 := @Cash.Proof.powSucc _ qq6 _ _ _ _ _ qq12 (@Cash.Proof.normNat ℝ qq6 10) qq13
     let qq15 : ℝ := Cash.Proof.pre (Nat.cast k)⁻¹ (nat_lit 1) Cash.Proof.eps
     have qq16 := @Cash.Proof.mLeaf _ qq6 _ _ _ (⟨100000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq15) rfl
     have qq17 := @Cash.Proof.normMul _ qq6 _ _ _ _ _ qq14 (@Cash.Proof.normAtom ℝ qq6 ((Nat.cast k)⁻¹)) qq16
     have qq18 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨100000, 0, 0⟩ qq15)
     have qq19 := @Cash.Proof.normAdd _ qq6 _ _ _ _ _ (@Cash.Proof.normNat ℝ qq6 2) (Eq.trans qq8 qq17) qq18
     have qq20 := @Cash.Proof.mLeaf _ qq6 _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
     have qq21 := @Cash.Proof.mLeaf _ qq6 _ _ _ (⟨2, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨200000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq15) rfl
     have qq22 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨200000, 0, 0⟩ qq15)
     have qq23 := @Cash.Proof.mulR _ qq6 _ _ _ _ _ _ qq20 qq21 qq22
     have qq24 := @Cash.Proof.normMul _ qq6 _ _ _ _ _ (@Cash.Proof.normNat ℝ qq6 2) qq19 qq23
     let qq25 := 0.001 * radius t k
     let qq26 := qq25⁻¹
     let qq27 := Cash.Proof.pre qq26 (nat_lit 1) Cash.Proof.eps
     have qq28 := @Cash.Proof.mLeaf _ qq6 _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq27) (@Eq.refl Bool true)
     have qq29 := @Cash.Proof.preL _ qq6 ((Nat.cast k)⁻¹) _ _ _ 1 (@Cash.Proof.epsL ℝ qq6 qq27)
     have qq30 := @Cash.Proof.mLeaf _ qq6 _ _ _ (⟨200000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨200000, 0, 0⟩) qq29 (@Eq.refl Bool true)
     let qq31 := Cash.Proof.leaf { p := nat_lit 4, n := nat_lit 0, d := nat_lit 0 } qq27
     let qq32 := Cash.Proof.pre (Nat.cast k)⁻¹ (nat_lit 1) qq27
     let qq33 := Cash.Proof.leaf { p := nat_lit 200000, n := nat_lit 0, d := nat_lit 0 } qq32
     have qq34 := @Cash.Proof.mulL _ qq6 _ _ _ _ _ _ qq28 qq30 (@Cash.Proof.aj ℝ qq6 qq31 qq33)
     have qq35 := @Cash.Proof.normMul _ qq6 _ _ _ _ _ qq24 (@Cash.Proof.normAtom ℝ qq6 qq26) qq34
     have qq36 := Eq.trans (@Cash.Rules.div_rule ℝ qq6 (2 * h) qq25) qq35
     let qq37 : ℝ := Int.cast ⌊qq3⌋
     let qq38 := Cash.Proof.pre qq37 (nat_lit 1) Cash.Proof.eps
     have qq39 := @Cash.Proof.cLeaf ℝ qq6 qq38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq40 := @Cash.Proof.normNeg _ qq6 _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq37) qq39
     let qq41 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq38
     have qq42 := @Cash.Proof.aj ℝ qq6 qq31 (Cash.Proof.node qq33 qq41)
     have qq43 := @Cash.Proof.left1 _ qq6 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq33 qq41) qq42
     have qq44 := @Cash.Proof.normSub _ qq6 _ _ _ _ _ qq36 qq40 qq43
     have qq45 := @Cash.Proof.certify _ qq6 Cash.Proof.Kind.ge _ _ _ qq44 (And.left (Cash.Rules.realFloor qq3))
     let qq46 := max qq37 0
     have qq47 := Eq.trans (@Cash.Rules.castIntToNat ℝ qq6 ⌊qq3⌋) (@Cash.Proof.normAtom ℝ qq6 qq46)
     let qq48 := Cash.Proof.pre qq46 (nat_lit 1) Cash.Proof.eps
     let qq49 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq48
     have qq50 := @Cash.Proof.ajs ℝ qq6 qq49 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have qq51 := @Cash.Proof.normAdd _ qq6 _ _ _ _ _ (Eq.trans (Cash.Rules.realNFloor qq3) qq47) (@Cash.Proof.normNat ℝ qq6 1) qq50
     have qq52 := Eq.trans (@Cash.Rules.castNatAdd ℝ qq6 ⌊qq3⌋₊ 1) qq51
     let qq53 := Cash.Proof.pre qq5 (nat_lit 1) Cash.Proof.eps
     have qq54 := @Cash.Proof.cLeaf ℝ qq6 qq53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq55 := @Cash.Proof.normNeg _ qq6 _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq5) qq54
     let qq56 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq53
     have qq57 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq49) qq56
     have qq58 := @Cash.Proof.normSub _ qq6 _ _ _ _ _ qq52 qq55 qq57
     have qq60 := @Cash.Proof.mLeaf _ qq6 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
     have qq61 := @Cash.Proof.invConst _ qq6 _ _ _ (@Cash.Proof.normNat ℝ qq6 2) qq60
     have qq62 := @Cash.Proof.mLeaf _ qq6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq53) (@Eq.refl Bool true)
     let qq63 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq53
     let qq64 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } qq53
     have qq65 := @Cash.Proof.normMul ℝ qq6 qq5 ((2)⁻¹) qq63 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) qq64 (@Cash.Proof.normAtom ℝ qq6 qq5) qq61 qq62
     have qq66 := @Cash.Proof.cLeaf ℝ qq6 qq27 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have qq67 := @Cash.Proof.cLeaf ℝ qq6 qq32 (⟨200000, 0, 0⟩) (⟨0, 200000, 0⟩) rfl
     let qq68 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 4, d := nat_lit 0 } qq27
     let qq69 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 200000, d := nat_lit 0 } qq32
     have qq70 := @Cash.Proof.both ℝ qq6 qq31 qq33 qq68 qq69 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq66 qq67 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
     have qq71 := @Cash.Proof.aj ℝ qq6 qq68 (Cash.Proof.node qq69 qq64)
     have qq72 := @Cash.Proof.right1 _ qq6 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq64 qq69) qq71
     have qq73 := @Cash.Proof.normSub _ qq6 _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq6 qq5 2) qq65) (@Cash.Proof.normNeg _ qq6 _ _ _ qq36 qq70) qq72
     have qq74 := @Cash.Proof.certify _ qq6 Cash.Proof.Kind.ge _ _ _ qq73 q
     have qq76 := @Cash.Proof.cLeaf ℝ qq6 qq48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq77 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq48
     have qq78 := @Cash.Proof.normNeg ℝ qq6 qq46 qq49 qq77 (@Cash.Proof.normAtom ℝ qq6 qq46) qq76
     let qq79 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq38
     have qq80 := @Cash.Proof.normSub _ qq6 _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq37) qq78 (@Cash.Proof.ajs ℝ qq6 qq79 qq77)
     have qq82 := fun (qq75 : qq46 = qq37) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq80 qq75
     have qq84 := @Cash.Proof.normSub ℝ qq6 0 qq46 Cash.Proof.z qq77 qq77 (@Cash.Proof.normZero ℝ qq6) qq78 (@Cash.Proof.azl ℝ qq6 qq77)
     have qq86 := fun (qq83 : qq46 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq84 qq83
     have qq87 := And.right (And.right (@Cash.Rules.max_rule ℝ qq6 qq37 0))
     have qq89 := @Cash.Proof.aLeaf ℝ qq6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq90 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) qq49
     have qq91 := @Cash.Proof.right0 ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq49 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps) qq49) qq89 qq90
     have qq92 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) qq49) qq56
     have qq94 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have qq95 := @Cash.Proof.normNeg _ qq6 _ _ _ (@Cash.Proof.normNat ℝ qq6 2) qq94
     have qq96 := @Cash.Proof.ajs ℝ qq6 qq63 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
     have qq97 := @Cash.Proof.normSub ℝ qq6 qq5 2 qq63 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) qq63) (@Cash.Proof.normAtom ℝ qq6 qq5) qq95 qq96
     have qq98 := @Cash.Proof.certify _ qq6 Cash.Proof.Kind.ge _ _ _ qq97 this
     have qq99 := @Cash.Proof.left0 ℝ qq6 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) qq49 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) Cash.Proof.z qq49 qq94 (@Cash.Proof.azl ℝ qq6 qq49)
     have qq100 := @Cash.Proof.cLeaf ℝ qq6 qq53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq101 := @Cash.Proof.both ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) qq49) qq56 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) qq63 qq49 Cash.Proof.z qq49 qq99 qq100 (@Cash.Proof.azr ℝ qq6 qq49)
     have qq103 := @Cash.Proof.cLeaf ℝ qq6 qq48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let qq106 := Cash.Proof.node qq69 qq79
     have qq107 := @Cash.Proof.left0 _ qq6 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq69 qq79) (@Cash.Proof.aj ℝ qq6 qq106 qq64)
     let qq108 := Cash.Proof.node qq68 qq77
     have qq109 := @Cash.Proof.aj ℝ qq6 qq108 (Cash.Proof.node qq106 qq64)
     have qq110 := @Cash.Proof.both _ qq6 _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq68 qq77) qq107 qq109
     have qq112 := @Cash.Proof.mLeaf _ qq6 _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
     have qq113 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq64
     have qq114 := @Cash.Proof.mulL ℝ qq6 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) qq63 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq64 (Cash.Proof.node (Cash.Proof.leaf
       ⟨0, 1, 0⟩ Cash.Proof.eps) qq64) qq112 qq62 qq113
     have qq115 := @Cash.Proof.hmul _ qq6 _ _ _ _ _ qq98 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq114
     have qq116 := @Cash.Proof.ajs ℝ qq6 qq108 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have qq117 := @Cash.Proof.aLeaf ℝ qq6 qq53 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
     have qq118 := @Cash.Proof.left1 ℝ qq6 qq106 qq64 qq64 qq63 (Cash.Proof.node qq106 qq63) qq117 (@Cash.Proof.aj ℝ qq6 qq106 qq63)
     have qq119 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq108) (Cash.Proof.node qq106 qq63)
     have qq120 := @Cash.Proof.both _ qq6 _ _ _ _ _ _ _ qq116 qq118 qq119
     have qq122 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq123 := @Cash.Proof.right1 ℝ qq6 qq68 qq77 qq49 Cash.Proof.z qq68 qq76 (@Cash.Proof.azr ℝ qq6 qq68)
     have qq124 := @Cash.Proof.both ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq49 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq108 Cash.Proof.z qq68 qq68 qq122 qq123 (@Cash.Proof.azl ℝ qq6 qq68)
     have qq125 := @Cash.Proof.right1 ℝ qq6 qq106 qq63 qq56 Cash.Proof.z qq106 qq100 (@Cash.Proof.azr ℝ qq6 qq106)
     have qq126 := @Cash.Proof.both ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq49) qq56 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq108) (Cash.Proof.node qq106 qq63) qq68 qq106
       (Cash.Proof.node qq68 qq106) qq124 qq125 (@Cash.Proof.aj ℝ qq6 qq68 qq106)
     have qq128 := @Cash.Proof.cLeaf ℝ qq6 qq38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq129 := @Cash.Proof.both ℝ qq6 qq33 qq41 qq69 qq79 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq67 qq128 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
     have qq130 := @Cash.Proof.both ℝ qq6 qq31 (Cash.Proof.node qq33 qq41) qq68 qq106 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq66 qq129 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
     have qq132 := fun (qq1 : ¬Nat.cast (⌊qq3⌋₊ + 1) ≤ qq5) => have qq59 := (@Cash.Proof.certify _ qq6 Cash.Proof.Kind.gt _ _ _ qq58 (@Cash.Proof.negLE ℝ _ _ qq5 qq1) :); have qq93 := (@Cash.Proof.hadd _ qq6 _ _ _ _ _
       (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 0⟩) rfl) qq59 (@Cash.Proof.right0 _ qq6 _ _ _ _ _ qq91 qq92) :); have qq102 := (@Cash.Proof.hadd _ qq6 Cash.Proof.Kind.gt _ _ _ _ qq93 qq98 qq101 :); have qq105 := (fun
       (qq88 : Cash.Proof.Holds Cash.Proof.Kind.eq qq77) => have qq104 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq88 qq102 qq103 :); (Cash.Proof.hfalse qq104 :) :); have qq111 := (@Cash.Proof.hadd _ qq6 _ _ _ _ _ qq74
       (Or.resolve_right (Or.imp qq82 qq86 qq87) qq105) qq110 :); have qq121 := (@Cash.Proof.hadd _ qq6 Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq111 qq115 qq120 :);
       have qq127 := (@Cash.Proof.hadd _ qq6 _ Cash.Proof.Kind.ge _ _ _ qq59 qq121 qq126 :); have qq131 := (@Cash.Proof.hadd _ qq6 _ Cash.Proof.Kind.gt _ _ _ qq45 qq127 qq130 :); (@Cash.Proof.hfalse _ qq6 qq131 :)
     exact Classical.byContradiction qq132)
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_range] at hi
    change |_ - _| ≤ h
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := b i - log (Nat.cast k)
     let q3 := |q2|
     let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q6 := @Cash.Rules.div_rule ℝ q4 ((10 ^ 5 : ℝ) :) (Nat.cast k)
     have q7 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q4 10)
     have q8 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q9 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q10 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q7 q8) q9
     have q11 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q12 := Cash.Proof.powSucc _ _ _ _ _ q10 (@Cash.Proof.normNat ℝ q4 10) q11
     let q13 : ℝ := Cash.Proof.pre (Nat.cast k)⁻¹ 1 Cash.Proof.eps
     have q14 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q13) rfl
     have q15 := Cash.Proof.normMul _ _ _ _ _ q12 (@Cash.Proof.normAtom ℝ q4 ((Nat.cast k)⁻¹)) q14
     have q16 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (Eq.trans q6 q15) (@Cash.Proof.aj ℝ _ _ _)
     have q17 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q18 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨200000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q13) rfl
     have q19 := Cash.Proof.mulR _ _ _ _ _ _ q17 q18 (@Cash.Proof.aj ℝ _ _ _)
     have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) q16 q19
     let q21 := 0.001 * radius t k
     let q22 := q21⁻¹
     let q23 := Cash.Proof.pre q22 1 Cash.Proof.eps
     have q24 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q23) (@Eq.refl Bool true)
     have q25 := Cash.Proof.preL ((Nat.cast k)⁻¹) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q23)
     have q26 := Cash.Proof.mLeaf _ _ _ (⟨200000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨200000, 0, 0⟩) q25 (@Eq.refl Bool true)
     let q27 := Cash.Proof.leaf ⟨4, 0, 0⟩ q23
     let q28 := Cash.Proof.pre (Nat.cast k)⁻¹ 1 q23
     let q29 := Cash.Proof.leaf ⟨200000, 0, 0⟩ q28
     have q30 := Cash.Proof.mulL _ _ _ _ _ _ q24 q26 (@Cash.Proof.ajs ℝ q4 q27 q29)
     have q31 := Cash.Proof.normMul _ _ _ _ _ q20 (@Cash.Proof.normAtom ℝ _ _) q30
     have q32 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q33 := 2 * h / d
     let q34 : ℝ := Int.cast ⌊q33⌋
     let q35 := Cash.Proof.pre q34 1 Cash.Proof.eps
     have q36 := @Cash.Proof.cLeaf ℝ q4 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q34) q36
     have q38 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q29 q27) (Cash.Proof.leaf ⟨0, 1, 0⟩ q35)
     have q39 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) q31) q37 q38
     have q40 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q39 (And.left (Cash.Rules.realFloor q33))
     have q41 := Cash.Proof.normAdd _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.realNFloor q33) (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntToNat ℝ _ _) (@Cash.Proof.normAtom ℝ _ _))) (@Cash.Proof.normNat ℝ q4 1) (@Cash.Proof.ajs ℝ _ _ _)
     have q42 := Eq.trans (@Cash.Rules.castNatAdd ℝ q4 ⌊q33⌋₊ 1) q41
     have q43 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q44 : ℝ := Cash.Proof.pre (Nat.cast i) 1 Cash.Proof.eps
     have q45 := @Cash.Proof.cLeaf ℝ q4 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q46 := Cash.Proof.both _ _ _ _ _ _ _ q43 q45 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q47 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast i) Cash.Proof.eps) _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q46
     let q48 := max q34 0
     let q49 := Cash.Proof.pre q48 1 Cash.Proof.eps
     let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
     have q51 := @Cash.Proof.ajs ℝ q4 q50 (Cash.Proof.leaf ⟨0, 1, 0⟩ q44)
     let q52 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q44) q50
     have q53 := Cash.Proof.both _ _ _ _ _ _ _ q43 q51 (@Cash.Proof.azl ℝ q4 q52)
     have q54 := Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q42 q47 q53) (@Cash.Proof.sendGap ℝ _ ℕ _ i _ (@Eq.refl Bool true) hi)
     have q55 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q56 := @Cash.Proof.cLeaf ℝ q4 q13 (⟨100000, 0, 0⟩) (⟨0, 100000, 0⟩) rfl
     have q57 := Cash.Proof.both _ _ _ _ _ _ _ q55 q56 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     let q58 := Cash.Proof.pre q3 1 Cash.Proof.eps
     let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
     have q60 := @Cash.Proof.ajs ℝ q4 q59 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
     let q61 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q59
     let q62 := Cash.Proof.leaf ⟨0, 100000, 0⟩ q13
     have q63 := Cash.Proof.right0 _ _ _ _ _ q60 (@Cash.Proof.aj ℝ q4 q61 q62)
     have q64 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (Cash.Proof.normNeg _ _ _ q16 q57) q63
     have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000, 0⟩) (⟨1, 0, 1⟩) (⟨0, 50000, 0⟩) (@Cash.Proof.epsR ℝ q4 q13) rfl
     have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q58) (@Eq.refl Bool true)
     let q69 := Cash.Proof.leaf ⟨1, 0, 1⟩ q58
     have q70 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q69
     have q71 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q69) (Cash.Proof.leaf ⟨0, 50000, 0⟩ q13)
     have q72 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q67 q68 q70) q66 q71
     have q76 := fun (q74 : 0 < q22) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q22 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q22) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
       (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q74
     have q78 := @Cash.Rules.div_rule ℝ q4 (Nat.cast 1) ((10 ^ 3 : ℝ) :)
     have q79 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q4 10)
     have q80 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q81 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q79 q8) (@Cash.Proof.normNat ℝ q4 10) q80
     have q82 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q84 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 1) (Cash.Proof.invConst _ _ _ q81 q82) q83
     have q85 := Eq.trans (@Cash.Rules.decimalNeg ℝ q4 1 3) (Eq.trans q78 q84)
     let q86 := Cash.Proof.pre (radius t k) 1 Cash.Proof.eps
     have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsL ℝ q4 q86) rfl
     have q88 := Cash.Proof.normMul _ _ _ _ _ q85 (@Cash.Proof.normAtom ℝ q4 (radius t k)) q87
     have q89 := @Cash.Proof.cLeaf ℝ q4 q86 (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) rfl
     have q90 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (Cash.Proof.normNeg _ _ _ q88 q89) (@Cash.Proof.azl ℝ _ _)
     have q92 := fun (q77 : q21 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q90 q77
     have q93 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 q21))
     have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q86) rfl
     have q96 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q21 _ _ _ _ q88 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) d0
     have q97 := Cash.Proof.hmul _ _ _ _ _ q96 (@Cash.Proof.hpos ℝ q4 (⟨1000, 0, 0⟩) rfl) q95
     have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsR ℝ q4 q86) rfl
     have q99 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q97 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 999⟩) rfl) q98
     have q100 := @Cash.Proof.cLeaf ℝ q4 q86 (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
     have q102 := fun (q94 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 999⟩ q86)) => have q101 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q94 q99 q100 :); (Cash.Proof.hfalse q101 :)
     have q103 := Or.resolve_right (Or.imp q76 q92 (And.left q93)) q102
     have q104 := Cash.Proof.mLeaf _ _ _ (⟨0, 50000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 50000, 0⟩) q25 rfl
     have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q23) rfl
     have q106 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q23)
     have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q106 rfl
     let q108 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
     let q109 := Cash.Proof.pre q3 1 q23
     let q110 := Cash.Proof.leaf ⟨1, 0, 1⟩ q109
     have q111 := Cash.Proof.mulL _ _ _ _ _ _ q105 q107 (@Cash.Proof.aj ℝ q4 q108 q110)
     have q112 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q108 q110) (Cash.Proof.leaf ⟨0, 50000, 0⟩ q28)
     have q114 := Cash.Proof.mLeaf _ _ _ (⟨0, 50000, 0⟩) (⟨2, 0, 0⟩) (⟨0, 100000, 0⟩) (@Cash.Proof.epsR ℝ q4 q28) (@Eq.refl Bool true)
     have q115 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q23) (@Eq.refl Bool true)
     have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q109) (@Eq.refl Bool true)
     let q117 := Cash.Proof.leaf ⟨0, 2, 0⟩ q23
     let q118 := Cash.Proof.leaf ⟨1, 0, 0⟩ q109
     have q119 := Cash.Proof.mulL _ _ _ _ _ _ q115 q116 (@Cash.Proof.aj ℝ q4 q117 q118)
     let q120 := Cash.Proof.leaf ⟨0, 100000, 0⟩ q28
     have q121 := @Cash.Proof.aj ℝ q4 q120 (Cash.Proof.node q117 q118)
     have q125 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (Nat.cast k))) (Cash.Proof.normNeg _ _ _ q16 q57) (@Cash.Proof.ajs ℝ _ _ _)
     have q126 := Cash.Proof.preL (Nat.cast i) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q86)
     have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 999⟩) q126 rfl
     have q128 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast i)) q88 q127
     let q129 := Cash.Proof.pre (log (Nat.cast k)) 1 Cash.Proof.eps
     let q130 := Cash.Proof.pre (Nat.cast i) 1 q86
     let q131 := Cash.Proof.leaf ⟨1, 0, 999⟩ q130
     have q132 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q129) q131
     let q133 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q62
     have q134 := @Cash.Proof.aj ℝ q4 q133 (Cash.Proof.node q131 (Cash.Proof.leaf ⟨1, 0, 0⟩ q129))
     have q135 := Cash.Proof.normAdd _ _ _ _ _ q125 q128 (Cash.Proof.left1 _ _ _ _ _ q132 q134)
     have q136 := @Cash.Proof.cLeaf ℝ q4 q129 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q137 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (Nat.cast k))) q136
     have q138 := @Cash.Proof.left1 ℝ _ q131 (Cash.Proof.leaf ⟨1, 0, 0⟩ q129) (Cash.Proof.leaf ⟨0, 1, 0⟩ q129) Cash.Proof.z q131 q136 (@Cash.Proof.azr ℝ q4 q131)
     have q139 := Cash.Proof.left1 _ _ _ _ _ q138 (@Cash.Proof.aj ℝ q4 q133 q131)
     have q140 := @Cash.Proof.cLeaf ℝ q4 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q141 := Cash.Proof.leaf ⟨0, 1, 0⟩ q58
     have q142 := @Cash.Proof.normNeg ℝ _ q3 q59 q141 (@Cash.Proof.normAtom ℝ q4 q3) q140
     have q143 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q141
     let q144 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q141
     have q145 := Cash.Proof.left0 _ _ _ _ _ q143 (@Cash.Proof.aj ℝ q4 q144 q62)
     have q146 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q144 q62) q131
     have q147 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q135 q137 q139) q142 (Cash.Proof.left0 _ _ _ _ _ q145 q146)
     have q149 := fun (q124 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q147 q124
     have q151 := @Cash.Proof.cLeaf ℝ q4 q130 (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) rfl
     have q152 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q153 := @Cash.Proof.cLeaf ℝ q4 q13 (⟨0, 100000, 0⟩) (⟨100000, 0, 0⟩) rfl
     have q154 := Cash.Proof.both _ _ _ _ _ _ _ q152 q153 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q155 := Cash.Proof.both _ _ _ _ _ _ _ q154 q151 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q156 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normSub _ _ _ _ _ q135 q137 q139) q155
     have q157 := Cash.Proof.normSub _ _ _ _ _ q156 q142 (@Cash.Proof.left0 ℝ _ _ _ q141 _ _ (@Cash.Proof.left0 ℝ _ _ _ q141 _ _ (@Cash.Proof.aj ℝ _ _ q141) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q159 := fun (q150 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q157 q150
     have q160 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 q2))
     have q162 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q163 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q44)
     have q164 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast i)) q162 q163
     have q165 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q164 (@Cash.Rules.natNonneg ℝ q4 i)
     have q166 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q126 rfl
     have q167 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.ge Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q44) (Cash.Proof.leaf ⟨1, 0, 0⟩ q86) (Cash.Proof.leaf ⟨1, 0, 0⟩ q130) q165 q97 q166
     have q168 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1999⟩) (⟨1, 0, 1999⟩) (@Cash.Proof.epsR ℝ q4 q130) (@Eq.refl Bool true)
     have q169 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.ge Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q130) (Cash.Proof.leaf ⟨1, 0, 1999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1999⟩ q130) q167 (@Cash.Proof.hpos ℝ q4
       (⟨1, 0, 1999⟩) rfl) q168
     have q171 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1999⟩) (⟨2, 0, 0⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsR ℝ q4 q130) rfl
     have q172 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q173 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q58) rfl
     have q174 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q59
     have q175 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q69 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q59 q61 q172 q173 q174
     have q176 := Cash.Proof.mLeaf _ _ _ (⟨0, 50000, 0⟩) (⟨2, 0, 0⟩) (⟨0, 100000, 0⟩) (@Cash.Proof.epsR ℝ q4 q13) rfl
     have q177 := @Cash.Proof.mulL ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q69) (Cash.Proof.leaf ⟨0, 50000, 0⟩ q13) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q61 q62 (Cash.Proof.node q61 q62) q175 q176
       (@Cash.Proof.aj ℝ q4 q61 q62)
     have q178 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q61 q62) q131
     have q180 := @Cash.Proof.cLeaf ℝ q4 q130 (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
     have q181 := @Cash.Proof.cLeaf ℝ q4 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q182 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q141 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q59 Cash.Proof.z Cash.Proof.z Cash.Proof.z q55 q181 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q183 := @Cash.Proof.both ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q141) (Cash.Proof.leaf ⟨100000, 0, 0⟩ q13) q61 q62 Cash.Proof.z Cash.Proof.z Cash.Proof.z q182 q56 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q184 := Cash.Proof.both _ _ _ _ _ _ _ q183 q180 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q188 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1999⟩) (@Cash.Proof.epsR ℝ q4 q130) rfl
     have q189 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000, 0⟩) (⟨0, 1, 1⟩) (⟨50000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q13) rfl
     have q190 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q191 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q58) rfl
     have q192 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q69
     let q193 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q69
     have q194 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q141 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q69 q193 q190 q191 q192
     have q195 := @Cash.Proof.aj ℝ q4 q193 (Cash.Proof.leaf ⟨50000, 0, 0⟩ q13)
     have q196 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q193 (Cash.Proof.leaf ⟨50000, 0, 0⟩ q13)) (Cash.Proof.leaf ⟨0, 1, 1999⟩ q130)
     have q197 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q194 q189 q195) q188 q196
     have q198 := Cash.Proof.mLeaf _ _ _ (⟨50000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨50000, 0, 0⟩) q25 rfl
     have q199 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q23) rfl
     let q200 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
     have q201 := Cash.Proof.mulL _ _ _ _ _ _ q199 q107 (@Cash.Proof.aj ℝ q4 q200 q110)
     let q202 := Cash.Proof.node q200 q110
     let q203 := Cash.Proof.leaf ⟨50000, 0, 0⟩ q28
     have q204 := Cash.Proof.mulL _ _ _ _ _ _ q201 q198 (@Cash.Proof.ajs ℝ q4 q202 q203)
     have q205 := Cash.Proof.preL (radius t k) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q23)
     let q206 := Cash.Proof.pre (radius t k) 1 q23
     have q207 := @Cash.Proof.preL ℝ _ (Nat.cast i) q86 q23 q206 1 q205
     have q208 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1999⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1999⟩) q207 (@Eq.refl Bool true)
     let q209 := Cash.Proof.pre (Nat.cast i) 1 q206
     have q210 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q203 q202) (Cash.Proof.leaf ⟨0, 1, 1999⟩ q209)
     have q212 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1999⟩) (⟨0, 2, 0⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsR ℝ q4 q209) (@Eq.refl Bool true)
     have q213 := Cash.Proof.mLeaf _ _ _ (⟨50000, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 100000, 0⟩) (@Cash.Proof.epsR ℝ q4 q28) rfl
     have q214 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q23) rfl
     have q215 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q109) rfl
     let q216 := Cash.Proof.leaf ⟨0, 1, 0⟩ q109
     have q217 := Cash.Proof.mulL _ _ _ _ _ _ q214 q215 (@Cash.Proof.aj ℝ q4 q117 q216)
     let q218 := Cash.Proof.node q117 q216
     have q219 := Cash.Proof.mulL _ _ _ _ _ _ q213 q217 (@Cash.Proof.aj ℝ q4 q120 q218)
     let q220 := Cash.Proof.leaf ⟨1, 0, 999⟩ q209
     have q221 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q120 q218) q220
     have q223 := @Cash.Proof.aLeaf ℝ q4 q28 (⟨0, 100000, 0⟩) (⟨0, 100000, 0⟩) (⟨0, 200000, 0⟩) rfl
     have q224 := @Cash.Proof.aLeaf ℝ q4 q23 (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) rfl
     have q225 := @Cash.Proof.cLeaf ℝ q4 q109 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q226 := Cash.Proof.leaf ⟨0, 4, 0⟩ q23
     have q227 := Cash.Proof.both _ _ _ _ _ _ _ q224 q225 (@Cash.Proof.azr ℝ q4 q226)
     let q228 := Cash.Proof.leaf ⟨0, 200000, 0⟩ q28
     have q229 := Cash.Proof.both _ _ _ _ _ _ _ q223 q227 (@Cash.Proof.aj ℝ q4 q228 q226)
     let q230 := Cash.Proof.node q228 q226
     let q231 := Cash.Proof.node q220 q52
     have q232 := Cash.Proof.both _ _ _ _ _ _ _ q229 (@Cash.Proof.ajs ℝ q4 q52 q220) (@Cash.Proof.aj ℝ q4 q230 q231)
     have q236 := fun (q234 : q21 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q90 q234
     have q238 := @Cash.Proof.cLeaf ℝ q4 q206 (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) rfl
     have q239 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) q205 rfl
     have q240 := @Cash.Proof.normMul ℝ _ q21 q22 (Cash.Proof.leaf ⟨1, 0, 999⟩ q86) q200 (Cash.Proof.leaf ⟨1, 0, 999⟩ q206) q88 (@Cash.Proof.normAtom ℝ q4 q22) q239
     have q241 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999⟩ q206)
     have q242 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (Cash.Proof.normNeg _ _ _ q240 q238) q241
     have q244 := fun (q237 : q21 * q22 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q242 q237
     have q247 := fun (q245 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 999⟩ q86)) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q245 q99 q100)
     have q248 := Or.resolve_left (Or.imp q236 q244 (And.right (And.right q93))) q247
     have q249 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q44) rfl
     have q250 := @Cash.Proof.preR ℝ _ (Nat.cast i) q206 Cash.Proof.eps q206 1 (@Cash.Proof.epsR ℝ q4 q206)
     have q251 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 999⟩) (⟨1, 0, 0⟩) (⟨0, 1, 999⟩) q250 (@Eq.refl Bool true)
     have q252 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q44) (Cash.Proof.leaf ⟨0, 1, 999⟩ q209)
     have q253 := Cash.Proof.heqMul _ _ _ q248 (Cash.Proof.mulL _ _ _ _ _ _ q249 q251 q252)
     have q255 := @Cash.Proof.cLeaf ℝ q4 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q256 := Cash.Proof.leaf ⟨0, 1, 0⟩ q49
     have q257 := @Cash.Proof.normNeg ℝ _ q48 q50 q256 (@Cash.Proof.normAtom ℝ q4 q48) q255
     let q258 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
     have q259 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q34) q257 (@Cash.Proof.aj ℝ q4 q258 q256)
     have q261 := fun (q254 : q48 = q34) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q259 q254
     have q263 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q257 (@Cash.Proof.azl ℝ q4 q256)
     have q265 := fun (q262 : q48 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q263 q262
     have q266 := And.right (And.right (@Cash.Rules.max_rule ℝ q4 q34 0))
     have q268 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q23) rfl
     have q269 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt q200 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q27 q103 (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q268
     have q270 := @Cash.Proof.aLeaf ℝ q4 q23 (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q271 := Cash.Proof.leaf ⟨2, 0, 0⟩ q23
     have q272 := Cash.Proof.right0 _ _ _ _ _ q270 (@Cash.Proof.aj ℝ q4 q271 q216)
     let q273 := Cash.Proof.node q271 q216
     have q274 := Cash.Proof.right1 _ _ _ _ _ q272 (@Cash.Proof.aj ℝ q4 q120 q273)
     have q275 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q120 q273) q220
     have q277 := @Cash.Proof.cLeaf ℝ q4 q23 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q278 := @Cash.Proof.both ℝ _ q117 q118 q271 q216 Cash.Proof.z Cash.Proof.z Cash.Proof.z q277 q225 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q279 := @Cash.Proof.both ℝ _ q120 (Cash.Proof.node q117 q118) q120 q273 q228 Cash.Proof.z q228 q223 q278 (@Cash.Proof.azr ℝ q4 q228)
     have q280 := Cash.Proof.both _ _ _ _ _ _ _ q279 (@Cash.Proof.ajs ℝ q4 q52 q220) (@Cash.Proof.aj ℝ q4 q228 q231)
     have q284 := fun (q282 : @LT.lt ℝ _ 0 ((Nat.cast k)⁻¹)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ((Nat.cast k)⁻¹)) q162 (@Cash.Proof.azr ℝ _ _)) q282
     let q286 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
     have q287 := @Cash.Proof.cLeaf ℝ q4 q286 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q288 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast k)) q287
     have q289 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q286)
     have q290 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q288 q289
     have q292 := fun (q285 : @LE.le ℝ _ (Nat.cast k) 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q290 q285
     have q293 := And.right (@Cash.Rules.inv_rule ℝ q4 (Nat.cast k))
     have q295 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q286)
     have q296 := @Cash.Proof.sendCmp ℝ q4 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 1 k hk
     have q297 := Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast k)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normNat ℝ q4 1) q43) (@Cash.Proof.ajs ℝ _ _ _)) q296
     have q298 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) q297 (Cash.Proof.right0 _ _ _ _ _ q43 q295)
     have q299 := @Cash.Proof.cLeaf ℝ q4 q286 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q301 := fun (q294 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q286)) => have q300 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q294 q298 q299 :); (Cash.Proof.hfalse q300 :)
     have q302 := Or.resolve_right (Or.imp q284 q292 (And.left (And.right q293))) q301
     have q303 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
     have q304 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) q200 (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) q302 q103 q303
     have q305 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨200000, 0, 0⟩) (⟨200000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q28) rfl
     have q306 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (Cash.Proof.leaf ⟨200000, 0, 0⟩ Cash.Proof.eps) q29 q304 (@Cash.Proof.hpos ℝ q4 (⟨200000, 0, 0⟩) rfl) q305
     have q307 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q253 q306 (@Cash.Proof.ajs ℝ _ _ q29)
     have q308 := @Cash.Proof.cLeaf ℝ q4 q28 (⟨0, 200000, 0⟩) (⟨200000, 0, 0⟩) rfl
     have q309 := @Cash.Proof.cLeaf ℝ q4 q209 (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) rfl
     have q310 := @Cash.Proof.cLeaf ℝ q4 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q311 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q44) q50 (Cash.Proof.leaf ⟨1, 0, 0⟩ q44) Cash.Proof.z q50 q310 (@Cash.Proof.azl ℝ q4 q50)
     have q312 := @Cash.Proof.both ℝ _ q220 q52 (Cash.Proof.leaf ⟨0, 1, 999⟩ q209) (Cash.Proof.leaf ⟨1, 0, 0⟩ q44) Cash.Proof.z q50 q50 q309 q311 (@Cash.Proof.azl ℝ q4 q50)
     have q313 := Cash.Proof.both _ _ _ _ _ _ _ q308 q312 (@Cash.Proof.azl ℝ q4 q50)
     have q315 := @Cash.Proof.cLeaf ℝ q4 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q319 := Cash.Proof.both _ _ _ _ _ _ _ q310 q255 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q320 := Cash.Proof.both _ _ _ _ _ _ _ q309 q319 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q321 := Cash.Proof.right1 _ _ _ _ _ q320 (@Cash.Proof.azr ℝ q4 q258)
     have q322 := Cash.Proof.left1 _ _ _ _ _ q321 (@Cash.Proof.aj ℝ q4 q230 q258)
     have q325 := fun (q1 : ¬q3 ≤ h) => have q65 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q64 (Cash.Proof.negLE _ _ _ q1) :); have q73 := (Cash.Proof.hmul _ _ _ _ _ q65 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q72 :);
       have q113 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q73 q103 (Cash.Proof.mulL _ _ _ _ _ _ q111 q104 q112) :); have q122 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q113 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl)
       (Cash.Proof.mulL _ _ _ _ _ _ q114 q119 q121) :); have q123 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q54 q122 (@Cash.Proof.ajs ℝ _ q52 _) :); have q170 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q73 q169
       (@Cash.Proof.aj ℝ _ _ _) :); have q179 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q170 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q177 q171 q178) :); have q186 := (fun
       (q161 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q141) (Cash.Proof.leaf ⟨100000, 0, 0⟩ q13)) (Cash.Proof.leaf ⟨0, 1, 999⟩ q130))) =>
       have q185 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q161 q179 q184 :); (Cash.Proof.hfalse q185 :) :); have q187 := (Or.resolve_right (Or.imp q149 q159 (And.right q160)) q186 :); have q211 := (Cash.Proof.heqMul _ _ _
       (Cash.Proof.heqMul _ _ _ q187 q197) (Cash.Proof.mulL _ _ _ _ _ _ q204 q208 q210) :); have q222 := (Cash.Proof.heqMul _ _ _ q211 (Cash.Proof.mulL _ _ _ _ _ _ q219 q212 q221) :);
       have q233 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q123 q222 q232 :); have q276 := (@Cash.Proof.hadd ℝ _ Cash.Proof.Kind.gt Cash.Proof.Kind.eq q27 (Cash.Proof.node (Cash.Proof.node q120 q218) q220) (Cash.Proof.node
       (Cash.Proof.node q120 q273) q220) q269 q222 (Cash.Proof.right0 _ _ _ _ _ q274 q275) :); have q281 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q123 q276 q280 :);
       have q314 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q281 q307 q313 :); have q317 := (fun (q267 : Cash.Proof.Holds Cash.Proof.Kind.eq q256) =>
       have q316 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q267 q314 q315 :); (Cash.Proof.hfalse q316 :) :); have q318 := (Cash.Proof.hadd _ _ _ _ _ q253 (Or.resolve_right (Or.imp q261 q265 q266) q317)
       (@Cash.Proof.right1 ℝ _ q258 q256 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q256 _ _ (@Cash.Proof.aj ℝ _ _ q256) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q258 _)) :);
       have q323 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q233 q318 q322 :); have q324 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q40 q323 (@Cash.Proof.both ℝ _ _ _ q230 q258 _ _ _
       (@Cash.Proof.both ℝ _ q29 q27 q228 q226 _ _ _ (@Cash.Proof.cLeaf ℝ _ q28 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q23 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q35 _ _
       (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q324 :)
     exact Classical.byContradiction q325)
  · intro a ha
    change |_ - _| ≤ h at ha
    let i := ⌊(a - log k + h)/d⌋₊
    have e : i ≤ ⌊2*h/d⌋₊ := Nat.floor_mono (by (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 := a - log (Nat.cast k)
                                                 have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                 let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                 let q5 := Cash.Proof.pre (log (Nat.cast k)) 1 Cash.Proof.eps
                                                 have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (Nat.cast k))) q6
                                                 let q8 := Cash.Proof.pre a 1 Cash.Proof.eps
                                                 have q9 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                                 have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q7 q9
                                                 have q11 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q12 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q13 := Cash.Proof.both _ _ _ _ _ _ _ q11 q12 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                 have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q2|)) (Cash.Proof.normNeg _ _ _ q10 q13) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                   (@Cash.Proof.aj ℝ _ _ _))
                                                 have q15 := And.left (And.right (@Cash.Rules.abs_rule ℝ q4 q2))
                                                 have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 q15
                                                 have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                 have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                                                 let q19 := Cash.Proof.pre |q2| 1 Cash.Proof.eps
                                                 have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q19) (@Eq.refl Bool true)
                                                 let q21 := Cash.Proof.leaf ⟨1, 0, 1⟩ q19
                                                 have q22 := @Cash.Proof.aj ℝ q4 q21 (Cash.Proof.leaf ⟨0, 1, 1⟩ q8)
                                                 have q23 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 1⟩ q5) (Cash.Proof.node q21 (Cash.Proof.leaf ⟨0, 1, 1⟩ q8))
                                                 have q24 := Cash.Proof.mulL _ _ _ _ _ _ q17 (Cash.Proof.mulL _ _ _ _ _ _ q20 q18 q22) q23
                                                 have q25 := Cash.Proof.hmul _ _ _ _ _ q16 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q24
                                                 have q26 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                 have q27 := @Cash.Rules.div_rule ℝ q4 ((10 ^ 5 : ℝ) :) (Nat.cast k)
                                                 have q28 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q4 10)
                                                 have q29 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                 have q30 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                 have q31 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q28 q29) q30
                                                 have q32 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                 have q33 := Cash.Proof.powSucc _ _ _ _ _ q31 (@Cash.Proof.normNat ℝ q4 10) q32
                                                 let q34 : ℝ := Cash.Proof.pre (Nat.cast k)⁻¹ 1 Cash.Proof.eps
                                                 have q35 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q34) rfl
                                                 have q36 := Cash.Proof.normMul _ _ _ _ _ q33 (@Cash.Proof.normAtom ℝ q4 ((Nat.cast k)⁻¹)) q35
                                                 have q37 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (Eq.trans q27 q36) (@Cash.Proof.aj ℝ _ _ _)
                                                 have q38 := @Cash.Proof.cLeaf ℝ q4 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q39 := @Cash.Proof.normNeg ℝ _ (|q2|) (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) (Cash.Proof.leaf ⟨0, 1, 0⟩ q19) (@Cash.Proof.normAtom ℝ q4 (|q2|)) q38
                                                 have q40 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨100000, 0, 0⟩ q34)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q19)
                                                 have q41 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q37 q39 q40) ha
                                                 have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q19) rfl
                                                 have q43 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                 have q44 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨1, 0, 1⟩) (⟨50000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q34) rfl
                                                 have q45 := Cash.Proof.mulL _ _ _ _ _ _ q43 q44 (@Cash.Proof.aj ℝ _ _ _)
                                                 have q46 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000, 0, 0⟩ q34)) (Cash.Proof.leaf ⟨0, 1, 1⟩ q19)
                                                 have q47 := Cash.Proof.hmul _ _ _ _ _ q41 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q45 q42 q46)
                                                 have q48 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q25 q47 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                   (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.left0 ℝ _ q21 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q19 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                 let q50 := 0.001 * radius t k
                                                 let q51 := q50⁻¹
                                                 have q53 := fun (q49 : 0 < q51) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q51 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q51) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                   (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q49
                                                 have q55 := @Cash.Rules.div_rule ℝ q4 (Nat.cast 1) ((10 ^ 3 : ℝ) :)
                                                 have q56 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q4 10)
                                                 have q57 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                 have q58 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q56 q29) (@Cash.Proof.normNat ℝ q4 10) q57
                                                 have q59 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                 have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                 have q61 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 1) (Cash.Proof.invConst _ _ _ q58 q59) q60
                                                 have q62 := Eq.trans (@Cash.Rules.decimalNeg ℝ q4 1 3) (Eq.trans q55 q61)
                                                 let q63 := Cash.Proof.pre (radius t k) 1 Cash.Proof.eps
                                                 have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsL ℝ q4 q63) rfl
                                                 have q65 := Cash.Proof.normMul _ _ _ _ _ q62 (@Cash.Proof.normAtom ℝ q4 (radius t k)) q64
                                                 have q66 := @Cash.Proof.cLeaf ℝ q4 q63 (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) rfl
                                                 have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (Cash.Proof.normNeg _ _ _ q65 q66) (@Cash.Proof.azl ℝ _ _)
                                                 have q69 := fun (q54 : q50 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q67 q54
                                                 have q70 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 q50))
                                                 have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q63) rfl
                                                 have q73 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q50 _ _ _ _ q65 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4)
                                                   (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) d0
                                                 have q74 := Cash.Proof.hmul _ _ _ _ _ q73 (@Cash.Proof.hpos ℝ q4 (⟨1000, 0, 0⟩) rfl) q72
                                                 have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsR ℝ q4 q63) rfl
                                                 have q76 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q74 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 999⟩) rfl) q75
                                                 have q77 := @Cash.Proof.cLeaf ℝ q4 q63 (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
                                                 have q79 := fun (q71 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 999⟩ q63)) => have q78 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q71 q76 q77 :);
                                                   (Cash.Proof.hfalse q78 :)
                                                 have q80 := Or.resolve_right (Or.imp q53 q69 (And.left q70)) q79
                                                 have q81 := Cash.Proof.preR q51 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q5)
                                                 have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q81 (@Eq.refl Bool true)
                                                 let q83 := Cash.Proof.pre q51 1 Cash.Proof.eps
                                                 have q84 := Cash.Proof.preL ((Nat.cast k)⁻¹) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q83)
                                                 have q85 := Cash.Proof.mLeaf _ _ _ (⟨50000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨50000, 0, 0⟩) q84 (@Eq.refl Bool true)
                                                 let q86 := Cash.Proof.pre q51 1 q5
                                                 let q87 := Cash.Proof.leaf ⟨1, 0, 1⟩ q86
                                                 let q88 := Cash.Proof.pre (Nat.cast k)⁻¹ 1 q83
                                                 let q89 := Cash.Proof.leaf ⟨50000, 0, 0⟩ q88
                                                 have q90 := Cash.Proof.mulL _ _ _ _ _ _ q82 q85 (@Cash.Proof.aj ℝ q4 q87 q89)
                                                 have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q83) rfl
                                                 let q92 := Cash.Proof.leaf ⟨1, 0, 0⟩ q83
                                                 let q93 := Cash.Proof.node q87 q89
                                                 have q94 := Cash.Proof.mulL _ _ _ _ _ _ q91 q90 (@Cash.Proof.ajs ℝ q4 q92 q93)
                                                 have q95 := Cash.Proof.preR q51 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q8)
                                                 have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q95 (@Eq.refl Bool true)
                                                 let q97 := Cash.Proof.pre q51 1 q8
                                                 have q98 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q93 q92) (Cash.Proof.leaf ⟨0, 1, 1⟩ q97)
                                                 have q99 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q48 q80 (Cash.Proof.mulL _ _ _ _ _ _ q94 q96 q98)
                                                 have q100 := Cash.Proof.normAdd _ _ _ _ _ q10 q37 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                   (@Cash.Proof.aj ℝ _ _ _))
                                                 have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q95 rfl
                                                 have q102 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q83) rfl
                                                 have q103 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q81 rfl
                                                 have q104 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) q84 rfl
                                                 let q105 := Cash.Proof.leaf ⟨0, 1, 0⟩ q86
                                                 let q106 := Cash.Proof.leaf ⟨100000, 0, 0⟩ q88
                                                 have q107 := Cash.Proof.mulL _ _ _ _ _ _ q103 q104 (@Cash.Proof.aj ℝ q4 q105 q106)
                                                 let q108 := Cash.Proof.leaf ⟨2, 0, 0⟩ q83
                                                 let q109 := Cash.Proof.node q105 q106
                                                 have q110 := Cash.Proof.mulL _ _ _ _ _ _ q102 q107 (@Cash.Proof.ajs ℝ q4 q108 q109)
                                                 let q111 := Cash.Proof.leaf ⟨1, 0, 0⟩ q97
                                                 have q112 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q109 q108) q111
                                                 have q113 := Cash.Proof.normMul _ _ _ _ _ q100 (@Cash.Proof.normAtom ℝ q4 q51) (Cash.Proof.mulL _ _ _ _ _ _ q110 q101 q112)
                                                 have q114 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (q2 + h) q50) q113
                                                 have q115 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                 have q116 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨200000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q34) rfl
                                                 have q117 := Cash.Proof.mulR _ _ _ _ _ _ q115 q116 (@Cash.Proof.aj ℝ _ _ _)
                                                 have q118 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) q37 q117
                                                 have q119 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q83) rfl
                                                 have q120 := Cash.Proof.mLeaf _ _ _ (⟨200000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨200000, 0, 0⟩) q84 rfl
                                                 have q121 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨4, 0, 0⟩ q83) (Cash.Proof.leaf ⟨200000, 0, 0⟩ q88)
                                                 have q122 := Cash.Proof.normMul _ _ _ _ _ q118 (@Cash.Proof.normAtom ℝ q4 q51) (Cash.Proof.mulL _ _ _ _ _ _ q119 q120 q121)
                                                 have q123 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (2 * h) q50) q122
                                                 have q124 := @Cash.Proof.cLeaf ℝ q4 q88 (⟨200000, 0, 0⟩) (⟨0, 200000, 0⟩) rfl
                                                 have q125 := @Cash.Proof.cLeaf ℝ q4 q83 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                 have q126 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨200000, 0, 0⟩ q88) (Cash.Proof.leaf ⟨4, 0, 0⟩ q83) (Cash.Proof.leaf ⟨0, 200000, 0⟩ q88) (Cash.Proof.leaf
                                                   ⟨0, 4, 0⟩ q83) Cash.Proof.z Cash.Proof.z Cash.Proof.z q124 q125 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                 have q127 := @Cash.Proof.aLeaf ℝ q4 q83 (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) rfl
                                                 have q128 := @Cash.Proof.aLeaf ℝ q4 q88 (⟨100000, 0, 0⟩) (⟨0, 200000, 0⟩) (⟨0, 100000, 0⟩) rfl
                                                 let q129 := Cash.Proof.leaf ⟨0, 100000, 0⟩ q88
                                                 have q130 := Cash.Proof.left1 _ _ _ _ _ q128 (@Cash.Proof.aj ℝ q4 q105 q129)
                                                 let q131 := Cash.Proof.node q105 q129
                                                 let q132 := Cash.Proof.leaf ⟨0, 2, 0⟩ q83
                                                 have q133 := Cash.Proof.both _ _ _ _ _ _ _ q130 q127 (@Cash.Proof.aj ℝ q4 q131 q132)
                                                 have q134 := @Cash.Proof.aj ℝ q4 q111 (Cash.Proof.node q131 q132)
                                                 have q135 := Cash.Proof.normSub _ _ _ _ _ q114 (Cash.Proof.normNeg _ _ _ q123 q126) (Cash.Proof.left1 _ _ _ _ _ q133 q134)
                                                 have q137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q97) (@Eq.refl Bool true)
                                                 have q138 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q83) (@Eq.refl Bool true)
                                                 have q139 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q86) (@Eq.refl Bool true)
                                                 have q140 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000, 0⟩) (⟨1, 0, 1⟩) (⟨0, 50000, 0⟩) (@Cash.Proof.epsR ℝ q4 q88) (@Eq.refl Bool true)
                                                 let q141 := Cash.Proof.leaf ⟨0, 1, 1⟩ q86
                                                 let q142 := Cash.Proof.leaf ⟨0, 50000, 0⟩ q88
                                                 have q143 := Cash.Proof.mulL _ _ _ _ _ _ q139 q140 (@Cash.Proof.aj ℝ q4 q141 q142)
                                                 let q144 := Cash.Proof.node q141 q142
                                                 let q145 := Cash.Proof.leaf ⟨0, 1, 0⟩ q83
                                                 have q146 := Cash.Proof.mulL _ _ _ _ _ _ q143 q138 (@Cash.Proof.aj ℝ q4 q144 q145)
                                                 have q147 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 1⟩ q97) (Cash.Proof.node q144 q145)
                                                 have q149 := @Cash.Proof.cLeaf ℝ q4 q97 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                 have q150 := @Cash.Proof.cLeaf ℝ q4 q86 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                 have q151 := @Cash.Proof.cLeaf ℝ q4 q88 (⟨50000, 0, 0⟩) (⟨0, 50000, 0⟩) rfl
                                                 have q152 := @Cash.Proof.both ℝ _ q87 q89 q141 q142 Cash.Proof.z Cash.Proof.z Cash.Proof.z q150 q151 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                 have q153 := @Cash.Proof.cLeaf ℝ q4 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q154 := @Cash.Proof.both ℝ _ q93 q92 q144 q145 Cash.Proof.z Cash.Proof.z Cash.Proof.z q152 q153 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                 have q155 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 1⟩ q97) (Cash.Proof.node q93 q92) (Cash.Proof.leaf ⟨1, 0, 1⟩ q97)
                                                   (Cash.Proof.node q144 q145) Cash.Proof.z Cash.Proof.z Cash.Proof.z q149 q154 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                 have q157 := fun (q1 : ¬(q2 + h) / d ≤ 2 * h / d) => have q136 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q135 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                   have q148 := (Cash.Proof.hmul _ _ _ _ _ q136 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q137 q146 q147) :);
                                                   have q156 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q99 q148 q155 :); (Cash.Proof.hfalse q156 :)
                                                 exact Classical.byContradiction q157))
    refine ⟨b i, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)), ?_⟩
    change _ ≤ d
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := b i - a
     let q3 := |q2|
     let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q6 := log (Nat.cast k)
     let q7 := a - q6 + h
     let q8 : ℝ := Int.cast ⌊q7 / d⌋
     let q9 := max q8 0
     let q10 := Cash.Proof.pre q9 1 Cash.Proof.eps
     have q11 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q9) q11
     let q13 := Cash.Proof.pre q8 1 Cash.Proof.eps
     let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
     let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
     have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q8) q12 (@Cash.Proof.aj ℝ q5 q14 q15)
     have q18 := fun (q4 : q9 = q8) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q16 q4
     have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q12 (@Cash.Proof.azl ℝ q5 q15)
     have q22 := fun (q19 : q9 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q20 q19
     have q23 := And.right (And.right (@Cash.Rules.max_rule ℝ q5 q8 0))
     have q25 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q26 := @Cash.Rules.div_rule ℝ q5 (Nat.cast 1) ((10 ^ 3 : ℝ) :)
     have q27 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q5 10)
     have q28 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q29 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q30 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q27 q28) (@Cash.Proof.normNat ℝ q5 10) q29
     have q31 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q33 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 1) (Cash.Proof.invConst _ _ _ q30 q31) q32
     have q34 := Eq.trans (@Cash.Rules.decimalNeg ℝ q5 1 3) (Eq.trans q26 q33)
     let q35 := radius t k
     let q36 := Cash.Proof.pre q35 1 Cash.Proof.eps
     have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsL ℝ q5 q36) rfl
     have q38 := Cash.Proof.normMul _ _ _ _ _ q34 (@Cash.Proof.normAtom ℝ q5 q35) q37
     have q39 := @Cash.Proof.cLeaf ℝ q5 q36 (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) rfl
     have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (Cash.Proof.normNeg _ _ _ q38 q39) (@Cash.Proof.aj ℝ _ _ _)
     let q43 := 0.001 * q35
     let q44 := q43⁻¹
     have q46 := fun (q42 : 0 < q44) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q44 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q44) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ _ _))
       (@Cash.Proof.azr ℝ _ _)) q42
     have q49 := fun (q47 : q43 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q43 _ _ _ (@Cash.Proof.normZero ℝ q5) (Cash.Proof.normNeg _ _ _ q38 q39) (@Cash.Proof.azl ℝ _ _)) q47
     have q50 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q43))
     have q52 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q43 _ _ _ _ q38 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) d0
     have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q36) rfl
     have q54 := Cash.Proof.hmul _ _ _ _ _ q52 (@Cash.Proof.hpos ℝ q5 (⟨1000, 0, 0⟩) rfl) q53
     have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsR ℝ q5 q36) rfl
     have q56 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q54 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 999⟩) rfl) q55
     have q57 := @Cash.Proof.cLeaf ℝ q5 q36 (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
     have q59 := fun (q51 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 999⟩ q36)) => have q58 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q51 q56 q57 :); (Cash.Proof.hfalse q58 :)
     have q60 := Or.resolve_right (Or.imp q46 q49 (And.left q50)) q59
     let q61 := Cash.Proof.pre q44 1 Cash.Proof.eps
     have q62 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q61)
     have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 (@Eq.refl Bool true)
     have q64 := Cash.Proof.preL q35 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q61)
     have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 999⟩) (⟨1, 0, 0⟩) (⟨0, 1, 999⟩) q64 (@Eq.refl Bool true)
     let q66 := Cash.Proof.pre q3 1 q61
     let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
     let q68 := Cash.Proof.pre q35 1 q61
     let q69 := Cash.Proof.leaf ⟨0, 1, 999⟩ q68
     have q70 := Cash.Proof.mulL _ _ _ _ _ _ q63 q65 (@Cash.Proof.aj ℝ q5 q67 q69)
     have q71 := @Cash.Rules.div_rule ℝ q5 ((10 ^ 5 : ℝ) :) (Nat.cast k)
     have q72 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q5 10)
     have q73 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q74 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q72 q28) q73
     have q75 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q76 := Cash.Proof.powSucc _ _ _ _ _ q74 (@Cash.Proof.normNat ℝ q5 10) q75
     let q77 : ℝ := Cash.Proof.pre (Nat.cast k)⁻¹ 1 Cash.Proof.eps
     have q78 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q77) rfl
     have q79 := Cash.Proof.normMul _ _ _ _ _ q76 (@Cash.Proof.normAtom ℝ q5 ((Nat.cast k)⁻¹)) q78
     have q80 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (Eq.trans q71 q79) (@Cash.Proof.aj ℝ _ _ _)
     let q81 := Cash.Proof.pre q6 1 Cash.Proof.eps
     have q82 := @Cash.Proof.cLeaf ℝ q5 q81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q83 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q6) q82
     let q84 := Cash.Proof.pre a 1 Cash.Proof.eps
     let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ q84
     let q86 := Cash.Proof.leaf ⟨0, 1, 0⟩ q81
     have q87 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 a) q83 (@Cash.Proof.ajs ℝ q5 q85 q86)
     have q88 := @Cash.Proof.ajs ℝ q5 q86 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
     let q89 := Cash.Proof.leaf ⟨100000, 0, 0⟩ q77
     let q90 := Cash.Proof.node q85 q89
     have q91 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q86) q90
     have q92 := Cash.Proof.both _ _ _ _ _ _ _ q88 (@Cash.Proof.aj ℝ q5 q85 q89) q91
     have q93 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q61) rfl
     have q94 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q61)
     have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q94 rfl
     let q96 := Cash.Proof.leaf ⟨2, 0, 0⟩ q61
     let q97 := Cash.Proof.pre q6 1 q61
     let q98 := Cash.Proof.leaf ⟨0, 1, 0⟩ q97
     have q99 := Cash.Proof.mulL _ _ _ _ _ _ q93 q95 (@Cash.Proof.ajs ℝ q5 q96 q98)
     have q100 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q61)
     have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 rfl
     have q102 := Cash.Proof.preL ((Nat.cast k)⁻¹) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q61)
     have q103 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) q102 (@Eq.refl Bool true)
     let q104 := Cash.Proof.pre a 1 q61
     let q105 := Cash.Proof.leaf ⟨1, 0, 0⟩ q104
     let q106 := Cash.Proof.pre (Nat.cast k)⁻¹ 1 q61
     let q107 := Cash.Proof.leaf ⟨100000, 0, 0⟩ q106
     have q108 := Cash.Proof.mulL _ _ _ _ _ _ q101 q103 (@Cash.Proof.ajs ℝ q5 q105 q107)
     let q109 := Cash.Proof.node q98 q96
     have q110 := @Cash.Proof.aj ℝ q5 q109 (Cash.Proof.node q107 q105)
     have q111 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q87 q80 q92) (@Cash.Proof.normAtom ℝ q5 q44) (Cash.Proof.mulL _ _ _ _ _ _ q99 q108 q110)
     have q112 := @Cash.Proof.cLeaf ℝ q5 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q113 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
     have q114 := @Cash.Proof.normNeg ℝ _ q8 q14 q113 (@Cash.Proof.normAtom ℝ q5 q8) q112
     let q115 := Cash.Proof.node q107 q113
     have q116 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q107 q113) (@Cash.Proof.aj ℝ q5 q115 q105)
     have q117 := @Cash.Proof.aj ℝ q5 q109 (Cash.Proof.node q115 q105)
     have q118 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 q7 q43) q111) q114 (Cash.Proof.left1 _ _ _ _ _ q116 q117)
     have q119 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q118 (And.left (Cash.Rules.realFloor (q7 / d)))
     let q120 := Cash.Proof.node q67 q98
     have q121 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q67 q98) (@Cash.Proof.aj ℝ q5 q120 q96)
     let q122 := Cash.Proof.node q107 q69
     have q123 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q69 q107) (@Cash.Proof.aj ℝ q5 q122 q113)
     let q124 := Cash.Proof.node q122 q113
     have q125 := Cash.Proof.right0 _ _ _ _ _ q123 (@Cash.Proof.aj ℝ q5 q124 q105)
     have q126 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q120 q96) (Cash.Proof.node q124 q105)
     have q130 := fun (q128 : q43 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q43 _ _ _ (@Cash.Proof.normZero ℝ q5) (Cash.Proof.normNeg _ _ _ q38 q39) (@Cash.Proof.azl ℝ _ _)) q128
     have q132 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q69
     have q133 := @Cash.Proof.cLeaf ℝ q5 q68 (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) rfl
     have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) q64 rfl
     let q135 := Cash.Proof.leaf ⟨1, 0, 0⟩ q61
     let q136 := Cash.Proof.leaf ⟨1, 0, 999⟩ q68
     have q137 := @Cash.Proof.normMul ℝ _ q43 q44 (Cash.Proof.leaf ⟨1, 0, 999⟩ q36) q135 q136 q38 (@Cash.Proof.normAtom ℝ q5 q44) q134
     have q138 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q137 q133) q132
     have q140 := fun (q131 : q43 * q44 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q138 q131
     have q143 := fun (q141 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 999⟩ q36)) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q141 q56 q57)
     have q144 := Or.resolve_left (Or.imp q130 q140 (And.right (And.right q50))) q143
     have q145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q10) rfl
     have q146 := @Cash.Proof.preR ℝ _ q9 q61 Cash.Proof.eps q61 1 (@Cash.Proof.epsR ℝ q5 q61)
     have q147 := @Cash.Proof.preL ℝ _ q35 q61 q10 (Cash.Proof.pre q9 1 q61) 1 q146
     have q148 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 999⟩) (⟨1, 0, 0⟩) (⟨0, 1, 999⟩) q147 (@Eq.refl Bool true)
     have q149 := Cash.Proof.mulL _ _ _ _ _ _ q145 q148 (@Cash.Proof.ajs ℝ _ _ _)
     let q150 := Cash.Proof.pre q35 1 (Cash.Proof.pre q9 1 q61)
     let q151 := Cash.Proof.leaf ⟨0, 1, 999⟩ q150
     let q152 := Cash.Proof.node q98 q151
     have q153 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q98 q151) (@Cash.Proof.aj ℝ q5 q67 q152)
     let q154 := Cash.Proof.node q67 q152
     have q155 := Cash.Proof.left0 _ _ _ _ _ q153 (@Cash.Proof.aj ℝ q5 q154 q96)
     let q156 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
     let q157 := Cash.Proof.node q156 q105
     have q158 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q105 q156) (@Cash.Proof.aj ℝ q5 q124 q157)
     have q159 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q154 q96) (Cash.Proof.node q124 q157)
     have q161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q162 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 999⟩) (⟨0, 1, 0⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsR ℝ q5 q68) (@Eq.refl Bool true)
     have q163 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q136
     have q164 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q69 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q136 (Cash.Proof.node (Cash.Proof.leaf
       ⟨0, 1, 0⟩ Cash.Proof.eps) q136) q161 q162 q163
     have q166 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q167 := @Cash.Proof.cLeaf ℝ q5 q77 (⟨100000, 0, 0⟩) (⟨0, 100000, 0⟩) rfl
     have q168 := Cash.Proof.both _ _ _ _ _ _ _ q166 q167 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     let q169 := Cash.Proof.leaf ⟨1, 0, 0⟩ q81
     have q170 := @Cash.Proof.ajs ℝ q5 q169 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
     let q171 := Cash.Proof.leaf ⟨0, 100000, 0⟩ q77
     have q172 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q169) q171
     have q173 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q6) (Cash.Proof.normNeg _ _ _ q80 q168) (Cash.Proof.right0 _ _ _ _ _ q170 q172)
     have q174 := Eq.trans (@Cash.Rules.realNFloor _) (@Eq.trans ℝ _ q9 q156 (@Cash.Rules.castIntToNat ℝ _ _) (@Cash.Proof.normAtom ℝ q5 q9))
     have q175 := Cash.Proof.preR q35 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q10)
     have q176 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 999⟩) q175 rfl
     have q177 := Cash.Proof.normAdd _ _ _ _ _ q173 (Cash.Proof.normMul _ _ _ _ _ q174 q38 q176) (@Cash.Proof.left0 ℝ _ _ q171 _ _ _ (@Cash.Proof.left1 ℝ _ _ q169 _ _ _ (@Cash.Proof.aj ℝ _ q169 _) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.aj ℝ _ _ q171))
     have q178 := @Cash.Proof.cLeaf ℝ q5 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q179 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 a) q178
     have q180 := Cash.Proof.normSub _ _ _ _ _ q177 q179 (@Cash.Proof.left1 ℝ _ _ q171 _ _ _ (@Cash.Proof.ajs ℝ _ q171 _) (@Cash.Proof.aj ℝ _ _ _))
     let q181 := Cash.Proof.pre q3 1 Cash.Proof.eps
     have q182 := @Cash.Proof.cLeaf ℝ q5 q181 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q183 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q182
     let q184 := Cash.Proof.pre q35 1 q10
     let q185 := Cash.Proof.leaf ⟨1, 0, 999⟩ q184
     let q186 := Cash.Proof.node q169 q185
     let q187 := Cash.Proof.leaf ⟨0, 1, 0⟩ q181
     let q188 := Cash.Proof.node q186 q187
     have q189 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q188
     have q190 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q186 q187) q189
     let q191 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q84) q171
     have q192 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q188) q191
     have q193 := Cash.Proof.normSub _ _ _ _ _ q180 q183 (Cash.Proof.left0 _ _ _ _ _ q190 q192)
     have q195 := fun (q165 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q193 q165
     have q197 := @Cash.Proof.cLeaf ℝ q5 q84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q198 := @Cash.Proof.cLeaf ℝ q5 q77 (⟨0, 100000, 0⟩) (⟨100000, 0, 0⟩) rfl
     have q199 := Cash.Proof.both _ _ _ _ _ _ _ q197 q198 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q200 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q201 := @Cash.Proof.cLeaf ℝ q5 q184 (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) rfl
     have q202 := @Cash.Proof.both ℝ _ q169 q185 q86 (Cash.Proof.leaf ⟨0, 1, 999⟩ q184) Cash.Proof.z Cash.Proof.z Cash.Proof.z q82 q201 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q203 := Cash.Proof.both _ _ _ _ _ _ _ q200 q202 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q204 := Cash.Proof.both _ _ _ _ _ _ _ q203 q199 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q205 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q180 q204) q183 (@Cash.Proof.left0 ℝ _ _ q90 q187 _ _ (@Cash.Proof.left1 ℝ _ _ _ q187 _ _ (@Cash.Proof.aj ℝ _ _ q187) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.aj ℝ _ _ q90))
     have q207 := fun (q196 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q205 q196
     have q208 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 q2))
     have q210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q84) rfl
     have q211 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q81) rfl
     let q212 := |a - q6|
     let q213 := Cash.Proof.pre q212 1 Cash.Proof.eps
     have q214 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q213) (@Eq.refl Bool true)
     let q215 := Cash.Proof.leaf ⟨1, 0, 0⟩ q213
     have q216 := Cash.Proof.mulR _ _ _ _ _ _ q214 q211 (@Cash.Proof.aj ℝ q5 q215 q169)
     have q217 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q215 q169) (Cash.Proof.leaf ⟨0, 1, 0⟩ q84)
     have q218 := Cash.Proof.preR q212 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q61)
     have q219 := @Cash.Proof.preL ℝ _ q35 q61 q213 (Cash.Proof.pre q212 1 q61) 1 q218
     have q220 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 999⟩) (⟨1, 0, 0⟩) (⟨0, 1, 999⟩) q219 (@Eq.refl Bool true)
     have q221 := Cash.Proof.preR q6 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q61)
     have q222 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 999⟩) (⟨1, 0, 0⟩) (⟨0, 1, 999⟩) (Cash.Proof.preL q35 _ _ _ 1 q221) (@Eq.refl Bool true)
     let q223 := Cash.Proof.pre q35 1 (Cash.Proof.pre q212 1 q61)
     let q224 := Cash.Proof.leaf ⟨0, 1, 999⟩ q223
     let q225 := Cash.Proof.pre q35 1 q97
     let q226 := Cash.Proof.leaf ⟨0, 1, 999⟩ q225
     have q227 := Cash.Proof.mulR _ _ _ _ _ _ q220 q222 (@Cash.Proof.aj ℝ q5 q224 q226)
     have q228 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q61)
     have q229 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 999⟩) (⟨0, 1, 0⟩) (⟨1, 0, 999⟩) (Cash.Proof.preL q35 _ _ _ 1 q228) (@Eq.refl Bool true)
     let q230 := Cash.Proof.pre q35 1 q104
     have q231 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.node q224 q226) (Cash.Proof.leaf ⟨1, 0, 999⟩ q230)
     have q232 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q216 q210 q217) (Cash.Proof.mulR _ _ _ _ _ _ q227 q229 q231) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q215 q169 _ _ _ (@Cash.Proof.aj ℝ _ q169 _)
       (@Cash.Proof.aj ℝ _ q215 _)) (@Cash.Proof.right0 ℝ _ q224 q226 _ _ _ (@Cash.Proof.ajs ℝ _ _ q224) (@Cash.Proof.aj ℝ _ _ q226)) (@Cash.Proof.aj ℝ _ _ _))
     have q233 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q213) (@Eq.refl Bool true)
     have q234 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q81) rfl
     have q235 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1999⟩) (@Cash.Proof.epsR ℝ q5 q230) (@Eq.refl Bool true)
     let q236 := Cash.Proof.leaf ⟨1, 0, 1⟩ q81
     let q237 := Cash.Proof.leaf ⟨1, 0, 1999⟩ q230
     have q238 := Cash.Proof.mulL _ _ _ _ _ _ q234 q235 (@Cash.Proof.aj ℝ q5 q236 q237)
     let q239 := Cash.Proof.leaf ⟨1, 0, 1⟩ q213
     let q240 := Cash.Proof.node q236 q237
     have q241 := Cash.Proof.mulL _ _ _ _ _ _ q233 q238 (@Cash.Proof.aj ℝ q5 q239 q240)
     have q242 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 999⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1999⟩) (@Cash.Proof.epsR ℝ q5 q225) (@Eq.refl Bool true)
     have q243 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 999⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1999⟩) (@Cash.Proof.epsR ℝ q5 q223) (@Eq.refl Bool true)
     have q244 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q84) rfl
     let q245 := Cash.Proof.leaf ⟨0, 1, 1999⟩ q223
     let q246 := Cash.Proof.leaf ⟨0, 1, 1⟩ q84
     have q247 := Cash.Proof.mulL _ _ _ _ _ _ q243 q244 (@Cash.Proof.aj ℝ q5 q245 q246)
     let q248 := Cash.Proof.leaf ⟨0, 1, 1999⟩ q225
     have q249 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q245 q246) q248
     have q250 := Cash.Proof.mulL _ _ _ _ _ _ q241 (Cash.Proof.mulL _ _ _ _ _ _ q247 q242 q249) (@Cash.Proof.aj ℝ _ _ _)
     have q251 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q144 q232) q250
     have q252 := Cash.Proof.heqMul _ _ _ q144 (@Cash.Proof.mulL ℝ _ _ q69 q215 q215 q224 _ q214 q220 (@Cash.Proof.aj ℝ _ q215 q224))
     have q253 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q213) rfl
     have q254 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 999⟩) (⟨0, 1, 0⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsR ℝ q5 q223) rfl
     let q255 := Cash.Proof.leaf ⟨0, 1, 0⟩ q213
     have q256 := @Cash.Proof.aj ℝ q5 q255 (Cash.Proof.leaf ⟨1, 0, 999⟩ q223)
     have q257 := Cash.Proof.heqMul _ _ _ q252 (Cash.Proof.mulL _ _ _ _ _ _ q253 q254 q256)
     have q258 := @Cash.Proof.aLeaf ℝ q5 q213 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
     let q259 := Cash.Proof.leaf ⟨0, 1, 1⟩ q213
     have q260 := Cash.Proof.left0 _ _ _ _ _ q258 (@Cash.Proof.aj ℝ q5 q259 q240)
     have q261 := @Cash.Proof.aLeaf ℝ q5 q223 (⟨0, 1, 1999⟩) (⟨1, 0, 999⟩) (⟨1, 0, 1999⟩) rfl
     let q262 := Cash.Proof.leaf ⟨1, 0, 1999⟩ q223
     have q263 := Cash.Proof.left0 _ _ _ _ _ q261 (@Cash.Proof.aj ℝ q5 q262 q246)
     let q264 := Cash.Proof.node q262 q246
     have q265 := Cash.Proof.left0 _ _ _ _ _ q263 (@Cash.Proof.aj ℝ q5 q264 q248)
     have q266 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q259 q240) (Cash.Proof.node q264 q248)
     have q267 := Cash.Proof.hadd _ _ _ _ _ q251 q257 (Cash.Proof.both _ _ _ _ _ _ _ q260 q265 q266)
     have q268 := @Cash.Proof.cLeaf ℝ q5 q97 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q269 := @Cash.Proof.cLeaf ℝ q5 q61 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     let q270 := Cash.Proof.leaf ⟨1, 0, 0⟩ q97
     let q271 := Cash.Proof.leaf ⟨0, 2, 0⟩ q61
     have q272 := @Cash.Proof.both ℝ _ q98 q96 q270 q271 Cash.Proof.z Cash.Proof.z Cash.Proof.z q268 q269 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q273 := @Cash.Proof.cLeaf ℝ q5 q106 (⟨100000, 0, 0⟩) (⟨0, 100000, 0⟩) rfl
     have q274 := @Cash.Proof.cLeaf ℝ q5 q104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q275 := Cash.Proof.leaf ⟨0, 100000, 0⟩ q106
     let q276 := Cash.Proof.leaf ⟨0, 1, 0⟩ q104
     have q277 := @Cash.Proof.both ℝ _ q107 q105 q275 q276 Cash.Proof.z Cash.Proof.z Cash.Proof.z q273 q274 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q278 := Cash.Proof.both _ _ _ _ _ _ _ q272 q277 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q279 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 q7 q43) q111) q278
     have q280 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ q8 _ q14 _ _ (@Cash.Proof.normAtom ℝ q5 q8) (@Cash.Proof.normOne ℝ q5) (@Cash.Proof.ajs ℝ _ q14 _)) q279 (@Cash.Proof.both ℝ _ _ q14 _ _ _ _ _
       (@Cash.Proof.right0 ℝ _ q270 q271 _ _ _ (@Cash.Proof.aj ℝ _ _ q270) (@Cash.Proof.aj ℝ _ _ q271)) (@Cash.Proof.right0 ℝ _ q275 q276 q14 _ _ (@Cash.Proof.ajs ℝ _ q14 q275) (@Cash.Proof.aj ℝ _ _ q276)) (@Cash.Proof.aj ℝ _ _ _))
     have q281 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q280 (And.right (Cash.Rules.realFloor (q7 / d)))
     have q282 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q36) rfl
     have q283 := @Cash.Proof.preL ℝ _ q35 Cash.Proof.eps q97 q97 1 (@Cash.Proof.epsL ℝ q5 q97)
     have q284 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q283 (@Eq.refl Bool true)
     let q285 := Cash.Proof.leaf ⟨1, 0, 0⟩ q225
     have q286 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q36) q285
     have q287 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q64 rfl
     have q288 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.node q285 (Cash.Proof.leaf ⟨1, 0, 0⟩ q36)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q68)
     have q289 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q282 q284 q286) q287 q288
     have q290 := @Cash.Proof.preL ℝ _ q35 Cash.Proof.eps q106 q106 1 (@Cash.Proof.epsL ℝ q5 q106)
     have q291 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 100000, 0⟩) (⟨0, 100000, 0⟩) q290 (@Eq.refl Bool true)
     have q292 := @Cash.Proof.preL ℝ _ q35 Cash.Proof.eps q13 q13 1 (@Cash.Proof.epsL ℝ q5 q13)
     have q293 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q292 (@Eq.refl Bool true)
     let q294 := Cash.Proof.pre q35 1 q106
     let q295 := Cash.Proof.leaf ⟨0, 100000, 0⟩ q294
     let q296 := Cash.Proof.pre q35 1 q13
     let q297 := Cash.Proof.leaf ⟨1, 0, 0⟩ q296
     have q298 := Cash.Proof.mulR _ _ _ _ _ _ q291 q293 (@Cash.Proof.aj ℝ q5 q295 q297)
     have q299 := @Cash.Proof.preL ℝ _ q35 Cash.Proof.eps q104 q104 1 (@Cash.Proof.epsL ℝ q5 q104)
     have q300 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q299 (@Eq.refl Bool true)
     have q301 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q295 q297) (Cash.Proof.leaf ⟨0, 1, 0⟩ q230)
     have q302 := Cash.Proof.mulR _ _ _ _ _ _ q289 (Cash.Proof.mulR _ _ _ _ _ _ q298 q300 q301) (@Cash.Proof.ajs ℝ _ _ _)
     have q303 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q54 q281 q302
     have q304 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1999⟩) (⟨0, 1, 1999⟩) (@Cash.Proof.epsR ℝ q5 q230) rfl
     have q305 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000, 0⟩) (⟨1, 0, 1999⟩) (⟨0, 50, 0⟩) (@Cash.Proof.epsR ℝ q5 q294) (@Eq.refl Bool true)
     have q306 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1999⟩) (⟨1, 0, 1999⟩) (@Cash.Proof.epsR ℝ q5 q296) (@Eq.refl Bool true)
     let q307 := Cash.Proof.leaf ⟨0, 50, 0⟩ q294
     let q308 := Cash.Proof.leaf ⟨1, 0, 1999⟩ q296
     have q309 := Cash.Proof.mulL _ _ _ _ _ _ q305 q306 (@Cash.Proof.aj ℝ q5 q307 q308)
     let q310 := Cash.Proof.node q307 q308
     let q311 := Cash.Proof.leaf ⟨0, 1, 1999⟩ q230
     have q312 := Cash.Proof.mulL _ _ _ _ _ _ q309 q304 (@Cash.Proof.aj ℝ q5 q310 q311)
     have q313 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1999⟩) (⟨0, 1, 999⟩) (@Cash.Proof.epsR ℝ q5 q68) rfl
     have q314 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1999⟩) (⟨1, 0, 1999⟩) (@Cash.Proof.epsR ℝ q5 q225) rfl
     have q315 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1999⟩) (⟨1, 0, 1999⟩) (@Cash.Proof.epsR ℝ q5 q36) rfl
     let q316 := Cash.Proof.leaf ⟨1, 0, 1999⟩ q225
     have q317 := @Cash.Proof.aj ℝ q5 q316 (Cash.Proof.leaf ⟨1, 0, 1999⟩ q36)
     let q318 := Cash.Proof.node q316 (Cash.Proof.leaf ⟨1, 0, 1999⟩ q36)
     have q319 := Cash.Proof.mulL _ _ _ _ _ _ q313 (Cash.Proof.mulL _ _ _ _ _ _ q314 q315 q317) (@Cash.Proof.aj ℝ q5 q69 q318)
     have q320 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q310 q311) (Cash.Proof.node q69 q318)
     have q321 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q303 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q312 q319 q320)
     have q322 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q181) rfl
     have q323 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 999⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1999⟩) (@Cash.Proof.epsR ℝ q5 q36) rfl
     have q324 := Cash.Proof.mulL _ _ _ _ _ _ q322 q323 (@Cash.Proof.aj ℝ _ _ _)
     let q326 := Cash.Proof.leaf ⟨1, 0, 1⟩ q181
     let q327 := Cash.Proof.node q326 q311
     have q328 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q311 q326) (@Cash.Proof.aj ℝ q5 q310 q327)
     have q329 := @Cash.Proof.cLeaf ℝ q5 q36 (⟨1, 0, 1999⟩) (⟨0, 1, 1999⟩) rfl
     have q330 := @Cash.Proof.left1 ℝ _ q316 (Cash.Proof.leaf ⟨1, 0, 1999⟩ q36) (Cash.Proof.leaf ⟨0, 1, 1999⟩ q36) Cash.Proof.z q316 q329 (@Cash.Proof.azr ℝ q5 q316)
     have q331 := Cash.Proof.left1 _ _ _ _ _ q330 (@Cash.Proof.aj ℝ q5 q69 q316)
     have q332 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q310 q327) (Cash.Proof.node q69 q316)
     let q334 := Cash.Proof.node q308 q259
     have q335 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q259 q308) (@Cash.Proof.aj ℝ q5 q307 q334)
     have q336 := @Cash.Proof.cLeaf ℝ q5 q230 (⟨1, 0, 1999⟩) (⟨0, 1, 1999⟩) rfl
     have q337 := @Cash.Proof.right1 ℝ _ q326 q311 q237 Cash.Proof.z q326 q336 (@Cash.Proof.azr ℝ q5 q326)
     let q338 := Cash.Proof.node q236 q326
     have q339 := @Cash.Proof.left1 ℝ _ q236 q237 q327 q326 q338 q337 (@Cash.Proof.aj ℝ q5 q236 q326)
     let q340 := Cash.Proof.node q307 q334
     have q341 := Cash.Proof.both _ _ _ _ _ _ _ q335 q339 (@Cash.Proof.aj ℝ q5 q340 q338)
     have q342 := @Cash.Proof.cLeaf ℝ q5 q225 (⟨0, 1, 1999⟩) (⟨1, 0, 1999⟩) rfl
     let q343 := Cash.Proof.node q69 q264
     have q344 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q264 q69) q342 (@Cash.Proof.azr ℝ q5 q343)
     have q345 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q340 q338) q343
     have q347 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q9 q8 q156 q113 _ (@Cash.Proof.normAtom ℝ q5 q9) q114 (@Cash.Proof.ajs ℝ _ q156 q113)) (And.left (@Cash.Rules.max_rule ℝ q5 q8 0))
     have q348 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q292 rfl
     have q349 := Cash.Proof.preL q35 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q10)
     have q350 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q349 rfl
     have q351 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q296) (Cash.Proof.leaf ⟨1, 0, 0⟩ q184)
     have q352 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q54 q347 (Cash.Proof.mulR _ _ _ _ _ _ q348 q350 q351)
     have q353 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1999⟩) (⟨0, 1, 1999⟩) (@Cash.Proof.epsR ℝ q5 q296) rfl
     have q354 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1999⟩) (⟨1, 0, 1999⟩) (@Cash.Proof.epsR ℝ q5 q184) (@Eq.refl Bool true)
     let q355 := Cash.Proof.leaf ⟨0, 1, 1999⟩ q296
     let q356 := Cash.Proof.leaf ⟨1, 0, 1999⟩ q184
     have q357 := Cash.Proof.mulL _ _ _ _ _ _ q353 q354 (@Cash.Proof.aj ℝ q5 q355 q356)
     have q358 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q352 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1999⟩) rfl) q357
     have q359 := Cash.Proof.preR ((Nat.cast k)⁻¹) _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q61)
     have q360 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 999⟩) (⟨50000, 0, 0⟩) (⟨0, 50, 0⟩) (@Cash.Proof.preL ℝ _ q35 q61 q77 q106 1 q359) (@Eq.refl Bool true)
     have q361 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 999⟩) (⟨1, 0, 0⟩) (⟨0, 1, 999⟩) (@Cash.Proof.epsR ℝ q5 q68) rfl
     have q362 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 999⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1999⟩) q219 rfl
     let q363 := Cash.Proof.node q69 q262
     have q364 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q259 q69 q69 q262 q363 q361 q362 (@Cash.Proof.aj ℝ q5 q69 q262)
     have q365 := Cash.Proof.mulR _ _ _ _ _ _ q364 q360 (@Cash.Proof.ajs ℝ q5 q363 q307)
     have q366 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50000, 0, 0⟩) (⟨50000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q77) rfl
     have q367 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q368 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q5 q213) rfl
     have q369 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q259
     have q370 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q259 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q259 (Cash.Proof.node (Cash.Proof.leaf
       ⟨1, 0, 0⟩ Cash.Proof.eps) q259) q367 q368 q369
     let q371 := Cash.Proof.leaf ⟨50000, 0, 0⟩ q77
     have q372 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q259) q371
     have q373 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q307
     let q374 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q307
     have q375 := Cash.Proof.left0 _ _ _ _ _ q373 (@Cash.Proof.aj ℝ q5 q374 q259)
     have q376 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q374 q259) (Cash.Proof.node q363 q371)
     have q377 := Cash.Proof.both _ _ _ _ _ _ _ q375 (@Cash.Proof.ajs ℝ q5 q371 q363) q376
     have q378 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q370 q366 q372) q365 q377
     have q379 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q213) rfl
     have q380 := Cash.Proof.mLeaf _ _ _ (⟨0, 50, 0⟩) (⟨0, 1, 0⟩) (⟨50, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q294) rfl
     let q381 := Cash.Proof.leaf ⟨50, 0, 0⟩ q294
     have q382 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q381
     let q383 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q381
     have q384 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q161 q380 q382) q379 (@Cash.Proof.aj ℝ q5 q383 q239)
     have q385 := Cash.Proof.mLeaf _ _ _ (⟨50000, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 50000, 0⟩) (@Cash.Proof.epsR ℝ q5 q77) rfl
     have q386 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1999⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1999⟩) (@Cash.Proof.epsR ℝ q5 q223) rfl
     let q387 := Cash.Proof.node q136 q245
     have q388 := @Cash.Proof.mulL ℝ _ q69 q262 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q136 q245 q387 q162 q386 (@Cash.Proof.aj ℝ q5 q136 q245)
     let q389 := Cash.Proof.leaf ⟨0, 50000, 0⟩ q77
     have q390 := Cash.Proof.mulL _ _ _ _ _ _ q388 q385 (@Cash.Proof.aj ℝ q5 q387 q389)
     let q391 := Cash.Proof.node q387 q389
     have q392 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q383 q239) q391
     have q393 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q144 q378) (Cash.Proof.mulL _ _ _ _ _ _ q384 q390 q392)
     let q394 := Cash.Proof.node q355 q239
     have q395 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q355 q239) (@Cash.Proof.aj ℝ q5 q383 q394)
     let q396 := Cash.Proof.node q383 q394
     have q397 := Cash.Proof.left0 _ _ _ _ _ q395 (@Cash.Proof.aj ℝ q5 q396 q356)
     have q398 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q396 q356) q391
     have q399 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q358 q393 (Cash.Proof.right0 _ _ _ _ _ q397 q398)
     have q400 := @Cash.Proof.cLeaf ℝ q5 q294 (⟨0, 50, 0⟩) (⟨50, 0, 0⟩) rfl
     have q401 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q402 := @Cash.Proof.right1 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q381 q307 Cash.Proof.z (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q400 q401
     have q403 := @Cash.Proof.cLeaf ℝ q5 q296 (⟨1, 0, 1999⟩) (⟨0, 1, 1999⟩) rfl
     have q404 := @Cash.Proof.cLeaf ℝ q5 q213 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q405 := @Cash.Proof.both ℝ _ q308 q259 q355 q239 Cash.Proof.z Cash.Proof.z Cash.Proof.z q403 q404 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q406 := @Cash.Proof.both ℝ _ q307 q334 q383 q394 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) Cash.Proof.z (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q402 q405 q401
     let q407 := Cash.Proof.node q236 q356
     have q408 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q236 q356) (@Cash.Proof.aj ℝ q5 q407 q326)
     have q409 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q407 q326)
     have q410 := @Cash.Proof.cLeaf ℝ q5 q68 (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
     have q411 := @Cash.Proof.cLeaf ℝ q5 q223 (⟨1, 0, 1999⟩) (⟨0, 1, 1999⟩) rfl
     have q412 := @Cash.Proof.left0 ℝ _ q262 q246 q245 Cash.Proof.z q246 q411 (@Cash.Proof.azl ℝ q5 q246)
     have q413 := @Cash.Proof.both ℝ _ q69 q264 q136 q245 Cash.Proof.z q246 q246 q410 q412 (@Cash.Proof.azl ℝ q5 q246)
     have q414 := @Cash.Proof.right0 ℝ _ q387 q389 q343 q246 (Cash.Proof.node q246 q389) q413 (@Cash.Proof.aj ℝ q5 q246 q389)
     have q415 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q406 q408 q409) q414 (@Cash.Proof.aj ℝ _ _ _)
     have q417 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q418 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q81) rfl
     have q419 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1999⟩) (⟨2, 0, 0⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsR ℝ q5 q184) rfl
     have q420 := @Cash.Proof.mulL ℝ _ q236 q356 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q169 q185 q186 q418 q419 (@Cash.Proof.aj ℝ q5 q169 q185)
     have q421 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q181) rfl
     let q422 := Cash.Proof.leaf ⟨1, 0, 0⟩ q181
     have q423 := Cash.Proof.mulL _ _ _ _ _ _ q420 q421 (@Cash.Proof.aj ℝ q5 q186 q422)
     let q424 := Cash.Proof.node q186 q422
     have q425 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q424
     have q426 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q84) rfl
     have q427 := Cash.Proof.mLeaf _ _ _ (⟨0, 50000, 0⟩) (⟨2, 0, 0⟩) (⟨0, 100000, 0⟩) (@Cash.Proof.epsR ℝ q5 q77) rfl
     have q428 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q84) q171
     have q429 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q424) q191
     have q430 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q417 q423 q425) (Cash.Proof.mulL _ _ _ _ _ _ q426 q427 q428) q429
     have q432 := @Cash.Proof.cLeaf ℝ q5 q181 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q433 := @Cash.Proof.cLeaf ℝ q5 q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q434 := @Cash.Proof.cLeaf ℝ q5 q184 (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
     have q435 := @Cash.Proof.both ℝ _ q86 (Cash.Proof.leaf ⟨0, 1, 999⟩ q184) q169 q185 Cash.Proof.z Cash.Proof.z Cash.Proof.z q433 q434 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q436 := Cash.Proof.both _ _ _ _ _ _ _ q435 q432 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q437 := Cash.Proof.both _ _ _ _ _ _ _ q166 q436 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q438 := Cash.Proof.both _ _ _ _ _ _ _ q178 q167 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q439 := Cash.Proof.both _ _ _ _ _ _ _ q437 q438 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q443 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q444 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q181) rfl
     have q445 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q81) rfl
     have q446 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1999⟩) (@Cash.Proof.epsR ℝ q5 q184) rfl
     let q447 := Cash.Proof.leaf ⟨0, 1, 1⟩ q81
     let q448 := Cash.Proof.leaf ⟨0, 1, 1999⟩ q184
     have q449 := Cash.Proof.mulL _ _ _ _ _ _ q445 q446 (@Cash.Proof.aj ℝ q5 q447 q448)
     let q450 := Cash.Proof.node q447 q448
     have q451 := Cash.Proof.mulL _ _ _ _ _ _ q449 q444 (@Cash.Proof.aj ℝ q5 q450 q326)
     let q452 := Cash.Proof.node q450 q326
     have q453 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q452
     have q454 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q84) rfl
     have q455 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000, 0⟩) (⟨0, 1, 1⟩) (⟨50000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q77) rfl
     let q456 := Cash.Proof.leaf ⟨1, 0, 1⟩ q84
     have q457 := Cash.Proof.mulL _ _ _ _ _ _ q454 q455 (@Cash.Proof.aj ℝ q5 q456 q371)
     let q458 := Cash.Proof.node q456 q371
     have q459 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q452) q458
     have q460 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q443 q451 q453) q457 q459
     have q461 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q61) rfl
     have q462 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q94 rfl
     have q463 := Cash.Proof.preL q9 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q61)
     have q464 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1999⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1999⟩) (Cash.Proof.preL q35 _ _ _ 1 q463) (@Eq.refl Bool true)
     let q465 := Cash.Proof.leaf ⟨0, 1, 1⟩ q97
     let q466 := Cash.Proof.leaf ⟨0, 1, 1999⟩ q150
     have q467 := Cash.Proof.mulL _ _ _ _ _ _ q462 q464 (@Cash.Proof.aj ℝ q5 q465 q466)
     have q468 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q62 rfl
     let q469 := Cash.Proof.node q465 q466
     let q470 := Cash.Proof.leaf ⟨1, 0, 1⟩ q66
     have q471 := Cash.Proof.mulL _ _ _ _ _ _ q467 q468 (@Cash.Proof.ajs ℝ q5 q469 q470)
     let q472 := Cash.Proof.node q470 q469
     have q473 := Cash.Proof.mulL _ _ _ _ _ _ q461 q471 (@Cash.Proof.ajs ℝ q5 q135 q472)
     have q474 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q100 rfl
     have q475 := Cash.Proof.mLeaf _ _ _ (⟨50000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨50000, 0, 0⟩) q102 rfl
     let q476 := Cash.Proof.leaf ⟨1, 0, 1⟩ q104
     let q477 := Cash.Proof.leaf ⟨50000, 0, 0⟩ q106
     have q478 := Cash.Proof.mulL _ _ _ _ _ _ q474 q475 (@Cash.Proof.ajs ℝ q5 q476 q477)
     have q479 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q472 q135) (Cash.Proof.node q477 q476)
     have q481 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q66) (@Eq.refl Bool true)
     have q482 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q97) (@Eq.refl Bool true)
     have q483 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1999⟩) (⟨0, 2, 0⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsR ℝ q5 q150) (@Eq.refl Bool true)
     let q484 := Cash.Proof.leaf ⟨1, 0, 999⟩ q150
     have q485 := Cash.Proof.mulL _ _ _ _ _ _ q482 q483 (@Cash.Proof.aj ℝ q5 q270 q484)
     let q486 := Cash.Proof.leaf ⟨0, 1, 0⟩ q66
     let q487 := Cash.Proof.node q270 q484
     have q488 := Cash.Proof.mulL _ _ _ _ _ _ q481 q485 (@Cash.Proof.aj ℝ q5 q486 q487)
     have q489 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q61) rfl
     let q490 := Cash.Proof.node q486 q487
     have q491 := Cash.Proof.mulL _ _ _ _ _ _ q488 q489 (@Cash.Proof.aj ℝ q5 q490 q271)
     have q492 := Cash.Proof.mLeaf _ _ _ (⟨50000, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 100000, 0⟩) (@Cash.Proof.epsR ℝ q5 q106) (@Eq.refl Bool true)
     have q493 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q104) (@Eq.refl Bool true)
     let q494 := Cash.Proof.node q275 q276
     have q495 := @Cash.Proof.mulL ℝ _ q477 q476 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q275 q276 q494 q492 q493 (@Cash.Proof.aj ℝ q5 q275 q276)
     let q496 := Cash.Proof.node q490 q271
     have q497 := Cash.Proof.mulL _ _ _ _ _ _ q491 q495 (@Cash.Proof.aj ℝ q5 q496 q494)
     have q498 := @Cash.Proof.ajs ℝ q5 q486 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     let q499 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q486
     have q500 := Cash.Proof.left0 _ _ _ _ _ q498 (@Cash.Proof.aj ℝ q5 q499 q487)
     let q501 := Cash.Proof.node q499 q487
     have q502 := Cash.Proof.left0 _ _ _ _ _ q500 (@Cash.Proof.aj ℝ q5 q501 q271)
     have q503 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q501 q271) q494
     have q505 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q506 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q486 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) Cash.Proof.z q486 q505 (@Cash.Proof.azl ℝ q5 q486)
     have q507 := @Cash.Proof.right0 ℝ _ q499 q487 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q486 q490 q506 (@Cash.Proof.aj ℝ q5 q486 q487)
     have q508 := @Cash.Proof.right0 ℝ _ q501 q271 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q490 q496 q507 (@Cash.Proof.aj ℝ q5 q490 q271)
     let q509 := Cash.Proof.node q275 q136
     have q510 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q136 q275) (@Cash.Proof.aj ℝ q5 q509 q276)
     have q511 := @Cash.Proof.aj ℝ q5 q496 (Cash.Proof.node q509 q276)
     have q513 := @Cash.Proof.cLeaf ℝ q5 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q514 := @Cash.Proof.cLeaf ℝ q5 q150 (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
     have q515 := @Cash.Proof.both ℝ _ q98 q151 q270 q484 Cash.Proof.z Cash.Proof.z Cash.Proof.z q268 q514 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q516 := @Cash.Proof.both ℝ _ q67 q152 q486 q487 Cash.Proof.z Cash.Proof.z Cash.Proof.z q513 q515 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q517 := @Cash.Proof.both ℝ _ q154 q96 q490 q271 Cash.Proof.z Cash.Proof.z Cash.Proof.z q516 q269 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q518 := Cash.Proof.both _ _ _ _ _ _ _ q273 q410 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q519 := @Cash.Proof.left0 ℝ _ q122 q113 q509 Cash.Proof.z q113 q518 (@Cash.Proof.azl ℝ q5 q113)
     have q520 := @Cash.Proof.left1 ℝ _ q156 q105 q276 Cash.Proof.z q156 q274 (@Cash.Proof.azr ℝ q5 q156)
     have q521 := @Cash.Proof.both ℝ _ q124 q157 q509 q276 q113 q156 (Cash.Proof.node q113 q156) q519 q520 (@Cash.Proof.aj ℝ q5 q113 q156)
     have q522 := Cash.Proof.both _ _ _ _ _ _ _ q517 q521 (@Cash.Proof.azl ℝ q5 (Cash.Proof.node q113 q156))
     have q524 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q525 := Cash.Proof.both _ _ _ _ _ _ _ q112 q524 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q528 := @Cash.Proof.cLeaf ℝ q5 q213 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q529 := @Cash.Proof.normNeg ℝ _ q212 q215 q255 (@Cash.Proof.normAtom ℝ q5 q212) q528
     have q530 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q255
     have q531 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q255) q89
     have q532 := Cash.Proof.normSub _ _ _ _ _ q80 q529 (Cash.Proof.left0 _ _ _ _ _ q530 q531)
     have q533 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q532 ha
     have q534 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨1, 0, 1⟩) (⟨50000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q77) rfl
     have q535 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q536 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q213) rfl
     have q537 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q255 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q259 (Cash.Proof.node (Cash.Proof.leaf
       ⟨1, 0, 0⟩ Cash.Proof.eps) q259) q535 q536 q369
     have q538 := Cash.Proof.hmul _ _ _ _ _ q533 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q537 q534 q372)
     have q539 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q212) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normNeg ℝ _ _ _ _ q87 (@Cash.Proof.both ℝ _ q86 q85 q169 _ _ _ _ q433 q178 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)))
       (@Cash.Proof.both ℝ _ q169 _ q86 q85 _ _ _ q82 q197 (@Cash.Proof.azl ℝ q5 Cash.Proof.z))) (@Cash.Proof.right0 ℝ _ q86 q85 q215 _ _ (@Cash.Proof.aj ℝ _ q215 q86) (@Cash.Proof.aj ℝ _ _ q85))
     have q540 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 (a - q6)))
     have q541 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q539 (And.left q540)
     have q542 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q84) rfl
     have q543 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q81) rfl
     have q544 := Cash.Proof.mulL _ _ _ _ _ _ q233 q543 (@Cash.Proof.aj ℝ q5 q239 q447)
     have q545 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q239 q447) q456
     have q546 := Cash.Proof.hmul _ _ _ _ _ q541 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q544 q542 q545)
     have q547 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have q548 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q447
     have q549 := @Cash.Proof.right0 ℝ _ q239 q447 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q259) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q447)
       (Cash.Proof.left1 _ _ _ _ _ q404 q547) q548
     have q550 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q447) q458
     have q551 := Cash.Proof.both _ _ _ _ _ _ _ q549 (@Cash.Proof.ajs ℝ q5 q371 q456) q550
     have q552 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q538 q546 q551
     have q553 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q552 q60 (@Cash.Proof.mulL ℝ _ _ q458 q135 _ _ _ (@Cash.Proof.mulL ℝ _ _ q447 q135 q135 q465 _ q461 q462 (@Cash.Proof.ajs ℝ _ q135 q465)) q478 (@Cash.Proof.aj ℝ _ _ _))
     have q554 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q97) rfl
     have q555 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q61) rfl
     have q556 := @Cash.Proof.mulL ℝ _ q465 q135 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q98 q96 q109 q554 q555 (@Cash.Proof.aj ℝ q5 q98 q96)
     have q557 := Cash.Proof.mLeaf _ _ _ (⟨50000, 0, 0⟩) (⟨2, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q106) rfl
     have q558 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q104) rfl
     have q559 := @Cash.Proof.mulL ℝ _ q477 q476 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q107 q105 (Cash.Proof.node q107 q105) q557 q558 (@Cash.Proof.aj ℝ q5 q107 q105)
     have q560 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q553 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q556 q559 q110)
     have q565 := fun (q1 : ¬q3 ≤ d) => have q41 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q40 (Cash.Proof.negLE _ _ _ q1) :); have q127 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q41 q60 q70) q119
       (Cash.Proof.both _ _ _ _ _ _ _ q121 q125 q126) :); have q160 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q127 (Cash.Proof.heqMul _ _ _ q144 q149) (Cash.Proof.both _ _ _ _ _ _ _ q155 q158 q159) :);
       have q325 := (Cash.Proof.hmul _ _ _ _ _ q41 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q324 :); have q333 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q321 q325 (Cash.Proof.both _ _ _ _ _ _ _ q328 q331 q332) :);
       have q346 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q267 q333 (Cash.Proof.both _ _ _ _ _ _ _ q341 q344 q345) :); have q416 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q346 q399 q415 :);
       have q431 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q416 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q430 :); have q441 := (fun (q209 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.node q86 (Cash.Proof.leaf ⟨0, 1, 999⟩ q184)) q187)) q90)) => have q440 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q209 q431 q439 :); (Cash.Proof.hfalse q440 :) :);
       have q442 := (Or.resolve_right (Or.imp q195 q207 (And.right q208)) q441 :); have q480 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q442 q460) (Cash.Proof.mulL _ _ _ _ _ _ q473 q478 q479) :);
       have q504 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q480 q497) (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) (Cash.Proof.left0 _ _ _ _ _ q502 q503) :); have q512 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
       (Cash.Proof.heqMul _ _ _ q144 q164) q504 (Cash.Proof.both _ _ _ _ _ _ _ q508 q510 q511) :); have q523 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q160 q512 q522 :); have q527 := (fun
       (q24 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q14 q15)) => have q526 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q523 q525 :); (Cash.Proof.hfalse q526 :) :);
       have q561 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q560 (Cash.Proof.hmul _ _ _ _ _ q41 q60 q70) (@Cash.Proof.both ℝ _ q109 _ q67 q69 _ _ _ (@Cash.Proof.left0 ℝ _ q98 q96 q67 q120 _ (@Cash.Proof.ajs ℝ _ q98 q67)
       (@Cash.Proof.aj ℝ q5 q120 q96)) (@Cash.Proof.left0 ℝ _ q107 q105 q69 q122 _ (@Cash.Proof.aj ℝ _ q107 q69) (@Cash.Proof.aj ℝ _ q122 q105)) (@Cash.Proof.aj ℝ _ _ _)) :); have q562 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q561
       (Cash.Proof.heqMul _ _ _ q144 q149) (@Cash.Proof.both ℝ _ _ _ q151 q156 _ _ _ q155 (@Cash.Proof.left1 ℝ _ q122 q105 q156 q157 _ (@Cash.Proof.ajs ℝ q5 q105 q156) (@Cash.Proof.aj ℝ _ q122 q157)) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q563 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q562 q512 (@Cash.Proof.both ℝ _ _ _ q496 _ _ q156 q156 q517 (@Cash.Proof.both ℝ _ q122 q157 q509 q276 _ q156 q156 q518 q520 (@Cash.Proof.azl ℝ _ q156))
       (@Cash.Proof.azl ℝ _ q156)) :); have q564 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_left (Or.imp q18 q22 q23) q527) q563 q524 :); (Cash.Proof.hfalse q564 :)
     exact Classical.byContradiction q565)

variable {K : Type} [Field K] {G : Game K}

/-- All node requests in an initial segment k < n. -/
def Through (P : G.Scope → ℕ → ℝ → Prop) (n : ℕ) (U : G.Scope) :=
  ∀ k < n, 1 ≤ k → ∀ a, Center k a → P U k a

open Game

/-- Goal with overlap: produce P for all centers within tolerance. -/
theorem share (ht : 32 ≤ t)
    (P : G.Scope → ℕ → ℝ → Prop)
    (mono : ∀ U V, V ⊆ U → ∀ k a, P U k a → P V k a)
    (step : ∀ k, 1 ≤ k → ∀ a, Center k a → ∀ U, Through P k U →
      G.Get (precision t k) (fun V => V ⊆ U →
        ∀ b, |a-b| ≤ 0.001 * radius t k → P V k b))
    (n : ℕ) (hn : 1 ≤ n) :
    G.Get t (Through P n) := by
  suffices h : G.Win (exp (-t) * (1-1/n)) (Through P n) from
    h.weaken (by (set_option backward.isDefEq.respectTransparency false in
                  let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                  have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                    (@Cash.Proof.azr ℝ _ _)) (exp_pos (-t))
                  have q6 := fun (q4 : @LT.lt ℝ _ 0 ((Nat.cast n)⁻¹)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                    (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q4
                  let q8 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
                  have q9 := @Cash.Proof.cLeaf ℝ q2 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q9
                  have q11 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                  have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q10 q11
                  have q14 := fun (q7 : @LE.le ℝ _ (Nat.cast n) 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 q7
                  have q15 := And.right (@Cash.Rules.inv_rule ℝ q2 (Nat.cast n))
                  have q17 := @Cash.Proof.sendCmp ℝ q2 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 1 n hn
                  have q18 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 1) q18
                  have q20 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                  have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q19 q20
                  have q22 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
                  have q23 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q21 q17) (Cash.Proof.right0 _ _ _ _ _ q18 q22)
                  have q24 := @Cash.Proof.cLeaf ℝ q2 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q26 := fun (q16 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)) => have q25 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q16 q23 q24 :); (Cash.Proof.hfalse q25 :)
                  have q27 := Or.resolve_right (Or.imp q6 q14 (And.left (And.right q15))) q26
                  have q28 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Nat.cast n)⁻¹ 1 Cash.Proof.eps)
                  have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (rexp (-t)) _ _ _ 1 q28) rfl
                  have q30 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n)⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q31 := Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ _ _) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normAtom ℝ _ _)
                    (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q28 rfl))) q30
                  have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q31 (@Cash.Proof.aj ℝ _ _ _)
                  have q33 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (rexp (-t)) 1 Cash.Proof.eps)
                  have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                  have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (rexp (-t)) _ _ _ 1 q28) rfl
                  have q36 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp (-t)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp (-t)) 1 (Cash.Proof.pre (Nat.cast n)⁻¹ 1 Cash.Proof.eps)))
                  have q37 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp (-t))) q32 (Cash.Proof.mulR _ _ _ _ _ _ q34 q35 q36)
                  have q38 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (rexp (-t)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp (-t))) q38
                  have q40 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp (-t)) 1 (Cash.Proof.pre (Nat.cast n)⁻¹ 1 Cash.Proof.eps)))
                  have q41 := Cash.Proof.normSub _ _ _ _ _ q37 q39 (Cash.Proof.left1 _ _ _ _ _ q38 q40)
                  have q44 := fun (q1 : ¬rexp (-t) * (1 - 1 / Nat.cast n) ≤ rexp (-t)) => have q42 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q41 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                    have q43 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q3 q27 q29) q42 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) :); (Cash.Proof.hfalse q43 :)
                  exact Classical.byContradiction q44))
  induction n, hn using Nat.le_induction with
  | base => exact Win.pure (by simp) (fun _ k h g => by omega)

  | succ k hk ih =>
    obtain ⟨s,small,c,cover⟩ := centers ht hk
    let g := 10 * (t + log k)
    have e : exp (-g) ≤ exp (-t)/(k*(k+1 : ℝ)) := by
      have : (k:ℝ)+1 ≤ 2*k := by (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                  have q4 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)
                                  have q5 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q4 rfl
                                  have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 (Nat.cast k)) q5
                                  have q7 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                  have q8 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                  have q9 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast k)) (@Cash.Proof.normOne ℝ q3) q8
                                  have q10 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q11 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps))
                                  have q12 := Cash.Proof.normSub _ _ _ _ _ q9 (Cash.Proof.normNeg _ _ _ q6 q7) (Cash.Proof.left1 _ _ _ _ _ q10 q11)
                                  have q14 := @Cash.Proof.sendCmp ℝ q3 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 1 k hk
                                  have q15 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 1) q15
                                  have q17 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                  have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast k)) q16 q17
                                  have q19 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q20 := Cash.Proof.both _ _ _ _ _ _ _ q15 q19 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                  have q22 := fun (q1 : @Not (@LE.le ℝ _ (Nat.cast k + 1) (2 * Nat.cast k))) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :);
                                    have q21 := (Cash.Proof.hadd _ _ _ _ _ q13 (Cash.Proof.certify _ _ _ _ q18 q14) q20 :); (Cash.Proof.hfalse q21 :)
                                  exact Classical.byContradiction q22)
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := rexp (-t)
       let q3 : ℝ := Nat.cast k * (Nat.cast k + 1)
       let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
       let q6 := Cash.Proof.pre (log (Nat.cast k)) 1 Cash.Proof.eps
       let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
       have q8 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast k)) (@Cash.Proof.normAtom ℝ q5 (log (Nat.cast k)))
       have q9 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q10 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
       let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
       have q12 := Cash.Proof.left0 _ _ _ _ _ q9 (@Cash.Proof.azl ℝ q5 q11)
       have q13 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
       have q14 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q15 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q16 := Cash.Proof.both _ _ _ _ _ _ _ q14 q15 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q17 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q18 := Cash.Proof.both _ _ _ _ _ _ _ q9 q17 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q19 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q10) rfl
       have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 (Nat.cast k)) q19
       have q21 := Cash.Proof.normSub _ _ _ _ _ q20 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ q11 _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast k)) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ q11 _))
         (@Cash.Proof.both ℝ _ _ q11 _ _ _ _ _ q14 q17 (@Cash.Proof.azl ℝ q5 Cash.Proof.z))) (@Cash.Proof.right1 ℝ _ _ _ _ q11 _ (@Cash.Proof.aLeaf ℝ _ q10 _ _ _ rfl) (@Cash.Proof.aj ℝ _ _ q11))
       have q22 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 this
       have q23 := Cash.L.negD _ _ 6 q16 (Cash.L.negD _ _ 5 q18 (Cash.L.packD _ _ q22))
       have q25 := fun (q4 : Cash.L.D q7 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q8 (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q12 (@Cash.Proof.azr ℝ q5 q7) _ 1 5 _ (@Cash.L.topD ℝ q5 q11) q13 q23 q4 rfl
       have q26 := @Cash.L.unpackD ℝ q5 q7 Cash.Proof.Kind.ge (Cash.L.refute _ _ q25)
       have q27 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
       have q28 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
       have q29 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q30 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
       have q31 := Cash.L.log2Upper _ _ q28 (Cash.Proof.left1 _ _ _ _ _ q29 q30)
       have q32 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
       have q33 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
       have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q33 rfl
       have q35 := Cash.Proof.mulL _ _ _ _ _ _ q32 q34 (@Cash.Proof.aj ℝ _ _ _)
       have q36 := Cash.L.posScaleD _ _ _ 1 q27 q35 (Cash.L.packD _ _ q31)
       have q37 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q36
       have q38 := @Cash.Proof.hpos ℝ q5 (⟨995729688499632879, 0, 399999999⟩) rfl
       have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨995729688499632879, 0, 399999999⟩) (⟨995729688499632879, 0, 399999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
       have q40 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨995729688499632879, 0, 399999999⟩) (⟨0, 14365342641, 3⟩) q33 rfl
       have q41 := Cash.Proof.mulL _ _ _ _ _ _ q39 q40 (@Cash.Proof.aj ℝ _ _ _)
       let q42 := log q3
       let q43 := Cash.Proof.pre q42 1 Cash.Proof.eps
       have q44 := @Cash.Proof.cLeaf ℝ q5 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q45 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q42) q44
       let q46 := log q3⁻¹
       let q47 := Cash.Proof.pre q46 1 Cash.Proof.eps
       have q48 := @Cash.Proof.cLeaf ℝ q5 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q46) q48
       let q50 := Cash.Proof.leaf ⟨0, 1, 0⟩ q47
       have q51 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q43) q50
       have q52 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q45 q49 q51) (And.right (And.right (Cash.L.Rules.inv q3)))
       have q53 := @Cash.Proof.cLeaf ℝ q5 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q54 := @Cash.Proof.cLeaf ℝ q5 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
       let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q47
       have q57 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q43) q50 q55 q56 Cash.Proof.z Cash.Proof.z Cash.Proof.z q53 q54 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q58 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q55 q56) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q57 (Cash.L.packD _ _ q52))
       have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR ℝ q5 q43) (@Eq.refl Bool true)
       have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR ℝ q5 q47) rfl
       let q61 := Cash.Proof.leaf ⟨1, 0, 7⟩ q43
       have q62 := @Cash.Proof.aj ℝ q5 q61 (Cash.Proof.leaf ⟨1, 0, 7⟩ q47)
       have q63 := Cash.Proof.heqMul _ _ _ q58 (Cash.Proof.mulL _ _ _ _ _ _ q59 q60 q62)
       let q65 := Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps
       let q66 := Cash.Proof.pre q2 1 q65
       let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
       let q68 := Cash.Proof.pre (Cash.L.Lg q67) 1 Cash.Proof.eps
       let q69 := Cash.Proof.leaf ⟨1, 0, 0⟩ q68
       let q70 := Cash.Proof.pre (log q2) 1 Cash.Proof.eps
       let q71 := Cash.Proof.leaf ⟨0, 1, 0⟩ q70
       let q72 := Cash.Proof.node q69 (Cash.Proof.node q71 q50)
       have q73 := @Cash.Proof.ajs ℝ q5 q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
       have q74 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast k)) (@Cash.Proof.normOne ℝ q5) q73
       have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q10) rfl
       have q76 := Cash.Proof.preB (Nat.cast k) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
       have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 rfl
       let q78 : ℝ := Cash.Proof.pre (Nat.cast k) 2 Cash.Proof.eps
       have q79 := @Cash.Proof.ajs ℝ q5 q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q78)
       have q80 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast k)) q74 (Cash.Proof.mulR _ _ _ _ _ _ q75 q77 q79)
       have q81 := Cash.Proof.invOther _ _ _ _ q80 q80 (@Cash.Proof.normAtom ℝ _ _)
       have q82 := Cash.L.linkGiven _ _ _ q81 (@Cash.Proof.normAtom ℝ q5 q46)
       have q83 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q65)
       have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 rfl
       have q85 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 (log q2))
       let q86 := Cash.Proof.leaf ⟨1, 0, 0⟩ q70
       have q87 := @Cash.Proof.cLeaf ℝ q5 q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q88 := Cash.Proof.both _ _ _ _ _ _ _ q87 q54 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q89 := @Cash.Proof.left1 ℝ _ q69 (Cash.Proof.node q71 q50) (Cash.Proof.node q86 q56) Cash.Proof.z q69 q88 (@Cash.Proof.azr ℝ q5 q69)
       have q90 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q85 q82 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q67) q84 (@Cash.Proof.aj ℝ q5 q86 q56) q89
       have q92 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
         (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-t)))
       have q94 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q3))
       have q100 := @Cash.Proof.cLeaf ℝ q5 q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q101 := Cash.Proof.both _ _ _ _ _ _ _ q100 q17 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q102 := @Cash.Proof.azl ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q78) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10))
       have q103 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (Cash.Proof.normNeg _ _ _ q80 q101) q102
       have q108 := fun (q106 : Cash.L.D q11 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q8 (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q12 (@Cash.Proof.azr ℝ q5 q7) _ 1 5 _ q106 q13 q23 (@Cash.L.topD ℝ q5 q7) rfl
       let q110 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q11
       have q111 := Cash.L.linkNeg _ _ _ (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q14
       have q112 := Cash.Proof.left0 _ _ _ _ _ q14 (@Cash.Proof.azl ℝ q5 q11)
       have q114 := fun (q109 : Cash.L.D q110 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q8 q111 q112 (@Cash.Proof.azr ℝ q5 q7) _ 2 _ _ (Cash.L.refute _ _ q108) (Cash.L.negD _ _ 1 q14 q13) q109 (@Cash.L.topD ℝ q5 q7) rfl
       have q116 := fun (q105 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q78) q11) 6) => Cash.L.Product.conflict _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q75 q77 q79) _ _ _ (Cash.L.refute _ _ q108) (Cash.L.refute _ _ q114) q105 rfl
       have q118 := fun (q99 : q3 ≤ 0) => have q104 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q103 q99 :); have q117 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q104) (Cash.L.negD _ _ _ q101 (Cash.L.refute _ _ q116)) :);
         (Cash.L.botD _ q117 :)
       have q119 := fun (q93 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q65) 6) => have q98 := (fun (q95 : 0 < q3⁻¹) => have q96 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
         (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q95 :); have q97 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q96) q93 :); (Cash.L.botD _ q97 :) :);
         (Or.elim (And.left q94) q98 q118 :)
       have q121 := fun (q91 : Cash.L.D q67 6) => Cash.L.Product.conflict _ _ _ q84 1 _ _ (Cash.L.packD _ _ q92) (Cash.L.refute _ _ q119) q91 rfl
       have q122 := @Cash.L.weaken ℝ _ q67 1 3 rfl (Cash.L.refute _ _ q121)
       have q123 := fun (q64 : Cash.L.D q72 3) => Cash.L.orClash _ _ _ _ q90 q122 q64
       have q124 := @Cash.L.unpackD ℝ q5 q72 Cash.Proof.Kind.eq (Cash.L.refute _ _ q123)
       have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR ℝ q5 q68) rfl
       have q126 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@Cash.Proof.epsR ℝ q5 q70) rfl
       have q127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@Cash.Proof.epsR ℝ q5 q47) rfl
       have q128 := Cash.Proof.mulL _ _ _ _ _ _ q126 q127 (@Cash.Proof.aj ℝ _ _ _)
       let q129 := Cash.Proof.leaf ⟨1, 0, 7⟩ q68
       let q130 := Cash.Proof.leaf ⟨0, 1, 7⟩ q70
       have q131 := @Cash.Proof.aj ℝ q5 q129 (Cash.Proof.node q130 (Cash.Proof.leaf ⟨0, 1, 7⟩ q47))
       have q132 := Cash.Proof.heqMul _ _ _ q124 (Cash.Proof.mulL _ _ _ _ _ _ q125 q128 q131)
       have q133 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
       have q134 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
       have q135 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
       have q136 := Cash.L.log2Lower _ _ q28 (Cash.Proof.left0 _ _ _ _ _ q134 q135)
       have q137 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q138 := Cash.Proof.both _ _ _ _ _ _ _ q134 q137 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q139 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
       have q140 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q33 rfl
       have q141 := Cash.Proof.mulL _ _ _ _ _ _ q139 q140 (@Cash.Proof.aj ℝ _ _ _)
       have q142 := Cash.L.posScaleD _ _ _ 2 q133 q141 (Cash.L.negD _ _ 1 q138 (Cash.L.packD _ _ q136))
       have q143 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
       have q144 := Cash.Proof.both _ _ _ _ _ _ _ q14 q143 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q145 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q144 q142)
       have q146 := @Cash.Proof.hpos ℝ q5 (⟨995729674099632879, 0, 399999999⟩) rfl
       have q147 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨995729674099632879, 0, 399999999⟩) (⟨0, 995729674099632879, 399999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
       have q148 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨995729674099632879, 0, 399999999⟩) (⟨28730685281, 0, 7⟩) q33 rfl
       have q149 := Cash.Proof.mulL _ _ _ _ _ _ q147 q148 (@Cash.Proof.aj ℝ _ _ _)
       let q151 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ q10)) 1 Cash.Proof.eps
       let q152 := Cash.Proof.leaf ⟨1, 0, 0⟩ q151
       let q153 := Cash.Proof.pre (Cash.L.Lg q110) 1 Cash.Proof.eps
       let q154 := Cash.Proof.leaf ⟨0, 1, 0⟩ q153
       let q155 := Cash.Proof.node q152 q154
       have q156 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ q10)
       have q157 := @Cash.Proof.aLeaf ℝ q5 q10 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
       have q158 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q11
       have q159 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q10) rfl
       have q160 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q159 (@Cash.L.topD ℝ q5 q11)
       have q161 := @Cash.Proof.cLeaf ℝ q5 q151 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q162 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q153)
       have q163 := @Cash.Proof.cLeaf ℝ q5 q151 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q164 := @Cash.Proof.cLeaf ℝ q5 q153 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q165 := @Cash.Proof.both ℝ _ q152 q154 (Cash.Proof.leaf ⟨0, 1, 0⟩ q151) (Cash.Proof.leaf ⟨1, 0, 0⟩ q153) Cash.Proof.z Cash.Proof.z Cash.Proof.z q163 q164 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q167 := fun (q150 : Cash.L.D q155 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q110) q156 (Cash.Proof.left1 _ _ _ _ _ q157 q158) (Cash.Proof.left0 _ _ _ _ _ q161 q162) _ _ 6 1
         (Cash.L.refute _ _ q114) q160 (Cash.L.negD _ _ 5 q18 (Cash.L.packD _ _ q22)) (Cash.L.negD _ _ _ q165 q150) (@Eq.refl Bool true)
       have q168 := @Cash.L.unpackD ℝ q5 q155 Cash.Proof.Kind.ge (Cash.L.refute _ _ q167)
       have q169 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR ℝ q5 q151) rfl
       have q170 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@Cash.Proof.epsR ℝ q5 q153) (@Eq.refl Bool true)
       let q171 := Cash.Proof.leaf ⟨1, 0, 7⟩ q151
       let q172 := Cash.Proof.leaf ⟨0, 1, 7⟩ q153
       have q173 := Cash.Proof.mulL _ _ _ _ _ _ q169 q170 (@Cash.Proof.aj ℝ q5 q171 q172)
       have q174 := Cash.Proof.hmul _ _ _ _ _ q168 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 7⟩) rfl) q173
       have q175 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q145 q146 q149) q174 (@Cash.Proof.aj ℝ _ _ _)
       have q176 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q132 q175 (@Cash.Proof.both ℝ _ q129 _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q129 _ _ (@Cash.Proof.aj ℝ _ q129 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)
         (@Cash.Proof.aj ℝ _ _ _))
       let q177 := Cash.Proof.node q129 (Cash.Proof.leaf ⟨28730685281, 0, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
       let q178 := Cash.Proof.node q61 q177
       have q179 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 995729674099632879, 399999999⟩ Cash.Proof.eps) q178
       have q180 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q61 q177) q179
       have q181 := @Cash.Proof.cLeaf ℝ q5 q47 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
       have q182 := @Cash.Proof.right1 ℝ _ q130 (Cash.Proof.leaf ⟨0, 1, 7⟩ q47) (Cash.Proof.leaf ⟨1, 0, 7⟩ q47) Cash.Proof.z q130 q181 (@Cash.Proof.azr ℝ q5 q130)
       let q183 := Cash.Proof.node q171 q172
       have q184 := Cash.Proof.right0 _ _ _ _ _ q182 (@Cash.Proof.aj ℝ q5 q130 q183)
       let q185 := Cash.Proof.node q130 q183
       have q186 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 995729674099632879, 399999999⟩ Cash.Proof.eps) q178) q185
       have q187 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q63 q176 (Cash.Proof.both _ _ _ _ _ _ _ q180 q184 q186)
       have q188 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨995729688499632879, 0, 399999999⟩) (⟨0, 995729674099632879, 399999999⟩) (⟨36, 0, 0⟩) rfl
       have q189 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 14365342641, 3⟩) (⟨28730685281, 0, 7⟩) (⟨0, 1, 7⟩) rfl
       have q190 := @Cash.Proof.aj ℝ q5 q129 (Cash.Proof.leaf ⟨0, 1, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
       let q191 := Cash.Proof.node q129 (Cash.Proof.leaf ⟨0, 1, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
       have q192 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q189 q190) (@Cash.Proof.aj ℝ q5 q61 q191)
       let q193 := Cash.Proof.node q61 q191
       have q194 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨36, 0, 0⟩ Cash.Proof.eps) q193
       have q195 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨36, 0, 0⟩ Cash.Proof.eps) q193) q185
       have q196 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q188 q192 q194) q195
       have q197 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q37 q38 q41) q187 q196
       have q198 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
       let q199 := Cash.Proof.pre (log (rexp (-g))) 1 Cash.Proof.eps
       have q200 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (@Cash.Proof.epsR ℝ q5 q199) rfl
       let q201 := Cash.Proof.pre t 1 Cash.Proof.eps
       have q202 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q201) rfl
       have q203 := Cash.Proof.mulL _ _ _ _ _ _ q200 q202 (@Cash.Proof.aj ℝ _ _ _)
       let q204 := Cash.Proof.leaf ⟨1, 0, 0⟩ q201
       let q205 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 9⟩ q199) q204
       have q206 := Cash.Proof.mulL _ _ _ _ _ _ q198 q203 (@Cash.Proof.aj ℝ q5 q7 q205)
       have q207 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t) (@Cash.Proof.normAtom ℝ q5 (log (Nat.cast k))) (@Cash.Proof.ajs ℝ q5 q204 q7)
       have q208 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q6) rfl
       have q209 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q201) rfl
       have q210 := Cash.Proof.mulR _ _ _ _ _ _ q208 q209 (@Cash.Proof.aj ℝ _ _ _)
       have q211 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 10) q207 q210
       have q212 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
       have q213 := @Cash.Proof.cLeaf ℝ q5 q201 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
       have q214 := Cash.Proof.both _ _ _ _ _ _ _ q212 q213 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q215 := @Cash.Proof.cLeaf ℝ q5 q199 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q216 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log (rexp (-g)))) q215
       let q217 := Cash.Proof.leaf ⟨0, 1, 0⟩ q199
       have q218 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 10, 0⟩ q201) q217
       have q219 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 10, 0⟩ q6) (Cash.Proof.node q217 (Cash.Proof.leaf ⟨0, 10, 0⟩ q201))
       have q220 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q211 q214) q216 (Cash.Proof.left1 _ _ _ _ _ q218 q219)
       have q221 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q220 (And.right (Cash.L.Rules.exp (-g)))
       have q222 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
       have q223 := @Cash.Proof.cLeaf ℝ q5 q199 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q224 := @Cash.Proof.cLeaf ℝ q5 q201 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
       have q225 := Cash.Proof.both _ _ _ _ _ _ _ q223 q224 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q226 := Cash.Proof.both _ _ _ _ _ _ _ q222 q225 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q227 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 9⟩) rfl) q206 (Cash.L.negD _ _ 4 q226 (Cash.L.packD _ _ q221))
       have q228 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q7 q205) Cash.Proof.Kind.eq q227
       have q229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5, 3⟩) (⟨0, 5, 3⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
       have q230 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨0, 5, 3⟩) (⟨0, 1, 7⟩) (@Cash.Proof.epsR ℝ q5 q199) rfl
       have q231 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5, 3⟩) (⟨0, 5, 3⟩) (@Cash.Proof.epsR ℝ q5 q201) rfl
       have q232 := Cash.Proof.mulL _ _ _ _ _ _ q230 q231 (@Cash.Proof.aj ℝ _ _ _)
       let q233 := Cash.Proof.leaf ⟨0, 5, 3⟩ q6
       have q234 := @Cash.Proof.aj ℝ q5 q233 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 7⟩ q199) (Cash.Proof.leaf ⟨0, 5, 3⟩ q201))
       have q235 := Cash.Proof.heqMul _ _ _ q228 (Cash.Proof.mulL _ _ _ _ _ _ q229 q232 q234)
       have q236 := @Cash.Proof.cLeaf ℝ q5 q201 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q237 := Cash.Proof.both _ _ _ _ _ _ _ q87 q236 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q238 := @Cash.Proof.cLeaf ℝ q5 q201 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q239 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 t) q238
       have q240 := @Cash.Proof.cLeaf ℝ q5 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q241 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q2)) q240
       have q242 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q201) q71
       have q243 := @Cash.Proof.normSub ℝ _ (-t) (log q2) (Cash.Proof.leaf ⟨0, 1, 0⟩ q201) q71 (Cash.Proof.node q71 (Cash.Proof.leaf ⟨0, 1, 0⟩ q201)) q239 q241 q242
       have q244 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q243 (And.right (Cash.L.Rules.exp (-t)))
       have q245 := @Cash.L.negD ℝ _ (Cash.Proof.node q71 (Cash.Proof.leaf ⟨0, 1, 0⟩ q201)) (Cash.Proof.node q86 q204) 4 q237 (Cash.L.packD _ _ q244)
       have q246 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q86 q204) Cash.Proof.Kind.eq q245
       have q247 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR ℝ q5 q70) rfl
       have q248 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR ℝ q5 q201) rfl
       have q249 := Cash.Proof.mulL _ _ _ _ _ _ q247 q248 (@Cash.Proof.aj ℝ _ _ _)
       have q251 := @Cash.Proof.cLeaf ℝ q5 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q252 := Eq.trans (@Cash.Rules.div_rule ℝ q5 q2 q3) (@Cash.Proof.normMul ℝ _ q2 _ _ _ q67 (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ _ _) q84)
       have q253 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp (-g))) (Cash.Proof.normNeg _ _ _ q252 q251) (@Cash.Proof.ajs ℝ _ _ _)
       have q255 := @Cash.Proof.cLeaf ℝ q5 q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q256 := Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps
       have q257 := @Cash.Proof.cLeaf ℝ q5 q256 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q258 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q66) (Cash.Proof.leaf ⟨1, 0, 0⟩ q256) q67 (Cash.Proof.leaf ⟨0, 1, 0⟩ q256) Cash.Proof.z Cash.Proof.z Cash.Proof.z q255 q257 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q259 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp (-g))) (@Cash.Proof.normAtom ℝ q5 (log (rexp (-g))))
       have q260 := @Cash.Proof.cLeaf ℝ q5 q256 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q261 := Cash.Proof.left1 _ _ _ _ _ q260 (@Cash.Proof.azr ℝ q5 q67)
       have q262 := Cash.Proof.left1 _ _ _ _ _ q223 (@Cash.Proof.azr ℝ q5 q69)
       have q263 := @Cash.L.topD ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q256)
       have q266 := @Cash.Proof.cLeaf ℝ q5 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q267 := Cash.Proof.both _ _ _ _ _ _ _ q266 q223 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q269 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@Cash.Proof.epsR ℝ q5 q68) rfl
       have q270 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR ℝ q5 q199) rfl
       have q271 := Cash.Proof.mulL _ _ _ _ _ _ q269 q270 (@Cash.Proof.aj ℝ _ _ _)
       let q274 := Cash.Proof.leaf ⟨0, 1, 7⟩ q68
       have q275 := @Cash.Proof.aLeaf ℝ q5 q201 (⟨0, 5, 3⟩) (⟨1, 0, 7⟩) (⟨0, 9, 7⟩) rfl
       have q276 := @Cash.Proof.cLeaf ℝ q5 q199 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
       let q277 := Cash.Proof.leaf ⟨1, 0, 7⟩ q70
       have q278 := Cash.Proof.right0 _ _ _ _ _ q276 (@Cash.Proof.azl ℝ q5 q277)
       have q279 := @Cash.Proof.aj ℝ q5 q277 (Cash.Proof.leaf ⟨0, 9, 7⟩ q201)
       have q280 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q274 q233) (Cash.Proof.node q277 (Cash.Proof.leaf ⟨0, 9, 7⟩ q201))
       have q281 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q233 q274) (Cash.Proof.both _ _ _ _ _ _ _ q278 q275 q279) q280
       let q284 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q7) (Cash.Proof.leaf ⟨0, 1, 0⟩ q151)
       have q285 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q7
       have q286 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q287 := Cash.Proof.both _ _ _ _ _ _ _ q29 q286 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q288 := Cash.Proof.left0 _ _ _ _ _ q287 (@Cash.Proof.azl ℝ q5 q152)
       have q289 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q28 q8 q156 q19 q285 q288
       have q290 := @Cash.L.weaken ℝ _ q11 1 3 rfl (Cash.L.refute _ _ q108)
       have q291 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q159 q290
       have q292 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q293 := Cash.Proof.both _ _ _ _ _ _ _ q137 q292 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q294 := Cash.Proof.both _ _ _ _ _ _ _ q293 q161 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q296 := fun (q283 : Cash.L.D q284 3) => Cash.L.orClash _ _ _ _ q289 q291 (Cash.L.negD _ _ _ q294 q283)
       have q297 := @Cash.L.unpackD ℝ q5 q284 Cash.Proof.Kind.eq (Cash.L.refute _ _ q296)
       have q298 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@Cash.Proof.epsR ℝ q5 q151) rfl
       have q299 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) q33 rfl
       have q300 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
       have q301 := Cash.Proof.mulL _ _ _ _ _ _ q299 q300 (@Cash.Proof.aj ℝ _ _ _)
       let q302 := Cash.Proof.leaf ⟨1, 0, 7⟩ q6
       let q303 := Cash.Proof.leaf ⟨0, 1, 7⟩ q151
       have q304 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q302) q303
       have q305 := Cash.Proof.heqMul _ _ _ q297 (Cash.Proof.mulL _ _ _ _ _ _ q301 q298 q304)
       let q307 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
       let q308 := Cash.Proof.node (Cash.Proof.node q55 q307) q154
       have q309 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q8 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q110) (@Cash.L.linkGiven ℝ _ _ q3 _ q55 q80 (@Cash.Proof.normAtom ℝ q5 q42)) (Cash.Proof.mulR _ _ _ _ _ _ q75 q77 q79)
         (@Cash.Proof.aj ℝ _ q7 _) (@Cash.Proof.both ℝ _ _ q154 q7 _ q55 _ q55 (@Cash.Proof.left1 ℝ _ q55 q307 q7 _ q55 q286 (@Cash.Proof.azr ℝ _ q55)) q164 (@Cash.Proof.azr ℝ _ q55))
       have q311 := fun (q306 : Cash.L.D q308 3) => Cash.L.orClash _ _ _ _ q309 (@Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true) (Cash.L.refute _ _ q116)) q306
       have q312 := @Cash.L.unpackD ℝ q5 q308 Cash.Proof.Kind.eq (Cash.L.refute _ _ q311)
       have q313 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR ℝ q5 q153) rfl
       have q314 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 7⟩) (⟨0, 1, 7⟩) (@Cash.Proof.epsR ℝ q5 q43) rfl
       have q315 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
       let q316 := Cash.Proof.leaf ⟨0, 1, 7⟩ q43
       have q317 := Cash.Proof.mulL _ _ _ _ _ _ q314 q315 (@Cash.Proof.aj ℝ q5 q316 q302)
       let q318 := Cash.Proof.leaf ⟨1, 0, 7⟩ q153
       have q319 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q316 q302) q318
       have q320 := Cash.Proof.heqMul _ _ _ q312 (Cash.Proof.mulL _ _ _ _ _ _ q317 q313 q319)
       have q321 := @Cash.Proof.aLeaf ℝ q5 q6 (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (⟨1, 0, 3⟩) rfl
       have q322 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 3⟩ q6)
       let q323 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 3⟩ q6)
       have q324 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q321 q322) (@Cash.Proof.aj ℝ q5 q316 q323)
       let q325 := Cash.Proof.node q303 q318
       have q326 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q316 q323) q325
       have q327 := Cash.Proof.both _ _ _ _ _ _ _ q324 (@Cash.Proof.aj ℝ q5 q303 q318) q326
       have q328 := @Cash.Proof.cLeaf ℝ q5 q201 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
       have q329 := Cash.Proof.both _ _ _ _ _ _ _ q14 q328 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q330 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
       have q331 := Cash.Proof.both _ _ _ _ _ _ _ q330 q238 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q332 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
       have q333 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 32) q332
       have q334 := @Cash.Proof.ajs ℝ q5 q204 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
       have q335 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t) q333 q334
       have q336 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q335 ht
       have q337 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
       have q338 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q5 q201) rfl
       have q339 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 31⟩ q201)
       have q340 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q337 q338 q339) (Cash.L.negD _ _ 5 q331 (Cash.L.packD _ _ q336))
       have q341 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q201)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q329 q340)
       have q342 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨36, 0, 0⟩) (⟨0, 36, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
       have q343 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨36, 0, 0⟩) (⟨9, 0, 7⟩) (@Cash.Proof.epsR ℝ q5 q201) rfl
       have q344 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 36, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨9, 0, 7⟩ q201)
       have q345 := Cash.Proof.hmul _ _ _ _ _ q341 (@Cash.Proof.hpos ℝ q5 (⟨36, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q342 q343 q344)
       have q346 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hadd _ _ _ _ _ q305 q320 q327) q345 (@Cash.Proof.both ℝ _ _ q325 _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ q325 _)
         (@Cash.Proof.aj ℝ _ _ _))
       have q347 := @Cash.Proof.aLeaf ℝ q5 q6 (⟨0, 5, 3⟩) (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) rfl
       have q348 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q307
       let q349 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q307
       have q350 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q347 q348) (@Cash.Proof.aj ℝ q5 q274 q349)
       let q351 := Cash.Proof.node q274 q349
       have q352 := Cash.Proof.right1 _ _ _ _ _ q350 (@Cash.Proof.aj ℝ q5 q316 q351)
       let q353 := Cash.Proof.node q316 q351
       have q354 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 36, 0⟩ Cash.Proof.eps) q353
       have q355 := @Cash.Proof.cLeaf ℝ q5 q201 (⟨0, 9, 7⟩) (⟨9, 0, 7⟩) rfl
       have q356 := @Cash.Proof.right1 ℝ _ q325 (Cash.Proof.leaf ⟨9, 0, 7⟩ q201) (Cash.Proof.leaf ⟨0, 9, 7⟩ q201) Cash.Proof.z q325 q355 (@Cash.Proof.azr ℝ q5 q325)
       have q357 := @Cash.Proof.left1 ℝ _ q277 (Cash.Proof.leaf ⟨0, 9, 7⟩ q201) (Cash.Proof.node q325 (Cash.Proof.leaf ⟨9, 0, 7⟩ q201)) q325 (Cash.Proof.node q277 q325) q356 (@Cash.Proof.aj ℝ q5 q277 q325)
       have q358 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 36, 0⟩ Cash.Proof.eps) q353) (Cash.Proof.node q277 q325)
       have q359 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q352 q354) q357 q358
       have q361 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨36, 0, 0⟩) (⟨0, 36, 0⟩) rfl
       have q362 := @Cash.Proof.cLeaf ℝ q5 q43 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
       have q363 := @Cash.Proof.cLeaf ℝ q5 q68 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
       have q364 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
       have q365 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q307 (Cash.Proof.leaf ⟨0, 1, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q307 q364 (@Cash.Proof.azl ℝ q5 q307)
       have q366 := Cash.Proof.both _ _ _ _ _ _ _ q363 q365 (@Cash.Proof.azl ℝ q5 q307)
       have q367 := Cash.Proof.both _ _ _ _ _ _ _ q362 q366 (@Cash.Proof.azl ℝ q5 q307)
       have q368 := Cash.Proof.both _ _ _ _ _ _ _ q361 q367 (@Cash.Proof.azl ℝ q5 q307)
       have q369 := @Cash.Proof.cLeaf ℝ q5 q70 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
       have q370 := @Cash.Proof.cLeaf ℝ q5 q151 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
       have q371 := @Cash.Proof.cLeaf ℝ q5 q153 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
       have q372 := @Cash.Proof.both ℝ _ q171 q172 q303 q318 Cash.Proof.z Cash.Proof.z Cash.Proof.z q370 q371 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q373 := @Cash.Proof.both ℝ _ q130 q183 q277 q325 Cash.Proof.z Cash.Proof.z Cash.Proof.z q369 q372 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q374 := @Cash.Proof.both ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨36, 0, 0⟩ Cash.Proof.eps) q193) q185 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 36, 0⟩ Cash.Proof.eps) q353) (Cash.Proof.node q277 q325) q307 Cash.Proof.z q307 q368 q373
         (@Cash.Proof.azr ℝ q5 q307)
       have q377 := fun (q1 : ¬rexp (-g) ≤ q2 / q3) => have q254 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q253 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q265 := (fun (q250 : Cash.L.D (Cash.Proof.node q69 q217) 5) =>
         Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q67) q259 q261 q262 _ _ 2 _ (Cash.L.refute _ _ q121) q263 (Cash.L.negD _ _ 1 q258 (Cash.L.packD _ _ q254)) q250 (@Eq.refl Bool true) :);
         have q268 := (@Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q68) (Cash.Proof.leaf ⟨1, 0, 0⟩ q199)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q267 (Cash.L.refute _ _ q265)) :);
         have q272 := (Cash.Proof.hmul _ _ _ _ _ q268 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 7⟩) rfl) q271 :); have q273 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q246 q249) q272 (@Cash.Proof.right1 ℝ _ _ _ _ _ _
         (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q282 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q235 q273 q281 :);
         have q360 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q282 q346 q359 :); have q375 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q197 q360 q374 :);
         have q376 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q26 q375 q292 :); (Cash.Proof.hfalse q376 :)
       exact Classical.byContradiction q377)
    refine ih.bind (b := exp (-g)) ?_ ?_
    · refine (add_le_add le_rfl e).trans (le_of_eq ?_)
      push_cast
      have hk0 : 0 < (k:ℝ) := by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                  let q3 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
                                  have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q4
                                  have q6 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                  have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q5 q6
                                  have q9 := @Cash.Proof.sendCmp ℝ q2 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 1 k hk
                                  have q10 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 1) q10
                                  have q12 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                  have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q11 q12
                                  have q14 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                  have q15 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q13 q9) (Cash.Proof.right0 _ _ _ _ _ q10 q14)
                                  have q16 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q18 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast k))) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :);
                                    have q17 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q15 q16 :); (Cash.Proof.hfalse q17 :)
                                  exact Classical.byContradiction q18)
      field_simp
      ring
    intro U h
    refine (Get.batchOn (fun a ha => step k hk a (c a ha) U h)
      g (by (set_option backward.isDefEq.respectTransparency false in
             let q2 := precision t k - g
             let q3 := rexp q2
             let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
             let q6 := log (Nat.cast k)
             let q7 := Cash.Proof.pre q6 1 Cash.Proof.eps
             let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
             have q9 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast k)) (@Cash.Proof.normAtom ℝ q5 q6)
             have q10 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             let q11 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
             have q12 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
             have q13 := @Cash.L.topD ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
             have q14 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
             have q15 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q16 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have q17 := Cash.Proof.both _ _ _ _ _ _ _ q15 q16 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
             have q18 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q19 := Cash.Proof.both _ _ _ _ _ _ _ q10 q18 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
             have q20 := @Cash.Proof.sendCmp ℝ q5 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 1 k hk
             have q21 := Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast k)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normNat ℝ _ 1) q15) (@Cash.Proof.ajs ℝ _ _ _)) q20
             have q22 := Cash.L.negD _ _ 6 q17 (Cash.L.negD _ _ 5 q19 (Cash.L.packD _ _ q21))
             have q24 := fun (q4 : Cash.L.D q8 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q9 (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q10 q12) (@Cash.Proof.azr ℝ q5 q8) _ 1 5 _ q13 q14 q22 q4 rfl
             have q25 := @Cash.L.unpackD ℝ q5 q8 Cash.Proof.Kind.ge (Cash.L.refute _ _ q24)
             have q26 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
             have q27 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
             have q28 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have q29 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
             have q30 := Cash.L.log2Upper _ _ q27 (Cash.Proof.left1 _ _ _ _ _ q28 q29)
             have q31 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
             have q32 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
             have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q32 rfl
             have q34 := Cash.Proof.mulL _ _ _ _ _ _ q31 q33 (@Cash.Proof.aj ℝ _ _ _)
             have q35 := Cash.L.posScaleD _ _ _ 1 q26 q34 (Cash.L.packD _ _ q30)
             have q36 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
               ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q35
             have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2218071008, 0, 0⟩) (⟨2218071008, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
             have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨2218071008, 0, 0⟩) (⟨0, 3200000000, 0⟩) q32 rfl
             have q39 := Cash.Proof.mulL _ _ _ _ _ _ q37 q38 (@Cash.Proof.aj ℝ _ _ _)
             have q40 := Cash.Proof.hmul _ _ _ _ _ q36 (@Cash.Proof.hpos ℝ q5 (⟨2218071008, 0, 0⟩) rfl) q39
             let q41 := Cash.Proof.pre t 1 Cash.Proof.eps
             let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
             have q43 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t) (@Cash.Proof.normAtom ℝ q5 q6) (@Cash.Proof.ajs ℝ q5 q42 q8)
             have q44 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q7) rfl
             have q45 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q41) rfl
             have q46 := Cash.Proof.mulR _ _ _ _ _ _ q44 q45 (@Cash.Proof.aj ℝ _ _ _)
             have q47 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 20) q43 q46
             have q48 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
             let q49 := rexp (20 * (t + q6))
             let q50 := log q49
             let q51 := Cash.Proof.pre q50 1 Cash.Proof.eps
             have q52 := @Cash.Proof.cLeaf ℝ q5 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q53 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q50) q52
             let q54 := Cash.Proof.leaf ⟨0, 1, 0⟩ q51
             have q55 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨20, 0, 0⟩ q7) q54
             have q56 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q54 (Cash.Proof.leaf ⟨20, 0, 0⟩ q7)) (Cash.Proof.leaf ⟨20, 0, 0⟩ q41)
             have q57 := Cash.Proof.normSub _ _ _ _ _ q47 q53 (Cash.Proof.left0 _ _ _ _ _ q55 q56)
             have q58 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q57 (And.right (Cash.L.Rules.exp (20 * (t + q6))))
             have q59 := @Cash.Proof.cLeaf ℝ q5 q41 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
             have q60 := @Cash.Proof.cLeaf ℝ q5 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have q61 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
             let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
             have q63 := @Cash.Proof.both ℝ _ q54 (Cash.Proof.leaf ⟨20, 0, 0⟩ q7) q62 (Cash.Proof.leaf ⟨0, 20, 0⟩ q7) Cash.Proof.z Cash.Proof.z Cash.Proof.z q60 q61 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
             have q64 := Cash.Proof.both _ _ _ _ _ _ _ q63 q59 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
             have q65 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.node q62 (Cash.Proof.leaf ⟨0, 20, 0⟩ q7)) (Cash.Proof.leaf ⟨0, 20, 0⟩ q41)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q64 (Cash.L.packD _ _ q58))
             have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 20, 0⟩) (⟨0, 1, 69⟩) (⟨2, 0, 6⟩) (@Cash.Proof.epsR ℝ q5 q41) rfl
             have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 69⟩) (⟨0, 1, 69⟩) (@Cash.Proof.epsR ℝ q5 q51) (@Eq.refl Bool true)
             have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 20, 0⟩) (⟨0, 1, 69⟩) (⟨2, 0, 6⟩) (@Cash.Proof.epsR ℝ q5 q7) rfl
             let q69 := Cash.Proof.leaf ⟨0, 1, 69⟩ q51
             let q70 := Cash.Proof.leaf ⟨2, 0, 6⟩ q7
             have q71 := Cash.Proof.mulL _ _ _ _ _ _ q67 q68 (@Cash.Proof.aj ℝ q5 q69 q70)
             let q72 := Cash.Proof.leaf ⟨2, 0, 6⟩ q41
             have q73 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q69 q70) q72
             have q74 := Cash.Proof.heqMul _ _ _ q65 (Cash.Proof.mulL _ _ _ _ _ _ q71 q66 q73)
             have q75 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q40 q74 (@Cash.Proof.right0 ℝ _ _ q72 _ _ _ (@Cash.Proof.both ℝ _ _ _ q69 q70 _ _ _ (@Cash.Proof.aj ℝ _ _ q69) (@Cash.Proof.ajs ℝ _ _ q70) (@Cash.Proof.aj ℝ _ _ _))
               (@Cash.Proof.aj ℝ _ _ q72))
             let q77 : ℝ := Cash.Proof.pre (Nat.cast (Finset.card s)) 1 Cash.Proof.eps
             let q78 := Cash.Proof.leaf ⟨1, 0, 0⟩ q77
             let q79 := Cash.Proof.pre (Cash.L.Lg q78) 1 Cash.Proof.eps
             let q80 := Cash.Proof.leaf ⟨0, 1, 0⟩ q79
             let q81 := Cash.Proof.node q62 q80
             have q83 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
               (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp q2))
             have q84 := @Cash.Proof.normAtom ℝ q5 (Nat.cast (Finset.card s))
             let q85 := Cash.Proof.pre q3 1 Cash.Proof.eps
             have q86 := @Cash.Proof.cLeaf ℝ q5 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q87 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q86
             have q88 := @Cash.Proof.aj ℝ q5 q78 (Cash.Proof.leaf ⟨0, 1, 0⟩ q85)
             have q90 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ q5 (log q3))
             have q91 := @Cash.Proof.cLeaf ℝ q5 q85 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have q92 := @Cash.Proof.left1 ℝ _ q78 (Cash.Proof.leaf ⟨0, 1, 0⟩ q85) (Cash.Proof.leaf ⟨1, 0, 0⟩ q85) Cash.Proof.z q78 q91 (@Cash.Proof.azr ℝ q5 q78)
             let q93 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
             have q94 := @Cash.Proof.cLeaf ℝ q5 q93 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             let q95 := Cash.Proof.leaf ⟨1, 0, 0⟩ q79
             have q96 := Cash.Proof.left0 _ _ _ _ _ q94 (@Cash.Proof.azl ℝ q5 q95)
             have q97 := @Cash.Proof.cLeaf ℝ q5 q93 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q98 := @Cash.Proof.cLeaf ℝ q5 q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have q99 := Cash.Proof.both _ _ _ _ _ _ _ q97 q98 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
             let q100 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q93) q80
             have q103 := @Cash.Proof.cLeaf ℝ q5 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             let q104 := Cash.Proof.pre q49 1 Cash.Proof.eps
             let q105 := Cash.Proof.leaf ⟨1, 0, 0⟩ q104
             have q106 := @Cash.Proof.ajs ℝ q5 q105 (Cash.Proof.leaf ⟨0, 1, 0⟩ q77)
             have q107 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q49) (Cash.Proof.normNeg _ _ _ q84 q103) q106
             have q108 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q107 small
             have q109 := @Cash.Proof.cLeaf ℝ q5 q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have q110 := @Cash.Proof.cLeaf ℝ q5 q104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q111 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q77) q105 q78 (Cash.Proof.leaf ⟨0, 1, 0⟩ q104) Cash.Proof.z Cash.Proof.z Cash.Proof.z q109 q110 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
             have q112 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 q49) (@Cash.Proof.normAtom ℝ q5 q50)
             have q113 := @Cash.Proof.cLeaf ℝ q5 q104 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have q114 := @Cash.Proof.left1 ℝ _ q78 (Cash.Proof.leaf ⟨0, 1, 0⟩ q104) q105 Cash.Proof.z q78 q113 (@Cash.Proof.azr ℝ q5 q78)
             have q115 := Cash.Proof.left0 _ _ _ _ _ q60 (@Cash.Proof.azl ℝ q5 q95)
             have q116 := Cash.Proof.both _ _ _ _ _ _ _ q52 q98 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
             have q120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 69⟩) (⟨1, 0, 69⟩) (@Cash.Proof.epsR ℝ q5 q51) rfl
             have q121 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 69⟩) (⟨0, 1, 69⟩) (@Cash.Proof.epsR ℝ q5 q79) rfl
             let q122 := Cash.Proof.leaf ⟨0, 1, 69⟩ q79
             have q123 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 69⟩ q51) q122
             have q125 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
             have q126 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
             have q127 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
             have q128 := Cash.L.log2Lower _ _ q27 (Cash.Proof.left0 _ _ _ _ _ q126 q127)
             have q129 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q130 := Cash.Proof.both _ _ _ _ _ _ _ q126 q129 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
             have q131 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
             have q132 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q32 rfl
             have q133 := Cash.Proof.mulL _ _ _ _ _ _ q131 q132 (@Cash.Proof.aj ℝ _ _ _)
             have q134 := Cash.L.posScaleD _ _ _ 2 q125 q133 (Cash.L.negD _ _ 1 q130 (Cash.L.packD _ _ q128))
             have q135 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
             have q136 := Cash.Proof.both _ _ _ _ _ _ _ q15 q135 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
             have q137 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
               ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q136 q134)
             have q138 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2218070976, 0, 0⟩) (⟨0, 2218070976, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
             have q139 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨2218070976, 0, 0⟩) (⟨3200000000, 0, 0⟩) q32 rfl
             have q140 := Cash.Proof.mulL _ _ _ _ _ _ q138 q139 (@Cash.Proof.aj ℝ _ _ _)
             have q141 := Cash.Proof.hmul _ _ _ _ _ q137 (@Cash.Proof.hpos ℝ q5 (⟨2218070976, 0, 0⟩) rfl) q140
             have q143 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps) q70
             have q144 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨2218071008, 0, 0⟩) (⟨0, 2218070976, 0⟩) (⟨32, 0, 0⟩) rfl
             have q145 := @Cash.Proof.cLeaf ℝ q5 q51 (⟨0, 1, 69⟩) (⟨1, 0, 69⟩) rfl
             have q146 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps)
             have q147 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨2218071008, 0, 0⟩ Cash.Proof.eps) q69 (Cash.Proof.leaf ⟨0, 2218070976, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 69⟩ q51) (Cash.Proof.leaf
               ⟨32, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps) q144 q145 q146
             have q148 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3200000000, 0⟩) (⟨3200000000, 0, 0⟩) rfl
             have q149 := @Cash.Proof.left1 ℝ _ q70 (Cash.Proof.leaf ⟨0, 3200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
               (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q70 q148 (@Cash.Proof.azr ℝ q5 q70)
             have q150 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps) q70) (Cash.Proof.node q72 q122)
             have q151 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q147 q149 q143) (@Cash.Proof.aj ℝ q5 q72 q122) q150
             have q153 := @Cash.Proof.cLeaf ℝ q5 q41 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
             have q154 := Cash.Proof.both _ _ _ _ _ _ _ q15 q153 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
             have q155 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
             have q156 := @Cash.Proof.cLeaf ℝ q5 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q157 := Cash.Proof.both _ _ _ _ _ _ _ q155 q156 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
             have q158 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
             have q159 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 32) q158
             have q160 := @Cash.Proof.ajs ℝ q5 q42 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
             have q161 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t) q159 q160
             have q162 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q161 ht
             have q163 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
             have q164 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q5 q41) rfl
             have q165 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 31⟩ q41)
             have q166 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q163 q164 q165) (Cash.L.negD _ _ 5 q157 (Cash.L.packD _ _ q162))
             have q167 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q41)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q154 q166)
             have q168 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
             have q169 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨32, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q41) rfl
             have q170 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps) q42
             have q171 := Cash.Proof.hmul _ _ _ _ _ q167 (@Cash.Proof.hpos ℝ q5 (⟨32, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q168 q169 q170)
             have q172 := Cash.Proof.mLeaf _ _ _ (⟨90, 0, 0⟩) (⟨1, 0, 89⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q7) rfl
             have q173 := Cash.Proof.mLeaf _ _ _ (⟨90, 0, 0⟩) (⟨1, 0, 89⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q41) rfl
             have q174 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 89⟩) (⟨0, 1, 89⟩) (@Cash.Proof.epsR ℝ q5 q93) rfl
             have q175 := Cash.Proof.mulL _ _ _ _ _ _ q173 q174 (@Cash.Proof.aj ℝ _ q42 _)
             let q176 := Cash.Proof.node q42 (Cash.Proof.leaf ⟨0, 1, 89⟩ q93)
             have q177 := Cash.Proof.mulL _ _ _ _ _ _ q172 q175 (@Cash.Proof.aj ℝ q5 q8 q176)
             have q178 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q7) rfl
             have q179 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q41) rfl
             have q180 := Cash.Proof.mulR _ _ _ _ _ _ q178 q179 (@Cash.Proof.aj ℝ _ _ _)
             have q181 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 10) q43 q180
             have q182 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
             have q183 := @Cash.Proof.cLeaf ℝ q5 q41 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
             have q184 := Cash.Proof.both _ _ _ _ _ _ _ q182 q183 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
             have q185 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q7) rfl
             have q186 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q41) rfl
             have q187 := Cash.Proof.mulR _ _ _ _ _ _ q185 q186 (@Cash.Proof.aj ℝ _ _ _)
             have q188 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 100) q43 q187
             have q189 := @Cash.Proof.aLeaf ℝ q5 q7 (⟨100, 0, 0⟩) (⟨0, 10, 0⟩) (⟨90, 0, 0⟩) rfl
             have q190 := @Cash.Proof.aLeaf ℝ q5 q41 (⟨100, 0, 0⟩) (⟨0, 10, 0⟩) (⟨90, 0, 0⟩) rfl
             have q191 := Cash.Proof.both _ _ _ _ _ _ _ q189 q190 (@Cash.Proof.aj ℝ _ _ _)
             have q192 := Cash.Proof.normSub _ _ _ _ _ q188 (Cash.Proof.normNeg _ _ _ q181 q184) q191
             have q193 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
             have q194 := Cash.Proof.normSub (precision t k - 10 * (t + q6)) _ _ _ _ q192 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q3)) q97) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
               (@Cash.Proof.aj ℝ _ _ _))
             have q195 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q194 (And.right (Cash.L.Rules.exp q2))
             have q196 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 89⟩) rfl) q177 (Cash.L.packD _ _ q195)
             have q197 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q8 q176) Cash.Proof.Kind.eq q196
             have q198 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 9, 6⟩) (⟨0, 9, 6⟩) (@Cash.Proof.epsR ℝ q5 q7) rfl
             have q199 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 9, 6⟩) (⟨0, 9, 6⟩) (@Cash.Proof.epsR ℝ q5 q41) rfl
             have q200 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 89⟩) (⟨0, 9, 6⟩) (⟨1, 0, 69⟩) (@Cash.Proof.epsR ℝ q5 q93) rfl
             have q201 := Cash.Proof.mulL _ _ _ _ _ _ q199 q200 (@Cash.Proof.aj ℝ _ _ _)
             let q202 := Cash.Proof.leaf ⟨0, 9, 6⟩ q7
             let q203 := Cash.Proof.leaf ⟨1, 0, 69⟩ q93
             have q204 := @Cash.Proof.aj ℝ q5 q202 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 9, 6⟩ q41) q203)
             have q205 := Cash.Proof.heqMul _ _ _ q197 (Cash.Proof.mulL _ _ _ _ _ _ q198 q201 q204)
             have q206 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps) q202
             have q207 := @Cash.Proof.aLeaf ℝ q5 q41 (⟨1, 0, 0⟩) (⟨0, 9, 6⟩) (⟨0, 2, 6⟩) rfl
             let q208 := Cash.Proof.leaf ⟨0, 2, 6⟩ q41
             have q209 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 9, 6⟩ q41) q203 q42 q208 (Cash.Proof.node q208 q203) q207 (@Cash.Proof.aj ℝ q5 q208 q203)
             let q210 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps) q202
             have q211 := @Cash.Proof.aj ℝ q5 q210 (Cash.Proof.node q208 q203)
             have q212 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q171 q205 (Cash.Proof.both _ _ _ _ _ _ _ q206 q209 q211)
             have q217 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 69⟩) (⟨0, 1, 69⟩) (@Cash.Proof.epsR ℝ q5 q93) rfl
             have q218 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 69⟩) (⟨1, 0, 69⟩) (@Cash.Proof.epsR ℝ q5 q79) rfl
             have q219 := Cash.Proof.mulL _ _ _ _ _ _ q217 q218 (@Cash.Proof.aj ℝ _ _ _)
             have q221 := @Cash.Proof.cLeaf ℝ q5 q93 (⟨1, 0, 69⟩) (⟨0, 1, 69⟩) rfl
             have q222 := Cash.Proof.left1 _ _ _ _ _ q221 (@Cash.Proof.azr ℝ q5 q208)
             let q223 := Cash.Proof.leaf ⟨1, 0, 69⟩ q79
             have q224 := Cash.Proof.right0 _ _ _ _ _ q222 (@Cash.Proof.aj ℝ q5 q208 q223)
             have q225 := @Cash.Proof.aj ℝ q5 q210 (Cash.Proof.node q208 q223)
             have q227 := @Cash.Proof.cLeaf ℝ q5 q41 (⟨2, 0, 6⟩) (⟨0, 2, 6⟩) rfl
             have q228 := @Cash.Proof.cLeaf ℝ q5 q79 (⟨0, 1, 69⟩) (⟨1, 0, 69⟩) rfl
             have q229 := Cash.Proof.both _ _ _ _ _ _ _ q227 q228 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
             have q230 := @Cash.Proof.aLeaf ℝ q5 q7 (⟨2, 0, 6⟩) (⟨0, 9, 6⟩) (⟨0, 1, 0⟩) rfl
             have q231 := Cash.Proof.both _ _ _ _ _ _ _ q158 q230 (@Cash.Proof.azl ℝ _ _)
             have q232 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
             have q234 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q236 := fun (q1 : ¬Nat.cast (Finset.card s) ≤ q3) => have q89 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q84 q87 q88) (Cash.Proof.negLE _ _ _ q1) :); have q102 := (fun (q82 : Cash.L.D q78
               (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q78) q90 q92 q96 _ 1 1 7 q82 (Cash.L.packD _ _ q83) (Cash.L.packD _ _ q89) (Cash.L.negD _ _ _ q99 (@Cash.L.topD ℝ q5 q100))
               (@Eq.refl Bool true) :); have q118 := (fun (q76 : Cash.L.D q81 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q78) q112 q114 q115 _ _ 6 1 (Cash.L.refute _ _ q102)
               (@Cash.L.topD ℝ q5 q105) (Cash.L.negD _ _ 5 q111 (Cash.L.packD _ _ q108)) (Cash.L.negD _ _ _ q116 q76) (@Eq.refl Bool true) :); have q119 := (@Cash.L.unpackD ℝ q5 q81 Cash.Proof.Kind.ge (Cash.L.refute _ _ q118) :);
               have q124 := (Cash.Proof.hmul _ _ _ _ _ q119 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 69⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q120 q121 q123) :); have q142 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q124 q141
               (@Cash.Proof.left0 ℝ _ _ q122 _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q122)) :);
               have q152 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q75 q142 q151 :); have q215 := (fun (q213 : Cash.L.D q100 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _
               (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q78) q90 q92 q96 _ 1 1 6 (@Cash.L.topD ℝ q5 q78) (Cash.L.packD _ _ q83) (Cash.L.packD _ _ q89) (@Cash.L.negD ℝ _ q100 _ 5 q99 q213) rfl :); have q216 := (@Cash.L.unpackD ℝ q5
               (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q93) q95) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q99 (Cash.L.refute _ _ q215)) :); have q220 := (Cash.Proof.hmul _ _ _ _ _ q216 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 69⟩) rfl) q219 :);
               have q226 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q212 q220 (Cash.Proof.left1 _ _ _ _ _ q224 q225) :); have q233 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q152 q226
               (Cash.Proof.both _ _ _ _ _ _ _ q231 q229 q232) :); have q235 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 q233 q234 :); (Cash.Proof.hfalse q235 :)
             exact Classical.byContradiction q236))).win.map ?_
    intro V f sub j hj pos b hb
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with lt|rfl
    · exact mono _ _ sub _ _ (h _ lt pos _ hb)
    · obtain ⟨a,ha,e'⟩ := cover b hb
      exact f a ha sub b e'

end Token
end OAI.NumberTheory.RankCircuits.Sharp
