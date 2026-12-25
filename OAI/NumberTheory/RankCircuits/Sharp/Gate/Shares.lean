-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Patch

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Real

namespace Token

/-- A rounded allocation in which each child gets at most
0.99 times the tokens. -/
structure Allocation (k : ℕ) (s : Share) where
  n : Trio ℕ
  total : n.total = k
  shrinks j : n j ≤ 0.99 * (k : ℝ)
  close j : |(n j : ℝ) - s.val j * k| ≤ 4
  le j : n j ≤ 50 * s.val j * (k : ℝ)

/-!
Strategy: two shares are at least 1/50. Give those two
one token each. Remaining tokens: distribute according to
floor of fractions, surplus to one of those two.
-/

private lemma two_large (s : Share) :
    ∃ i j, i ≠ j ∧ 1/50 ≤ s.val i ∧ 1/50 ≤ s.val j := by
  have e := s.property.total
  unfold Trio.total at e
  by_cases h : s.val 0 < 1/50
  · exact ⟨1,2,by decide,by (set_option backward.isDefEq.respectTransparency false in
                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 48)
                             have q3 := @Nat.instNeZeroSucc 2
                             have q4 := @Subtype.property (Trio ℝ) (fun v => Interior v) s
                             have q5 := Interior.upper q4 (@OfNat.ofNat (Fin 3) (nat_lit 2) _)
                             have q9 := fun (q1 : @Not (@LE.le ℝ _ (1 / 50) (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 1) _)))) =>
                               have q6 : ((@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 2) _)) : ℝ) ≤ 0.95 := ((by exact_mod_cast q5) :);
                               have q7 : ((@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 1) _)) : ℝ) < (1 / 50) := ((not_le.mp q1) :);
                               (lt_irrefl _ (by linear_combination q6 + h + (-(1)) * e + q7 : (0 : ℝ) < 0) :)
                             exact Classical.byContradiction q9),by (set_option backward.isDefEq.respectTransparency false in
                                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 48)
                                                                     have q3 := @Nat.instNeZeroSucc 2
                                                                     have q4 := @Subtype.property (Trio ℝ) (fun v => Interior v) s
                                                                     have q5 := Interior.upper q4 (@OfNat.ofNat (Fin 3) (nat_lit 1) _)
                                                                     have q9 := fun (q1 : @Not (@LE.le ℝ _ (1 / 50) (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 2) _)))) =>
                                                                       have q6 : ((@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 1) _)) : ℝ) ≤ 0.95 := ((by exact_mod_cast q5) :);
                                                                       have q7 : ((@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 2) _)) : ℝ) < (1 / 50) := ((not_le.mp q1) :);
                                                                       (lt_irrefl _ (by linear_combination q6 + h + (-(1)) * e + q7 : (0 : ℝ) < 0) :)
                                                                     exact Classical.byContradiction q9)⟩
  by_cases g : s.val 1 < 1/50
  · exact ⟨0,2,by decide,by (set_option backward.isDefEq.respectTransparency false in
                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 48)
                             have q3 := @Nat.instNeZeroSucc 2
                             have q7 := fun (q1 : @Not (@LE.le ℝ _ (1 / 50) (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 0) _)))) =>
                               have q4 : ((1 / 50) : ℝ) ≤ (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 0) _)) := ((not_lt.mp h) :);
                               have q5 : ((@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 0) _)) : ℝ) < (1 / 50) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q4 + q5 : (0 : ℝ) < 0) :)
                             exact Classical.byContradiction q7),by (set_option backward.isDefEq.respectTransparency false in
                                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 48)
                                                                     have q3 := @Nat.instNeZeroSucc 2
                                                                     have q4 := @Subtype.property (Trio ℝ) (fun v => Interior v) s
                                                                     have q5 := Interior.upper q4 (@OfNat.ofNat (Fin 3) (nat_lit 0) _)
                                                                     have q9 := fun (q1 : @Not (@LE.le ℝ _ (1 / 50) (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 2) _)))) =>
                                                                       have q6 : ((@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 0) _)) : ℝ) ≤ 0.95 := ((by exact_mod_cast q5) :);
                                                                       have q7 : ((@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 2) _)) : ℝ) < (1 / 50) := ((not_le.mp q1) :);
                                                                       (lt_irrefl _ (by linear_combination q6 + g + (-(1)) * e + q7 : (0 : ℝ) < 0) :)
                                                                     exact Classical.byContradiction q9)⟩
  exact ⟨0,1,by decide,by (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 48)
                           have q3 := @Nat.instNeZeroSucc 2
                           have q7 := fun (q1 : @Not (@LE.le ℝ _ (1 / 50) (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 0) _)))) =>
                             have q4 : ((1 / 50) : ℝ) ≤ (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 0) _)) := ((not_lt.mp h) :);
                             have q5 : ((@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 0) _)) : ℝ) < (1 / 50) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q4 + q5 : (0 : ℝ) < 0) :)
                           exact Classical.byContradiction q7),by (set_option backward.isDefEq.respectTransparency false in
                                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 48)
                                                                   have q3 := @Nat.instNeZeroSucc 2
                                                                   have q7 := fun (q1 : @Not (@LE.le ℝ _ (1 / 50) (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 1) _)))) =>
                                                                     have q4 : ((1 / 50) : ℝ) ≤ (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 1) _)) := ((not_lt.mp g) :);
                                                                     have q5 : ((@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 1) _)) : ℝ) < (1 / 50) := ((not_le.mp q1) :);
                                                                     (lt_irrefl _ (by linear_combination q4 + q5 : (0 : ℝ) < 0) :)
                                                                   exact Classical.byContradiction q7)⟩

private lemma side {n : Trio ℕ} (i : Fin 3) : n i ≤ n.total := by
  refine three (P := fun j => n j ≤ n.total) ?_ ?_ ?_ i <;> (first
                                                             | (set_option backward.isDefEq.respectTransparency false in
                                                                have q2 := @Nat.instNeZeroSucc 2
                                                                let q3 : (Cash.Proof.Setup ℚ) := { f := Rat.instField, o := Rat.linearOrder, h := Rat.instIsStrictOrderedRing }
                                                                have q4 := @Cash.Rules.natNonneg ℚ q3 (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3)
                                                                  (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 2))))
                                                                have q5 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℚ _ _ _ _ _ _ (@Cash.Proof.normAtom ℚ _ _) (@Cash.Proof.normNeg ℚ _ _ _ _ (@Cash.Proof.normZero ℚ _)
                                                                  (@Cash.Proof.azl ℚ _ _)) (@Cash.Proof.azr ℚ _ _)) q4
                                                                have q6 := @Cash.Rules.natNonneg ℚ q3 (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3)
                                                                  (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 1))))
                                                                have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℚ _ _ _ _ _ _ (@Cash.Proof.normAtom ℚ _ _) (@Cash.Proof.normNeg ℚ _ _ _ _ (@Cash.Proof.normZero ℚ _)
                                                                  (@Cash.Proof.azl ℚ _ _)) (@Cash.Proof.azr ℚ _ _)) q6
                                                                have q8 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℚ q3 (⟨1, 0, 0⟩) rfl) q7 (@Cash.Proof.aj ℚ _ _ _)
                                                                have q9 := @Cash.Proof.normAtom ℚ q3 (@Nat.cast Rat (@AddMonoidWithOne.toNatCast Rat (@AddGroupWithOne.toAddMonoidWithOne Rat (@Ring.toAddGroupWithOne Rat
                                                                  (@DivisionRing.toRing Rat (@Field.toDivisionRing Rat (@Cash.Proof.Setup.f Rat q3)))))) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                                                                  (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 0)))))
                                                                have q10 := @Cash.Rules.castNatAdd ℚ q3 (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat
                                                                  (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 0)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat
                                                                  (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 1)))) (n
                                                                  (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                                                                  (nat_lit 3))) Trio.total._proof_1 (nat_lit 2)))))
                                                                have q11 := @Cash.Rules.castNatAdd ℚ q3 (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat
                                                                  (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 1)))) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)
                                                                  (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 2))))
                                                                have q12 := Eq.trans q11 (@Cash.Proof.normAdd ℚ _ _ _ _ _ _ (@Cash.Proof.normAtom ℚ _ _) (@Cash.Proof.normAtom ℚ _ _) (@Cash.Proof.ajs ℚ _ _ _))
                                                                have q13 := @Cash.Proof.ajs ℚ q3 (@Cash.Proof.leaf Rat q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (@Cash.Proof.pre Rat q3 (@Nat.cast Rat
                                                                  (@AddMonoidWithOne.toNatCast Rat (@AddGroupWithOne.toAddMonoidWithOne Rat (@Ring.toAddGroupWithOne Rat (@DivisionRing.toRing Rat (@Field.toDivisionRing Rat
                                                                  (@Cash.Proof.Setup.f Rat q3)))))) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3)
                                                                  (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 0))))) (nat_lit 1) (@Cash.Proof.eps Rat q3))) (@Cash.Proof.node Rat q3
                                                                  (@Cash.Proof.leaf Rat q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (@Cash.Proof.pre Rat q3 (@Nat.cast Rat (@AddMonoidWithOne.toNatCast Rat
                                                                  (@AddGroupWithOne.toAddMonoidWithOne Rat (@Ring.toAddGroupWithOne Rat (@DivisionRing.toRing Rat (@Field.toDivisionRing Rat (@Cash.Proof.Setup.f Rat q3)))))) (n (@OfNat.ofNat
                                                                  (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1
                                                                  (nat_lit 2))))) (nat_lit 1) (@Cash.Proof.eps Rat q3))) (@Cash.Proof.leaf Rat q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (@Cash.Proof.pre Rat q3 (@Nat.cast Rat
                                                                  (@AddMonoidWithOne.toNatCast Rat (@AddGroupWithOne.toAddMonoidWithOne Rat (@Ring.toAddGroupWithOne Rat (@DivisionRing.toRing Rat (@Field.toDivisionRing Rat
                                                                  (@Cash.Proof.Setup.f Rat q3)))))) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3)
                                                                  (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 1))))) (nat_lit 1) (@Cash.Proof.eps Rat q3))))
                                                                have q14 := Eq.trans q10 (Cash.Proof.normAdd _ _ _ _ _ q9 q12 q13)
                                                                have q15 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ q14 (@Cash.Proof.normOne ℚ q3) (@Cash.Proof.left0 ℚ _ _ _ _ _ _ (@Cash.Proof.left0 ℚ _ _ _ _ _ _ (@Cash.Proof.ajs ℚ _ _ _)
                                                                  (@Cash.Proof.aj ℚ _ _ _)) (@Cash.Proof.aj ℚ _ _ _))
                                                                have q16 := @Cash.Proof.cLeaf ℚ q3 (@Cash.Proof.pre Rat q3 (@Nat.cast Rat (@AddMonoidWithOne.toNatCast Rat (@AddGroupWithOne.toAddMonoidWithOne Rat (@Ring.toAddGroupWithOne Rat
                                                                  (@DivisionRing.toRing Rat (@Field.toDivisionRing Rat (@Cash.Proof.Setup.f Rat q3)))))) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                                                                  (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 0))))) (nat_lit 1) (@Cash.Proof.eps Rat q3)) (⟨1, 0, 0⟩)
                                                                  (⟨0, 1, 0⟩) rfl
                                                                have q17 := @Cash.Proof.cLeaf ℚ q3 (@Cash.Proof.pre Rat q3 (@Nat.cast Rat (@AddMonoidWithOne.toNatCast Rat (@AddGroupWithOne.toAddMonoidWithOne Rat (@Ring.toAddGroupWithOne Rat
                                                                  (@DivisionRing.toRing Rat (@Field.toDivisionRing Rat (@Cash.Proof.Setup.f Rat q3)))))) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                                                                  (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 1))))) (nat_lit 1) (@Cash.Proof.eps Rat q3)) (⟨1, 0, 0⟩)
                                                                  (⟨0, 1, 0⟩) rfl
                                                                have q18 := @Cash.Proof.cLeaf ℚ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q19 := @Cash.Proof.cLeaf ℚ q3 (@Cash.Proof.pre Rat q3 (@Nat.cast Rat (@AddMonoidWithOne.toNatCast Rat (@AddGroupWithOne.toAddMonoidWithOne Rat (@Ring.toAddGroupWithOne Rat
                                                                  (@DivisionRing.toRing Rat (@Field.toDivisionRing Rat (@Cash.Proof.Setup.f Rat q3)))))) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                                                                  (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 2))))) (nat_lit 1) (@Cash.Proof.eps Rat q3)) (⟨1, 0, 0⟩)
                                                                  (⟨0, 1, 0⟩) rfl
                                                                have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.azl ℚ q3 Cash.Proof.z)
                                                                have q21 := Cash.Proof.both _ _ _ _ _ _ _ q20 q17 (@Cash.Proof.azl ℚ q3 Cash.Proof.z)
                                                                have q22 := Cash.Proof.both _ _ _ _ _ _ _ q21 q16 (@Cash.Proof.azl ℚ q3 Cash.Proof.z)
                                                                have q23 := Cash.Proof.normNeg (@Cash.Proof.node Rat q3 (@Nat.cast Rat (@AddMonoidWithOne.toNatCast Rat (@AddGroupWithOne.toAddMonoidWithOne Rat (@Ring.toAddGroupWithOne Rat
                                                                  (@DivisionRing.toRing Rat (@Field.toDivisionRing Rat Rat.instField))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3)
                                                                  (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 0)))) (@HAdd.hAdd Nat Nat Nat
                                                                  (@instHAdd Nat instAddNat) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3)
                                                                  (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 1)))) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat
                                                                  (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 2))))))) (@Cash.Proof.eps Rat q3)) _ _ q15 q22
                                                                have q24 := Cash.Proof.normSub _ _ _ _ _ q9 q23 (@Cash.Proof.right1 ℚ _ _ _ _ _ _ q16 (@Cash.Proof.azr ℚ _ _))
                                                                have q28 := fun (q1 : Not (@LE.le Nat instLENat (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat
                                                                  (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0)))) (@Trio.total Nat instAddNat n))) => have q25 := (@Cash.Proof.sendGap ℚ q3 ℕ (Cash.embeddingNat ℚ) (Trio.total n) (n
                                                                  (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2
                                                                  (nat_lit 0)))) rfl (Cash.Proof.negLE _ _ _ q1) :); have q26 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q8 (Cash.Proof.certify _ _ _ _ q24 q25)
                                                                  (@Cash.Proof.both ℚ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 ℚ _ _ _ _ _ _ q18 (@Cash.Proof.azl ℚ _ _)) q17 (@Cash.Proof.azr ℚ _ _)) :);
                                                                  have q27 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q5 q26 q19 :); (Cash.Proof.hfalse q27 :)
                                                                exact Classical.byContradiction q28)
                                                             | (set_option backward.isDefEq.respectTransparency false in
                                                                have q2 := @Nat.instNeZeroSucc 2
                                                                let q3 : (Cash.Proof.Setup ℚ) := { f := Rat.instField, o := Rat.linearOrder, h := Rat.instIsStrictOrderedRing }
                                                                have q4 := @Cash.Rules.natNonneg ℚ q3 (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3)
                                                                  (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 2))))
                                                                have q5 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℚ _ _ _ _ _ _ (@Cash.Proof.normAtom ℚ _ _) (@Cash.Proof.normNeg ℚ _ _ _ _ (@Cash.Proof.normZero ℚ _)
                                                                  (@Cash.Proof.azl ℚ _ _)) (@Cash.Proof.azr ℚ _ _)) q4
                                                                have q6 := @Cash.Rules.natNonneg ℚ q3 (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3)
                                                                  (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 0))))
                                                                have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℚ _ _ _ _ _ _ (@Cash.Proof.normAtom ℚ _ _) (@Cash.Proof.normNeg ℚ _ _ _ _ (@Cash.Proof.normZero ℚ _)
                                                                  (@Cash.Proof.azl ℚ _ _)) (@Cash.Proof.azr ℚ _ _)) q6
                                                                have q8 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℚ q3 (⟨1, 0, 0⟩) rfl) q7 (@Cash.Proof.aj ℚ _ _ _)
                                                                have q9 := @Cash.Proof.normAtom ℚ q3 (@Nat.cast Rat (@AddMonoidWithOne.toNatCast Rat (@AddGroupWithOne.toAddMonoidWithOne Rat (@Ring.toAddGroupWithOne Rat
                                                                  (@DivisionRing.toRing Rat (@Field.toDivisionRing Rat (@Cash.Proof.Setup.f Rat q3)))))) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                                                                  (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 1)))))
                                                                have q10 := @Cash.Rules.castNatAdd ℚ q3 (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat
                                                                  (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 0)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat
                                                                  (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 1)))) (n
                                                                  (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                                                                  (nat_lit 3))) Trio.total._proof_1 (nat_lit 2)))))
                                                                have q11 := @Cash.Proof.normAtom ℚ q3 (@Nat.cast Rat (@AddMonoidWithOne.toNatCast Rat (@AddGroupWithOne.toAddMonoidWithOne Rat (@Ring.toAddGroupWithOne Rat
                                                                  (@DivisionRing.toRing Rat (@Field.toDivisionRing Rat (@Cash.Proof.Setup.f Rat q3)))))) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                                                                  (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 0)))))
                                                                have q12 := @Cash.Rules.castNatAdd ℚ q3 (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat
                                                                  (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 1)))) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)
                                                                  (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 2))))
                                                                have q13 := Eq.trans q12 (@Cash.Proof.normAdd ℚ _ _ _ _ _ _ q9 (@Cash.Proof.normAtom ℚ _ _) (@Cash.Proof.ajs ℚ _ _ _))
                                                                have q14 := @Cash.Proof.ajs ℚ q3 (@Cash.Proof.leaf Rat q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (@Cash.Proof.pre Rat q3 (@Nat.cast Rat
                                                                  (@AddMonoidWithOne.toNatCast Rat (@AddGroupWithOne.toAddMonoidWithOne Rat (@Ring.toAddGroupWithOne Rat (@DivisionRing.toRing Rat (@Field.toDivisionRing Rat
                                                                  (@Cash.Proof.Setup.f Rat q3)))))) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3)
                                                                  (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 0))))) (nat_lit 1) (@Cash.Proof.eps Rat q3))) (@Cash.Proof.node Rat q3
                                                                  (@Cash.Proof.leaf Rat q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (@Cash.Proof.pre Rat q3 (@Nat.cast Rat (@AddMonoidWithOne.toNatCast Rat
                                                                  (@AddGroupWithOne.toAddMonoidWithOne Rat (@Ring.toAddGroupWithOne Rat (@DivisionRing.toRing Rat (@Field.toDivisionRing Rat (@Cash.Proof.Setup.f Rat q3)))))) (n (@OfNat.ofNat
                                                                  (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1
                                                                  (nat_lit 2))))) (nat_lit 1) (@Cash.Proof.eps Rat q3))) (@Cash.Proof.leaf Rat q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (@Cash.Proof.pre Rat q3 (@Nat.cast Rat
                                                                  (@AddMonoidWithOne.toNatCast Rat (@AddGroupWithOne.toAddMonoidWithOne Rat (@Ring.toAddGroupWithOne Rat (@DivisionRing.toRing Rat (@Field.toDivisionRing Rat
                                                                  (@Cash.Proof.Setup.f Rat q3)))))) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3)
                                                                  (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 1))))) (nat_lit 1) (@Cash.Proof.eps Rat q3))))
                                                                have q15 := Eq.trans q10 (Cash.Proof.normAdd _ _ _ _ _ q11 q13 q14)
                                                                have q16 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ q15 (@Cash.Proof.normOne ℚ q3) (@Cash.Proof.left0 ℚ _ _ _ _ _ _ (@Cash.Proof.left0 ℚ _ _ _ _ _ _ (@Cash.Proof.ajs ℚ _ _ _)
                                                                  (@Cash.Proof.aj ℚ _ _ _)) (@Cash.Proof.aj ℚ _ _ _))
                                                                have q17 := @Cash.Proof.cLeaf ℚ q3 (@Cash.Proof.pre Rat q3 (@Nat.cast Rat (@AddMonoidWithOne.toNatCast Rat (@AddGroupWithOne.toAddMonoidWithOne Rat (@Ring.toAddGroupWithOne Rat
                                                                  (@DivisionRing.toRing Rat (@Field.toDivisionRing Rat (@Cash.Proof.Setup.f Rat q3)))))) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                                                                  (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 0))))) (nat_lit 1) (@Cash.Proof.eps Rat q3)) (⟨1, 0, 0⟩)
                                                                  (⟨0, 1, 0⟩) rfl
                                                                have q18 := @Cash.Proof.cLeaf ℚ q3 (@Cash.Proof.pre Rat q3 (@Nat.cast Rat (@AddMonoidWithOne.toNatCast Rat (@AddGroupWithOne.toAddMonoidWithOne Rat (@Ring.toAddGroupWithOne Rat
                                                                  (@DivisionRing.toRing Rat (@Field.toDivisionRing Rat (@Cash.Proof.Setup.f Rat q3)))))) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                                                                  (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 1))))) (nat_lit 1) (@Cash.Proof.eps Rat q3)) (⟨1, 0, 0⟩)
                                                                  (⟨0, 1, 0⟩) rfl
                                                                have q19 := @Cash.Proof.cLeaf ℚ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q20 := @Cash.Proof.cLeaf ℚ q3 (@Cash.Proof.pre Rat q3 (@Nat.cast Rat (@AddMonoidWithOne.toNatCast Rat (@AddGroupWithOne.toAddMonoidWithOne Rat (@Ring.toAddGroupWithOne Rat
                                                                  (@DivisionRing.toRing Rat (@Field.toDivisionRing Rat (@Cash.Proof.Setup.f Rat q3)))))) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                                                                  (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 2))))) (nat_lit 1) (@Cash.Proof.eps Rat q3)) (⟨1, 0, 0⟩)
                                                                  (⟨0, 1, 0⟩) rfl
                                                                have q21 := Cash.Proof.both _ _ _ _ _ _ _ q19 q20 (@Cash.Proof.azl ℚ q3 Cash.Proof.z)
                                                                have q22 := Cash.Proof.both _ _ _ _ _ _ _ q21 q18 (@Cash.Proof.azl ℚ q3 Cash.Proof.z)
                                                                have q23 := Cash.Proof.both _ _ _ _ _ _ _ q22 q17 (@Cash.Proof.azl ℚ q3 Cash.Proof.z)
                                                                have q24 := Cash.Proof.normNeg (@Cash.Proof.node Rat q3 (@Nat.cast Rat (@AddMonoidWithOne.toNatCast Rat (@AddGroupWithOne.toAddMonoidWithOne Rat (@Ring.toAddGroupWithOne Rat
                                                                  (@DivisionRing.toRing Rat (@Field.toDivisionRing Rat Rat.instField))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3)
                                                                  (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 0)))) (@HAdd.hAdd Nat Nat Nat
                                                                  (@instHAdd Nat instAddNat) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3)
                                                                  (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 1)))) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat
                                                                  (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 2))))))) (@Cash.Proof.eps Rat q3)) _ _ q16 q23
                                                                have q25 := Cash.Proof.normSub _ _ _ _ _ q9 q24 (@Cash.Proof.right0 ℚ _ _ _ _ _ _ (@Cash.Proof.right1 ℚ _ _ _ _ _ _ q18 (@Cash.Proof.azr ℚ _ _)) (@Cash.Proof.aj ℚ _ _ _))
                                                                have q29 := fun (q1 : Not (@LE.le Nat instLENat (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat
                                                                  (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 1)))) (@Trio.total Nat instAddNat n))) => have q26 := (@Cash.Proof.sendGap ℚ q3 ℕ (Cash.embeddingNat ℚ) (Trio.total n) (n
                                                                  (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2
                                                                  (nat_lit 1)))) rfl (Cash.Proof.negLE _ _ _ q1) :); have q27 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q8 (Cash.Proof.certify _ _ _ _ q25 q26)
                                                                  (@Cash.Proof.both ℚ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 ℚ _ _ _ _ _ _ q19 (@Cash.Proof.azl ℚ _ _)) q17 (@Cash.Proof.azr ℚ _ _)) :);
                                                                  have q28 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q5 q27 q20 :); (Cash.Proof.hfalse q28 :)
                                                                exact Classical.byContradiction q29)
                                                             | (set_option backward.isDefEq.respectTransparency false in
                                                                have q2 := @Nat.instNeZeroSucc 2
                                                                let q3 : (Cash.Proof.Setup ℚ) := { f := Rat.instField, o := Rat.linearOrder, h := Rat.instIsStrictOrderedRing }
                                                                have q4 := @Cash.Rules.natNonneg ℚ q3 (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3)
                                                                  (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 0))))
                                                                have q5 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℚ _ _ _ _ _ _ (@Cash.Proof.normAtom ℚ _ _) (@Cash.Proof.normNeg ℚ _ _ _ _ (@Cash.Proof.normZero ℚ _)
                                                                  (@Cash.Proof.azl ℚ _ _)) (@Cash.Proof.azr ℚ _ _)) q4
                                                                have q6 := @Cash.Proof.normAtom ℚ q3 (@Nat.cast Rat (@AddMonoidWithOne.toNatCast Rat (@AddGroupWithOne.toAddMonoidWithOne Rat (@Ring.toAddGroupWithOne Rat
                                                                  (@DivisionRing.toRing Rat (@Field.toDivisionRing Rat (@Cash.Proof.Setup.f Rat q3)))))) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                                                                  (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 2)))))
                                                                have q7 := @Cash.Rules.castNatAdd ℚ q3 (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat
                                                                  (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 0)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat
                                                                  (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 1)))) (n
                                                                  (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                                                                  (nat_lit 3))) Trio.total._proof_1 (nat_lit 2)))))
                                                                have q8 := @Cash.Proof.normAtom ℚ q3 (@Nat.cast Rat (@AddMonoidWithOne.toNatCast Rat (@AddGroupWithOne.toAddMonoidWithOne Rat (@Ring.toAddGroupWithOne Rat
                                                                  (@DivisionRing.toRing Rat (@Field.toDivisionRing Rat (@Cash.Proof.Setup.f Rat q3)))))) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                                                                  (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 0)))))
                                                                have q9 := @Cash.Rules.castNatAdd ℚ q3 (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat
                                                                  (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 1)))) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)
                                                                  (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 2))))
                                                                have q10 := Eq.trans q9 (@Cash.Proof.normAdd ℚ _ _ _ _ _ _ (@Cash.Proof.normAtom ℚ _ _) q6 (@Cash.Proof.ajs ℚ _ _ _))
                                                                let q11 := @Cash.Proof.pre Rat q3 (@Nat.cast Rat (@AddMonoidWithOne.toNatCast Rat (@AddGroupWithOne.toAddMonoidWithOne Rat (@Ring.toAddGroupWithOne Rat
                                                                  (@DivisionRing.toRing Rat (@Field.toDivisionRing Rat (@Cash.Proof.Setup.f Rat q3)))))) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                                                                  (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 0))))) (nat_lit 1) (@Cash.Proof.eps Rat q3)
                                                                let q12 := @Cash.Proof.pre Rat q3 (@Nat.cast Rat (@AddMonoidWithOne.toNatCast Rat (@AddGroupWithOne.toAddMonoidWithOne Rat (@Ring.toAddGroupWithOne Rat
                                                                  (@DivisionRing.toRing Rat (@Field.toDivisionRing Rat (@Cash.Proof.Setup.f Rat q3)))))) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                                                                  (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 1))))) (nat_lit 1) (@Cash.Proof.eps Rat q3)
                                                                have q13 := @Cash.Proof.ajs ℚ q3 (@Cash.Proof.leaf Rat q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q11) (@Cash.Proof.node Rat q3
                                                                  (@Cash.Proof.leaf Rat q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (@Cash.Proof.pre Rat q3 (@Nat.cast Rat (@AddMonoidWithOne.toNatCast Rat
                                                                  (@AddGroupWithOne.toAddMonoidWithOne Rat (@Ring.toAddGroupWithOne Rat (@DivisionRing.toRing Rat (@Field.toDivisionRing Rat (@Cash.Proof.Setup.f Rat q3)))))) (n (@OfNat.ofNat
                                                                  (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1
                                                                  (nat_lit 2))))) (nat_lit 1) (@Cash.Proof.eps Rat q3))) (@Cash.Proof.leaf Rat q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q12))
                                                                have q14 := Eq.trans q7 (Cash.Proof.normAdd _ _ _ _ _ q8 q10 q13)
                                                                have q15 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ q14 (@Cash.Proof.normOne ℚ q3) (@Cash.Proof.left0 ℚ _ _ _ _ _ _ (@Cash.Proof.left0 ℚ _ _ _ _ _ _ (@Cash.Proof.ajs ℚ _ _ _)
                                                                  (@Cash.Proof.aj ℚ _ _ _)) (@Cash.Proof.aj ℚ _ _ _))
                                                                have q16 := @Cash.Proof.cLeaf ℚ q3 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q17 := @Cash.Proof.cLeaf ℚ q3 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q18 := @Cash.Proof.cLeaf ℚ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q19 := @Cash.Proof.cLeaf ℚ q3 (@Cash.Proof.pre Rat q3 (@Nat.cast Rat (@AddMonoidWithOne.toNatCast Rat (@AddGroupWithOne.toAddMonoidWithOne Rat (@Ring.toAddGroupWithOne Rat
                                                                  (@DivisionRing.toRing Rat (@Field.toDivisionRing Rat (@Cash.Proof.Setup.f Rat q3)))))) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                                                                  (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 2))))) (nat_lit 1) (@Cash.Proof.eps Rat q3)) (⟨1, 0, 0⟩)
                                                                  (⟨0, 1, 0⟩) rfl
                                                                have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.azl ℚ q3 Cash.Proof.z)
                                                                have q21 := Cash.Proof.both _ _ _ _ _ _ _ q20 q17 (@Cash.Proof.azl ℚ q3 Cash.Proof.z)
                                                                have q22 := Cash.Proof.both _ _ _ _ _ _ _ q21 q16 (@Cash.Proof.azl ℚ q3 Cash.Proof.z)
                                                                have q23 := Cash.Proof.normNeg (@Cash.Proof.node Rat q3 (@Nat.cast Rat (@AddMonoidWithOne.toNatCast Rat (@AddGroupWithOne.toAddMonoidWithOne Rat (@Ring.toAddGroupWithOne Rat
                                                                  (@DivisionRing.toRing Rat (@Field.toDivisionRing Rat Rat.instField))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3)
                                                                  (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 0)))) (@HAdd.hAdd Nat Nat Nat
                                                                  (@instHAdd Nat instAddNat) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3)
                                                                  (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 1)))) (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat
                                                                  (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 2))))))) (@Cash.Proof.eps Rat q3)) _ _ q15 q22
                                                                have q24 := @Cash.Proof.azr ℚ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                let q25 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q12
                                                                have q26 := @Cash.Proof.aj ℚ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q25
                                                                have q27 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q19 q24) q26
                                                                have q28 := @Cash.Proof.aj ℚ q3 (@Cash.Proof.node Rat q3 (@Cash.Proof.leaf Rat q3 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } (@Cash.Proof.eps Rat q3)) q25)
                                                                  (@Cash.Proof.leaf Rat q3 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q11)
                                                                have q29 := Cash.Proof.normSub _ _ _ _ _ q6 q23 (Cash.Proof.right0 _ _ _ _ _ q27 q28)
                                                                have q32 := @Cash.Rules.natNonneg ℚ q3 (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat
                                                                  (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 1))))
                                                                have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℚ _ _ _ _ _ _ (@Cash.Proof.normAtom ℚ _ _) (@Cash.Proof.normNeg ℚ _ _ _ _
                                                                  (@Cash.Proof.normZero ℚ _) (@Cash.Proof.azl ℚ q3 Cash.Proof.z)) (@Cash.Proof.azr ℚ _ _)) q32
                                                                have q36 := fun (q1 : Not (@LE.le Nat instLENat (n (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat
                                                                  (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 2)))) (@Trio.total Nat instAddNat n))) => have q30 := (@Cash.Proof.sendGap ℚ q3 ℕ (Cash.embeddingNat ℚ) (Trio.total n) (n
                                                                  (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2
                                                                  (nat_lit 2)))) rfl (Cash.Proof.negLE _ _ _ q1) :); have q31 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℚ q3 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q29 q30)
                                                                  (@Cash.Proof.right0 ℚ _ _ _ _ q25 _ (@Cash.Proof.right0 ℚ _ _ q25 _ _ q25 q18 (@Cash.Proof.azl ℚ _ q25)) (@Cash.Proof.aj ℚ _ q25 _)) :);
                                                                  have q34 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q31 q33 (@Cash.Proof.left0 ℚ _ q25 _ _ _ _ (@Cash.Proof.cLeaf ℚ _ q12 _ _ rfl) (@Cash.Proof.azl ℚ _ _)) :);
                                                                  have q35 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q5 q34 q16 :); (Cash.Proof.hfalse q35 :)
                                                                exact Classical.byContradiction q36))

private lemma sum_total (n : Trio ℕ) : ∑ i, n i = n.total := by
  rw [Fin.sum_univ_three, add_assoc]; rfl

private lemma sides {n : Trio ℕ} {i j} (h : i ≠ j) :
    n i + n j ≤ n.total := by
  rw [← sum_total, ← Finset.sum_pair h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

set_option maxHeartbeats 4000000 in
lemma allocate {k : ℕ} (hk : 2 ≤ k) (s : Share) : Nonempty (Allocation k s) := by
  obtain ⟨i,j,hij,hi,hj⟩ := two_large s
  let f : Trio ℕ := fun l => ⌊s.val l * (k - 2 : ℝ)⌋₊
  have hf l : (f l : ℝ) ≤ s.val l * (k - 2 : ℝ) ∧
      s.val l * (k - 2 : ℝ) < f l + 1 := by
    constructor <;> (first
                     | (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let q3 := s.val l * (Nat.cast k - 2)
                        let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                        let q6 := ⌊q3⌋
                        let q7 : ℝ := Int.cast q6
                        let q8 := max q7 0
                        let q9 := Cash.Proof.pre q8 (nat_lit 1) Cash.Proof.eps
                        have q10 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q11 := @Cash.Proof.normNeg _ q5 _ _ _ (@Cash.Proof.normAtom ℝ q5 q8) q10
                        let q12 := Cash.Proof.pre q7 (nat_lit 1) Cash.Proof.eps
                        let q13 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q12
                        let q14 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q9
                        have q15 := @Cash.Proof.normSub _ q5 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q7) q11 (@Cash.Proof.ajs ℝ q5 q13 q14)
                        have q17 := fun (q4 : q8 = q7) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q15 q4
                        have q19 := @Cash.Proof.normSub ℝ q5 0 q8 Cash.Proof.z q14 q14 (@Cash.Proof.normZero ℝ q5) q11 (@Cash.Proof.azl ℝ q5 q14)
                        have q21 := fun (q18 : q8 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q19 q18
                        have q22 := @And.right (q7 ≤ q8) (0 ≤ q8 ∧ (q8 = q7 ∨ q8 = 0)) (@Cash.Rules.max_rule ℝ q5 q7 0)
                        let q24 := Cash.Proof.pre (s.val l) (nat_lit 1) Cash.Proof.eps
                        have q25 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q24) rfl
                        let q26 : ℝ := Cash.Proof.pre (Nat.cast k) (nat_lit 1) Cash.Proof.eps
                        have q27 := @Cash.Proof.preL _ q5 (s.val l) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q26)
                        have q28 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
                        let q29 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } q24
                        let q30 := Cash.Proof.pre (s.val l) (nat_lit 1) q26
                        let q31 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q30
                        have q32 := @Cash.Proof.mulR _ q5 _ _ _ _ _ _ q25 q28 (@Cash.Proof.ajs ℝ q5 q29 q31)
                        have q33 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                        have q34 := @Cash.Proof.normNeg _ q5 _ _ _ (@Cash.Proof.normNat ℝ q5 2) q33
                        have q35 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                        have q36 := @Cash.Proof.normSub _ q5 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast k)) q34 q35
                        have q37 := @Cash.Proof.normMul _ q5 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (s.val l)) q36 q32
                        have q38 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        let q39 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q12
                        have q40 := @Cash.Proof.normNeg ℝ q5 q7 q13 q39 (@Cash.Proof.normAtom ℝ q5 q7) q38
                        have q41 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q39 q31) q29
                        have q42 := @Cash.Proof.left0 _ q5 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q31 q39) q41
                        have q43 := @And.left (Int.cast q6 ≤ q3) (q3 < Int.cast q6 + 1) (Cash.Rules.realFloor q3)
                        have q44 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ q5 _ _ _ _ _ q37 q40 q42) q43
                        let q45 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q9
                        have q46 := @Eq.trans ℝ (Nat.cast (Int.toNat q6)) q8 q45 (@Cash.Rules.castIntToNat ℝ q5 q6) (@Cash.Proof.normAtom ℝ q5 q8)
                        have q47 := @Cash.Proof.cLeaf ℝ q5 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q48 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                        have q49 := @Cash.Proof.both ℝ q5 q31 q29 (Cash.Proof.leaf ⟨0, 1, 0⟩ q30) (Cash.Proof.leaf ⟨2, 0, 0⟩ q24) Cash.Proof.z Cash.Proof.z Cash.Proof.z q47 q48 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                        have q50 := @Cash.Proof.aj ℝ q5 q45 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q30) (Cash.Proof.leaf ⟨2, 0, 0⟩ q24))
                        have q51 := @Cash.Proof.normSub _ q5 _ _ _ _ _ (Eq.trans (Cash.Rules.realNFloor q3) q46) (@Cash.Proof.normNeg _ q5 _ _ _ q37 q49) q50
                        have q53 := @Cash.Proof.left1 ℝ q5 q39 q31 (Cash.Proof.leaf ⟨0, 1, 0⟩ q30) Cash.Proof.z q39 q47 (@Cash.Proof.azr ℝ q5 q39)
                        have q54 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q53 q48 (@Cash.Proof.azr ℝ q5 q39)
                        have q55 := @Cash.Proof.right1 _ q5 _ _ _ _ _ q54 (@Cash.Proof.aj ℝ q5 q45 q39)
                        have q56 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q57 := @Cash.Proof.both ℝ q5 q14 q13 q45 q39 Cash.Proof.z Cash.Proof.z Cash.Proof.z q56 q38 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                        have q61 := @Cash.Proof.sendCmp ℝ q5 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 2 k hk
                        have q62 := @Cash.Proof.normNeg _ q5 _ _ _ (@Cash.Proof.normNat ℝ q5 2) q33
                        have q63 := @Cash.Proof.normSub _ q5 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast k)) q62 q35
                        have q64 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                        have q65 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q26) rfl
                        have q66 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q26)
                        have q67 := @Cash.Proof.hmul _ q5 _ _ _ _ _ (@Cash.Proof.certify _ q5 _ _ _ _ q63 q61) (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.mulL _ q5 _ _ _ _ _ _ q64 q65 q66)
                        have q68 := @Subtype.property (Trio ℝ) (fun v => Interior v) s
                        have q69 := @Cash.Proof.normNeg _ q5 _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                        have q70 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q24)
                        have q71 := @Cash.Proof.normSub _ q5 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (s.val l)) q69 q70
                        have q72 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ q71 (Interior.nonneg q68 l)
                        have q73 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q24) rfl
                        have q74 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q27 rfl
                        have q75 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q24) (Cash.Proof.leaf ⟨1, 0, 1⟩ q30)
                        have q76 := @Cash.Proof.hmul _ q5 _ Cash.Proof.Kind.ge _ _ _ q72 q67 (@Cash.Proof.mulR _ q5 _ _ _ _ _ _ q73 q74 q75)
                        have q77 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q30) (@Eq.refl Bool true)
                        have q78 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q24) rfl
                        have q79 := @Cash.Proof.mulL ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ q30) (Cash.Proof.leaf ⟨0, 1, 0⟩ q24) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q31 q29 (Cash.Proof.node q31 q29) q77 q78 (@Cash.Proof.aj ℝ q5 q31 q29)
                        have q80 := @Cash.Proof.hmul _ q5 Cash.Proof.Kind.ge _ _ _ _ q76 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q79
                        have q81 := @Cash.Proof.right1 ℝ q5 q45 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q30) (Cash.Proof.leaf ⟨2, 0, 0⟩ q24)) (Cash.Proof.node q31 q29) Cash.Proof.z q45 q49 (@Cash.Proof.azr ℝ q5 q45)
                        have q84 := fun (q1 : ¬Nat.cast (f l) ≤ q3) => have q52 := (@Cash.Proof.certify _ q5 Cash.Proof.Kind.gt _ _ _ q51 (Cash.Proof.negLE _ _ _ q1) :); have q59 := (fun (q23 : Cash.Proof.Holds Cash.Proof.Kind.eq
                          (Cash.Proof.node q14 q13)) => have q58 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q23 (@Cash.Proof.hadd _ q5 _ _ _ _ _ q44 q52 q55) q57 :); (Cash.Proof.hfalse q58 :) :); have q60 := (Or.resolve_left
                          (Or.imp q17 q21 (And.right q22)) q59 :); have q82 := (@Cash.Proof.hadd _ q5 Cash.Proof.Kind.ge _ _ _ _ q80 q52 q81 :); have q83 := (@Cash.Proof.hadd _ q5 _ Cash.Proof.Kind.gt _ _ _ q60 q82 q56 :);
                          (@Cash.Proof.hfalse _ q5 q83 :)
                        exact Classical.byContradiction q84)
                     | (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let q3 := s.val l * (Nat.cast k - 2)
                        let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                        let q5 := Cash.Proof.pre (s.val l) (nat_lit 1) Cash.Proof.eps
                        have q6 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                        have q7 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)
                        have q8 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL _ q4 (s.val l) _ _ _ 1 q7) rfl
                        let q9 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } q5
                        let q10 := Cash.Proof.pre (s.val l) (nat_lit 1) (Cash.Proof.pre (Nat.cast k) (nat_lit 1) Cash.Proof.eps)
                        let q11 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q10
                        have q12 := @Cash.Proof.mulR _ q4 _ _ _ _ _ _ q6 q8 (@Cash.Proof.ajs ℝ q4 q9 q11)
                        have q13 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                        have q14 := @Cash.Proof.normNeg _ q4 _ _ _ (@Cash.Proof.normNat ℝ q4 2) q13
                        have q15 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                        have q16 := @Cash.Proof.normSub _ q4 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast k)) q14 q15
                        have q17 := @Cash.Proof.normMul _ q4 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (s.val l)) q16 q12
                        have q18 := @Cash.Proof.cLeaf ℝ q4 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q19 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                        let q20 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                        let q21 := Cash.Proof.leaf ⟨2, 0, 0⟩ q5
                        have q22 := @Cash.Proof.both ℝ q4 q11 q9 q20 q21 Cash.Proof.z Cash.Proof.z Cash.Proof.z q18 q19 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                        let q23 := ⌊q3⌋
                        let q24 : ℝ := Int.cast q23
                        let q25 := Cash.Proof.pre q24 (nat_lit 1) Cash.Proof.eps
                        let q26 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q25
                        have q27 := @Cash.Proof.ajs ℝ q4 q26 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                        have q28 := @Cash.Proof.normAdd _ q4 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q24) (@Cash.Proof.normOne ℝ q4) q27
                        let q29 := Cash.Proof.node q20 q21
                        have q30 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q29
                        let q31 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } Cash.Proof.eps) q29
                        have q32 := @Cash.Proof.left0 _ q4 _ _ _ _ _ q30 (@Cash.Proof.aj ℝ q4 q31 q26)
                        have q33 := @Cash.Proof.normSub _ q4 _ _ _ _ _ q28 (@Cash.Proof.normNeg _ q4 _ _ _ q17 q22) q32
                        let q34 : ℝ := Int.cast q23
                        have q35 := @And.right (q34 ≤ q3) (q3 < q34 + 1) (Cash.Rules.realFloor q3)
                        have q36 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.gt _ _ _ q33 q35
                        let q37 := max q24 0
                        have q38 := Eq.trans (@Cash.Rules.castIntToNat ℝ q4 q23) (@Cash.Proof.normAtom ℝ q4 q37)
                        let q39 := Cash.Proof.pre q37 (nat_lit 1) Cash.Proof.eps
                        let q40 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q39
                        have q41 := @Cash.Proof.ajs ℝ q4 q40 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                        have q42 := @Cash.Proof.normAdd _ q4 _ _ _ _ _ (Eq.trans (Cash.Rules.realNFloor q3) q38) (@Cash.Proof.normOne ℝ q4) q41
                        have q43 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q44 := @Cash.Proof.cLeaf ℝ q4 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        let q45 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q39
                        have q46 := @Cash.Proof.both ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q40 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q45 Cash.Proof.z Cash.Proof.z Cash.Proof.z q43 q44 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                        let q47 := Cash.Proof.node q11 q9
                        have q48 := @Cash.Proof.ajs ℝ q4 q47 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                        let q49 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } Cash.Proof.eps) q47
                        have q50 := @Cash.Proof.right0 _ q4 _ _ _ _ _ q48 (@Cash.Proof.aj ℝ q4 q49 q45)
                        have q51 := @Cash.Proof.normSub _ q4 _ _ _ _ _ q17 (@Cash.Proof.normNeg _ q4 _ _ _ q42 q46) q50
                        have q53 := @And.left (q24 ≤ q37) (0 ≤ q37 ∧ (q37 = q24 ∨ q37 = 0)) (@Cash.Rules.max_rule ℝ q4 q24 0)
                        have q54 := @Cash.Proof.cLeaf ℝ q4 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        let q55 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q25
                        have q56 := @Cash.Proof.normNeg ℝ q4 q24 q26 q55 (@Cash.Proof.normAtom ℝ q4 q24) q54
                        have q57 := @Cash.Proof.normSub _ q4 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q37) q56 (@Cash.Proof.ajs ℝ q4 q40 q55)
                        have q58 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ q57 q53
                        have q59 := @Cash.Proof.cLeaf ℝ q4 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q60 := @Cash.Proof.right1 ℝ q4 q55 q40 q45 Cash.Proof.z q55 q59 (@Cash.Proof.azr ℝ q4 q55)
                        have q61 := @Cash.Proof.left1 ℝ q4 q49 q45 (Cash.Proof.node q55 q40) q55 (Cash.Proof.node q49 q55) q60 (@Cash.Proof.aj ℝ q4 q49 q55)
                        have q62 := @Cash.Proof.cLeaf ℝ q4 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q63 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                        have q64 := @Cash.Proof.both ℝ q4 q20 q21 q11 q9 Cash.Proof.z Cash.Proof.z Cash.Proof.z q62 q63 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                        have q65 := @Cash.Proof.both ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q29 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q47 Cash.Proof.z Cash.Proof.z Cash.Proof.z q43 q64 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                        have q66 := @Cash.Proof.both ℝ q4 q31 q26 q49 q55 Cash.Proof.z Cash.Proof.z Cash.Proof.z q65 q54 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                        have q68 := fun (q1 : ¬q3 < Nat.cast (f l) + 1) => have q52 := (@Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ q51 (Cash.Proof.negLT _ _ _ q1) :); have q67 := (@Cash.Proof.hadd _ q4 _ Cash.Proof.Kind.ge _ _ _ q36
                          (@Cash.Proof.hadd _ q4 _ _ _ _ _ q52 q58 q61) q66 :); (@Cash.Proof.hfalse _ q4 q67 :)
                        exact Classical.byContradiction q68))
  let r := k - 1 - f.total
  have hr : 1 ≤ r ∧ r ≤ 3 ∧ f.total + r + 1 = k := by
    have e : f.total + 2 ≤ k ∧ k < f.total + 5 := by
      constructor <;> (first
                       | (set_option backward.isDefEq.respectTransparency false in
                          let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                          have q3 := @Nat.instNeZeroSucc 2
                          have q4 := @Cash.Proof.normAtom ℝ q2 (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 0) _))
                          have q5 := @Cash.Proof.normAtom ℝ q2 (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 1) _))
                          have q6 := @Cash.Proof.normAtom ℝ q2 (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 2) _))
                          let q7 := @Cash.Proof.pre ℝ _ (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 1) _)) (nat_lit 1) Cash.Proof.eps
                          let q8 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q7
                          let q9 := @Cash.Proof.pre ℝ _ (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 2) _)) (nat_lit 1) Cash.Proof.eps
                          let q10 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q9
                          have q11 := @Cash.Proof.normAdd _ q2 _ _ _ _ _ q5 q6 (@Cash.Proof.aj ℝ q2 q8 q10)
                          let q12 := @Cash.Proof.pre ℝ _ (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 0) _)) (nat_lit 1) Cash.Proof.eps
                          let q13 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q12
                          have q14 := @Cash.Proof.right1 _ q2 _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q13 q10) (@Cash.Proof.aj ℝ q2 q8 (Cash.Proof.node q10 q13))
                          have q15 := @Cash.Proof.cLeaf ℝ q2 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q16 := @Cash.Proof.cLeaf ℝ q2 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q17 := @Cash.Proof.cLeaf ℝ q2 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q18 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q19 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q15 q18 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q20 := @Cash.Proof.normNeg _ q2 _ _ _ (@Cash.Proof.normAdd _ q2 _ _ _ _ _ q4 q11 q14) q19
                          let q21 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q7
                          have q22 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q21
                          let q23 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } Cash.Proof.eps) q21
                          let q24 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q9
                          let q25 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q12
                          let q26 := Cash.Proof.node q24 q25
                          have q27 := @Cash.Proof.right0 _ q2 _ _ _ _ _ q22 (@Cash.Proof.aj ℝ q2 q23 q26)
                          have q28 := @Cash.Proof.normSub _ q2 _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q20 q27
                          have q29 := @Subtype.property (Trio ℝ) (fun v => Interior v) s
                          have q30 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.eq _ _ _ q28 (Interior.total q29)
                          have q31 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                          have q32 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q7) rfl
                          let q33 : ℝ := Cash.Proof.pre (Nat.cast k) (nat_lit 1) Cash.Proof.eps
                          have q34 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q2 q33) rfl
                          have q35 := @Cash.Proof.preR _ q2 (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q7)
                          have q36 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) q35 rfl
                          let q37 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q33
                          let q38 := Cash.Proof.pre (Nat.cast k) (nat_lit 1) q7
                          let q39 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q38
                          have q40 := @Cash.Proof.mulL _ q2 _ _ _ _ _ _ q34 q36 (@Cash.Proof.ajs ℝ q2 q37 q39)
                          have q41 := @Cash.Proof.aj ℝ q2 q23 (Cash.Proof.node q39 q37)
                          have q42 := @Cash.Proof.mulR _ q2 _ _ _ _ _ _ (@Cash.Proof.mulL _ q2 _ _ _ _ _ _ q31 q32 q22) q40 q41
                          have q43 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q9) rfl
                          have q44 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q12) rfl
                          have q45 := @Cash.Proof.mulL ℝ q2 q24 q25 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q24 q25 q26 q43 q44 (@Cash.Proof.aj ℝ q2 q24 q25)
                          have q46 := @Cash.Proof.preR _ q2 (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q9)
                          have q47 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) q46 rfl
                          have q48 := @Cash.Proof.preR _ q2 (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q12)
                          have q49 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) q48 rfl
                          let q50 := Cash.Proof.pre (Nat.cast k) (nat_lit 1) q9
                          let q51 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q50
                          let q52 := Cash.Proof.pre (Nat.cast k) (nat_lit 1) q12
                          let q53 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q52
                          have q54 := @Cash.Proof.mulL _ q2 _ _ _ _ _ _ q47 q49 (@Cash.Proof.aj ℝ q2 q51 q53)
                          have q55 := @Cash.Proof.ajs ℝ q2 q26 (Cash.Proof.node q51 q53)
                          let q56 := Cash.Proof.node q21 q51
                          have q57 := @Cash.Proof.right0 _ q2 _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q21 q51) (@Cash.Proof.aj ℝ q2 q56 q53)
                          let q58 := Cash.Proof.node q56 q53
                          have q59 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q58
                          let q60 := Cash.Proof.node q37 q25
                          have q61 := @Cash.Proof.right1 _ q2 _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q37 q25) (@Cash.Proof.aj ℝ q2 q24 q60)
                          let q62 := Cash.Proof.node q24 q60
                          have q63 := @Cash.Proof.left1 _ q2 _ _ _ _ _ q61 (@Cash.Proof.aj ℝ q2 q39 q62)
                          have q64 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q58) (Cash.Proof.node q39 q62)
                          have q65 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ q2 _ _ _ _ _ q57 q59) q63 q64
                          have q66 := @Cash.Proof.mulL _ q2 _ _ _ _ _ _ q42 (@Cash.Proof.mulR _ q2 _ _ _ _ _ _ q45 q54 q55) q65
                          have q67 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                          have q68 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q2 q52) (@Eq.refl Bool true)
                          have q69 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q7) rfl
                          have q70 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q2 q50) (@Eq.refl Bool true)
                          let q71 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q50
                          have q72 := @Cash.Proof.mulL _ q2 _ _ _ _ _ _ q69 q70 (@Cash.Proof.aj ℝ q2 q8 q71)
                          let q73 := Cash.Proof.node q8 q71
                          let q74 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q52
                          have q75 := @Cash.Proof.mulL _ q2 _ _ _ _ _ _ q72 q68 (@Cash.Proof.aj ℝ q2 q73 q74)
                          let q76 := Cash.Proof.node q73 q74
                          have q77 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q76
                          have q78 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q2 q38) (@Eq.refl Bool true)
                          have q79 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q9) rfl
                          have q80 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q2 q33) rfl
                          have q81 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q12) rfl
                          have q82 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 1⟩ q33) q13
                          let q83 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q33) q13
                          have q84 := @Cash.Proof.mulL ℝ q2 q37 q25 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q33) q13 q83 q80 q81 q82
                          have q85 := @Cash.Proof.mulL _ q2 _ _ _ _ _ _ q79 q84 (@Cash.Proof.aj ℝ q2 q10 q83)
                          let q86 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q38
                          let q87 := Cash.Proof.node q10 q83
                          have q88 := @Cash.Proof.mulL _ q2 _ _ _ _ _ _ q78 q85 (@Cash.Proof.aj ℝ q2 q86 q87)
                          have q89 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q76) (Cash.Proof.node q86 q87)
                          have q90 := @Cash.Proof.mulL _ q2 _ _ _ _ _ _ (@Cash.Proof.mulL _ q2 _ _ _ _ _ _ q67 q75 q77) q88 q89
                          have q91 := @Cash.Proof.heqMul _ q2 _ _ _ (@Cash.Proof.heqMul _ q2 _ _ _ q30 q66) q90
                          have q92 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                          have q93 := @Cash.Proof.hmul _ q2 _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) q92
                          have q94 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                          have q95 := @Cash.Proof.normNeg _ q2 _ _ _ (@Cash.Proof.normNat ℝ q2 2) q94
                          have q96 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q33) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                          have q97 := @Cash.Proof.normSub _ q2 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q95 q96
                          have q98 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q12) rfl
                          have q99 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                          let q100 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } q12
                          let q101 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q52
                          have q102 := @Cash.Proof.mulR _ q2 _ _ _ _ _ _ q98 q99 (@Cash.Proof.ajs ℝ q2 q100 q101)
                          have q103 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          let q104 : ℝ := Nat.cast k - 2
                          let q105 := @HMul.hMul ℝ ℝ ℝ _ (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 0) _)) q104
                          let q106 := @HMul.hMul ℝ ℝ ℝ _ (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 0) _)) q104
                          let q107 := ⌊q106⌋
                          let q108 : ℝ := max (Int.cast q107) (OfNat.ofNat (nat_lit 0))
                          have q109 := Eq.trans (@Cash.Rules.castIntToNat ℝ q2 ⌊q105⌋) (@Cash.Proof.normAtom ℝ q2 q108)
                          let q110 := Cash.Proof.pre q108 (nat_lit 1) Cash.Proof.eps
                          have q111 := @Cash.Proof.cLeaf ℝ q2 q110 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q112 := @Cash.Proof.normNeg _ q2 _ _ _ (Eq.trans (Cash.Rules.realNFloor q105) q109) q111
                          let q113 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q110
                          have q114 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q113 q101) q100
                          have q115 := @Cash.Proof.left0 _ q2 _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q101 q113) q114
                          have q116 := @Cash.Proof.normSub _ q2 _ _ _ _ _ (@Cash.Proof.normMul _ q2 _ _ _ _ _ q4 q97 q102) q112 q115
                          have q117 := And.left (hf (@OfNat.ofNat (Fin 3) (nat_lit 0) _))
                          have q118 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q116 q117
                          have q119 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q12) rfl
                          have q120 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q2 q110) (@Eq.refl Bool true)
                          have q121 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q2 q52) rfl
                          let q122 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q110
                          have q123 := @Cash.Proof.mulL _ q2 _ _ _ _ _ _ q120 q121 (@Cash.Proof.aj ℝ q2 q122 q53)
                          let q124 := Cash.Proof.node q122 q53
                          have q125 := @Cash.Proof.mulL _ q2 _ _ _ _ _ _ q123 q119 (@Cash.Proof.aj ℝ q2 q124 q25)
                          have q126 := @Cash.Proof.hmul _ q2 _ _ _ _ _ q118 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) q125
                          have q127 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q124
                          have q128 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q124) q25
                          have q129 := @Cash.Proof.hadd _ q2 Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q93 q126 (@Cash.Proof.right0 _ q2 _ _ _ _ _ q127 q128)
                          let q130 := @HMul.hMul ℝ ℝ ℝ _ (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 1) _)) q104
                          let q131 := @HMul.hMul ℝ ℝ ℝ _ (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 1) _)) q104
                          let q132 := ⌊q131⌋
                          let q133 : ℝ := max (Int.cast q132) (OfNat.ofNat (nat_lit 0))
                          have q134 := Eq.trans (@Cash.Rules.castIntToNat ℝ q2 ⌊q130⌋) (@Cash.Proof.normAtom ℝ q2 q133)
                          let q135 := Cash.Proof.pre q133 (nat_lit 1) Cash.Proof.eps
                          have q136 := @Cash.Proof.cLeaf ℝ q2 q135 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q137 := @Cash.Proof.normNeg _ q2 _ _ _ (Eq.trans (Cash.Rules.realNFloor q130) q134) q136
                          have q138 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q7) rfl
                          have q139 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
                          let q140 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } q7
                          let q141 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q38
                          have q142 := @Cash.Proof.mulR _ q2 _ _ _ _ _ _ q138 q139 (@Cash.Proof.aj ℝ q2 q140 q141)
                          let q143 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q135
                          have q144 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q143 q140) q141
                          have q145 := @Cash.Proof.left0 _ q2 _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q140 q143) q144
                          have q146 := @Cash.Proof.normSub _ q2 _ _ _ _ _ (@Cash.Proof.normMul _ q2 _ _ _ _ _ q5 q97 q142) q137 q145
                          have q147 := And.left (hf (@OfNat.ofNat (Fin 3) (nat_lit 1) _))
                          have q148 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q146 q147
                          have q149 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q2 q38) rfl
                          have q150 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q2 q135) (@Eq.refl Bool true)
                          have q151 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q7) rfl
                          let q152 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q135
                          have q153 := @Cash.Proof.mulL _ q2 _ _ _ _ _ _ q150 q151 (@Cash.Proof.aj ℝ q2 q152 q21)
                          have q154 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q152 q21) q39
                          have q155 := @Cash.Proof.hmul _ q2 _ _ _ _ _ q148 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.mulL _ q2 _ _ _ _ _ _ q153 q149 q154)
                          have q156 := @Cash.Rules.castNatAdd ℝ q2 (f (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                            (nat_lit 3))) Trio.total._proof_1 (nat_lit 0)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (f (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat
                            (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 1)))) (f (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat
                            (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 2)))))
                          have q157 := @Cash.Rules.castNatAdd ℝ q2 (f (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                            (nat_lit 3))) Trio.total._proof_1 (nat_lit 1)))) (f (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                            (nat_lit 3))) Trio.total._proof_1 (nat_lit 2))))
                          let q158 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q135
                          have q159 := @Eq.trans ℝ (Nat.cast (Int.toNat q132)) q133 q158 (@Cash.Rules.castIntToNat ℝ q2 q132) (@Cash.Proof.normAtom ℝ q2 q133)
                          let q160 := @HMul.hMul ℝ ℝ ℝ _ (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 2) _)) q104
                          let q161 := ⌊q160⌋
                          let q162 : ℝ := max (Int.cast q161) (OfNat.ofNat (nat_lit 0))
                          have q163 := Eq.trans (@Cash.Rules.castIntToNat ℝ q2 q161) (@Cash.Proof.normAtom ℝ q2 q162)
                          let q164 := Cash.Proof.pre q162 (nat_lit 1) Cash.Proof.eps
                          let q165 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q164
                          have q166 := @Cash.Proof.normAdd _ q2 _ _ _ _ _ (Eq.trans (Cash.Rules.realNFloor q131) q159) (Eq.trans (Cash.Rules.realNFloor q160) q163) (@Cash.Proof.aj ℝ q2 q158 q165)
                          let q167 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q110
                          have q168 := @Eq.trans ℝ (Nat.cast (Int.toNat q107)) q108 q167 (@Cash.Rules.castIntToNat ℝ q2 q107) (@Cash.Proof.normAtom ℝ q2 q108)
                          have q169 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q158 q167) q165
                          have q170 := @Cash.Proof.right0 _ q2 _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q167 q158) q169
                          have q171 := @Cash.Proof.normAdd _ q2 _ _ _ _ _ (Eq.trans (Cash.Rules.realNFloor q106) q168) (Eq.trans q157 q166) q170
                          have q172 := @Cash.Proof.ajs ℝ q2 q158 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                          let q173 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } Cash.Proof.eps) q158
                          have q174 := @Cash.Proof.left0 _ q2 _ _ _ _ _ q172 (@Cash.Proof.aj ℝ q2 q173 q167)
                          have q175 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q173 q167) q165
                          have q176 := @Cash.Proof.normAdd _ q2 _ _ _ _ _ (Eq.trans q156 q171) (@Cash.Proof.normNat ℝ q2 2) (@Cash.Proof.left0 _ q2 _ _ _ _ _ q174 q175)
                          have q177 := Eq.trans (@Cash.Rules.castNatAdd ℝ q2 (Trio.total f) 2) q176
                          have q178 := @Cash.Proof.ajs ℝ q2 q165 (Cash.Proof.leaf ⟨0, 1, 0⟩ q33)
                          have q179 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q180 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q158
                          let q181 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } Cash.Proof.eps) q158
                          have q182 := @Cash.Proof.left0 ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q158 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q181 q179 q180
                          have q183 := @Cash.Proof.left0 _ q2 _ _ _ _ _ q182 (@Cash.Proof.aj ℝ q2 q181 q167)
                          have q184 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q181 q167) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q33) q165)
                          have q185 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q183 q178 q184
                          have q186 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q187 := @Cash.Proof.cLeaf ℝ q2 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q188 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q186 q187 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q189 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q33) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                          have q190 := @Cash.Proof.normAdd _ q2 _ Cash.Proof.eps _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) (@Cash.Proof.normOne ℝ q2) q189
                          have q191 := @Cash.Proof.normNeg _ q2 (Cash.Proof.node (Nat.cast k) Cash.Proof.eps) _ _ q190 q188
                          have q192 := @Cash.Proof.normSub _ q2 _ _ _ _ _ q177 q191 q185
                          have q194 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q2 q110) rfl
                          have q195 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q2 q135) rfl
                          let q196 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q135
                          have q197 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q196
                          let q198 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } Cash.Proof.eps) q196
                          let q199 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q110
                          have q200 := @Cash.Proof.mulL _ q2 _ _ _ _ _ _ (@Cash.Proof.mulL _ q2 _ _ _ _ _ _ q92 q195 q197) q194 (@Cash.Proof.aj ℝ q2 q198 q199)
                          have q201 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q2 q33) rfl
                          have q202 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q2 q164) (@Eq.refl Bool true)
                          let q203 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q164
                          have q204 := @Cash.Proof.mulL _ q2 _ _ _ _ _ _ q201 q202 (@Cash.Proof.aj ℝ q2 q37 q203)
                          have q205 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q198 q199) (Cash.Proof.node q37 q203)
                          have q207 := @Cash.Proof.cLeaf ℝ q2 q164 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          let q208 := @HMul.hMul ℝ ℝ ℝ _ (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 2) _)) q104
                          have q209 := Eq.trans (@Cash.Rules.castIntToNat ℝ q2 ⌊q208⌋) (@Cash.Proof.normAtom ℝ q2 q162)
                          have q210 := @Cash.Proof.normNeg _ q2 _ _ _ (Eq.trans (Cash.Rules.realNFloor q208) q209) q207
                          have q211 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q9) rfl
                          have q212 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
                          let q213 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } q9
                          let q214 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q50
                          have q215 := @Cash.Proof.mulR _ q2 _ _ _ _ _ _ q211 q212 (@Cash.Proof.ajs ℝ q2 q213 q214)
                          let q216 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q164
                          have q217 := @Cash.Proof.aj ℝ q2 q214 (Cash.Proof.node q213 q216)
                          have q218 := @Cash.Proof.left1 _ q2 _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q213 q216) q217
                          have q219 := @Cash.Proof.normSub _ q2 _ _ _ _ _ (@Cash.Proof.normMul _ q2 _ _ _ _ _ q6 q97 q215) q210 q218
                          have q220 := And.left (hf (@OfNat.ofNat (Fin 3) (nat_lit 2) _))
                          have q221 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q219 q220
                          have q222 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q2 q50) rfl
                          have q223 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q9) rfl
                          have q224 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q2 q164) rfl
                          let q225 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q164
                          have q226 := @Cash.Proof.mulL _ q2 _ _ _ _ _ _ q223 q224 (@Cash.Proof.aj ℝ q2 q24 q225)
                          have q227 := @Cash.Proof.aj ℝ q2 q51 (Cash.Proof.node q24 q225)
                          have q228 := @Cash.Proof.hmul _ q2 _ _ _ _ _ q221 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.mulL _ q2 _ _ _ _ _ _ q222 q226 q227)
                          let q229 := Cash.Proof.node q51 q199
                          have q230 := @Cash.Proof.left1 _ q2 _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q199 q51) (@Cash.Proof.aj ℝ q2 q198 q229)
                          have q231 := @Cash.Proof.cLeaf ℝ q2 q164 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                          have q232 := @Cash.Proof.left1 ℝ q2 q37 q203 q225 Cash.Proof.z q37 q231 (@Cash.Proof.azr ℝ q2 q37)
                          let q233 := Cash.Proof.node q24 q37
                          have q234 := @Cash.Proof.right1 ℝ q2 q24 q225 (Cash.Proof.node q37 q203) q37 q233 q232 (@Cash.Proof.aj ℝ q2 q24 q37)
                          have q235 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q198 q229) q233
                          have q236 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q230 q234 q235
                          have q238 := @Cash.Proof.cLeaf ℝ q2 q135 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                          have q239 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps)
                          have q240 := @Cash.Proof.right1 ℝ q2 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q196 q152 Cash.Proof.z (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q238 q239
                          let q241 := Cash.Proof.node q56 q199
                          have q242 := @Cash.Proof.right0 ℝ q2 q51 q199 q21 q56 q241 (@Cash.Proof.aj ℝ q2 q21 q51) (@Cash.Proof.aj ℝ q2 q56 q199)
                          have q243 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q241
                          have q244 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q240 q242 q243
                          have q245 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q241) (Cash.Proof.node q39 q233)
                          have q246 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q244 (@Cash.Proof.aj ℝ q2 q39 q233) q245
                          have q248 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                          have q249 := @Cash.Proof.cLeaf ℝ q2 q110 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                          have q250 := @Cash.Proof.left0 ℝ q2 q122 q53 q199 Cash.Proof.z q53 q249 (@Cash.Proof.azl ℝ q2 q53)
                          have q251 := @Cash.Proof.right1 ℝ q2 q56 q199 q124 q53 q58 q250 (@Cash.Proof.aj ℝ q2 q56 q53)
                          have q252 := @Cash.Proof.both ℝ q2 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q124 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q241 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q58 (Cash.Proof.node (Cash.Proof.leaf
                            ⟨1, 0, 0⟩ Cash.Proof.eps) q58) q248 q251 q59
                          have q253 := @Cash.Proof.right1 ℝ q2 q24 q37 q25 q60 q62 (@Cash.Proof.ajs ℝ q2 q25 q37) (@Cash.Proof.aj ℝ q2 q24 q60)
                          have q254 := @Cash.Proof.right1 ℝ q2 q39 q233 q25 q62 (Cash.Proof.node q39 q62) q253 (@Cash.Proof.aj ℝ q2 q39 q62)
                          have q255 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q252 q254 q64
                          have q257 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q258 := @Cash.Proof.cLeaf ℝ q2 q50 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                          have q259 := @Cash.Proof.both ℝ q2 q8 q71 q21 q51 Cash.Proof.z Cash.Proof.z Cash.Proof.z q15 q258 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q260 := @Cash.Proof.cLeaf ℝ q2 q52 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                          have q261 := @Cash.Proof.both ℝ q2 q73 q74 q56 q53 Cash.Proof.z Cash.Proof.z Cash.Proof.z q259 q260 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q262 := @Cash.Proof.both ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q76 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q58 Cash.Proof.z Cash.Proof.z Cash.Proof.z q257 q261 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q263 := @Cash.Proof.cLeaf ℝ q2 q38 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                          have q264 := @Cash.Proof.cLeaf ℝ q2 q33 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                          have q265 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q264 q17 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q266 := @Cash.Proof.both ℝ q2 q10 q83 q24 q60 Cash.Proof.z Cash.Proof.z Cash.Proof.z q16 q265 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q267 := @Cash.Proof.both ℝ q2 q86 q87 q39 q62 Cash.Proof.z Cash.Proof.z Cash.Proof.z q263 q266 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q268 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q262 q267 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q270 := fun (q1 : ¬Trio.total f + 2 ≤ k) => have q193 := (@Cash.Proof.sendGap ℝ q2 ℕ (Cash.embeddingNat ℝ) k (Trio.total f + 2) rfl (Cash.Proof.negLE _ _ _ q1) :); have q206 := (@Cash.Proof.hmul _ q2 _ _ _ _ _
                            (@Cash.Proof.certify _ q2 _ _ _ _ q192 q193) (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.mulL _ q2 _ _ _ _ _ _ q200 q204 q205) :);
                            have q237 := (@Cash.Proof.hadd _ q2 Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q206 q228 q236 :); have q247 := (@Cash.Proof.hadd _ q2 Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q155 q237 q246 :);
                            have q256 := (@Cash.Proof.hadd _ q2 Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q129 q247 q255 :); have q269 := (@Cash.Proof.hadd _ q2 _ Cash.Proof.Kind.gt _ _ _ q91 q256 q268 :); (@Cash.Proof.hfalse _ q2 q269 :)
                          exact Classical.byContradiction q270)
                       | (set_option backward.isDefEq.respectTransparency false in
                          let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                          have q3 := @Nat.instNeZeroSucc 2
                          have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          let q5 : ℝ := Nat.cast k - 2
                          let q6 := @HMul.hMul ℝ ℝ ℝ _ (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 0) _)) q5
                          let q7 := @HMul.hMul ℝ ℝ ℝ _ (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 0) _)) q5
                          let q8 := ⌊q7⌋
                          let q9 : ℝ := max (Int.cast q8) (OfNat.ofNat (nat_lit 0))
                          have q10 := Eq.trans (@Cash.Rules.castIntToNat ℝ q2 ⌊q6⌋) (@Cash.Proof.normAtom ℝ q2 q9)
                          let q11 := Cash.Proof.pre q9 (nat_lit 1) Cash.Proof.eps
                          let q12 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q11
                          have q13 := @Cash.Proof.ajs ℝ q2 q12 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                          have q14 := @Cash.Proof.normAdd _ q2 _ _ _ _ _ (Eq.trans (Cash.Rules.realNFloor q6) q10) (@Cash.Proof.normOne ℝ q2) q13
                          have q15 := @Cash.Proof.normAtom ℝ q2 (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 0) _))
                          let q16 := @Cash.Proof.pre ℝ _ (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 0) _)) (nat_lit 1) Cash.Proof.eps
                          have q17 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q16) rfl
                          have q18 := @Cash.Proof.preR _ q2 (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q16)
                          have q19 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
                          let q20 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } q16
                          let q21 := Cash.Proof.pre (Nat.cast k) (nat_lit 1) q16
                          let q22 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q21
                          have q23 := @Cash.Proof.mulR _ q2 _ _ _ _ _ _ q17 q19 (@Cash.Proof.ajs ℝ q2 q20 q22)
                          have q24 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                          have q25 := @Cash.Proof.normNeg _ q2 _ _ _ (@Cash.Proof.normNat ℝ q2 2) q24
                          let q26 : ℝ := Cash.Proof.pre (Nat.cast k) (nat_lit 1) Cash.Proof.eps
                          let q27 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q26
                          have q28 := @Cash.Proof.ajs ℝ q2 q27 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                          have q29 := @Cash.Proof.normSub _ q2 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q25 q28
                          have q30 := @Cash.Proof.cLeaf ℝ q2 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q31 := @Cash.Proof.cLeaf ℝ q2 q16 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q32 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q21
                          let q33 := Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q16
                          have q34 := @Cash.Proof.both ℝ q2 q22 q20 q32 q33 Cash.Proof.z Cash.Proof.z Cash.Proof.z q30 q31 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q35 := @Cash.Proof.normNeg _ q2 _ _ _ (@Cash.Proof.normMul _ q2 _ _ _ _ _ q15 q29 q23) q34
                          have q36 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q32
                          have q37 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q32) (Cash.Proof.node q12 q33)
                          have q38 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q36 (@Cash.Proof.aj ℝ q2 q12 q33) q37
                          have q39 := And.right (hf (@OfNat.ofNat (Fin 3) (nat_lit 0) _))
                          have q40 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ q2 _ _ _ _ _ q14 q35 q38) q39
                          have q41 := @Cash.Rules.castNatAdd ℝ q2 (f (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                            (nat_lit 3))) Trio.total._proof_1 (nat_lit 0)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (f (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat
                            (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 1)))) (f (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat
                            (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 2)))))
                          have q42 := @Cash.Rules.castNatAdd ℝ q2 (f (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                            (nat_lit 3))) Trio.total._proof_1 (nat_lit 1)))) (f (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                            (nat_lit 3))) Trio.total._proof_1 (nat_lit 2))))
                          let q43 := @HMul.hMul ℝ ℝ ℝ _ (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 1) _)) q5
                          let q44 := ⌊q43⌋
                          let q45 : ℝ := max (Int.cast q44) (OfNat.ofNat (nat_lit 0))
                          have q46 := Eq.trans (@Cash.Rules.castIntToNat ℝ q2 q44) (@Cash.Proof.normAtom ℝ q2 q45)
                          let q47 := @HMul.hMul ℝ ℝ ℝ _ (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 2) _)) q5
                          let q48 := ⌊q47⌋
                          let q49 : ℝ := max (Int.cast q48) (OfNat.ofNat (nat_lit 0))
                          have q50 := Eq.trans (@Cash.Rules.castIntToNat ℝ q2 q48) (@Cash.Proof.normAtom ℝ q2 q49)
                          let q51 := Cash.Proof.pre q45 (nat_lit 1) Cash.Proof.eps
                          let q52 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q51
                          let q53 := Cash.Proof.pre q49 (nat_lit 1) Cash.Proof.eps
                          let q54 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q53
                          have q55 := @Cash.Proof.normAdd _ q2 _ _ _ _ _ (Eq.trans (Cash.Rules.realNFloor q43) q46) (Eq.trans (Cash.Rules.realNFloor q47) q50) (@Cash.Proof.ajs ℝ q2 q52 q54)
                          have q56 := @Eq.trans ℝ (Nat.cast (Int.toNat q8)) q9 q12 (@Cash.Rules.castIntToNat ℝ q2 q8) (@Cash.Proof.normAtom ℝ q2 q9)
                          have q57 := @Cash.Proof.ajs ℝ q2 q12 (Cash.Proof.node q54 q52)
                          have q58 := @Cash.Proof.normAdd _ q2 _ _ _ _ _ (Eq.trans (Cash.Rules.realNFloor q7) q56) (Eq.trans q42 q55) q57
                          have q59 := @Cash.Proof.ajs ℝ q2 q54 (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
                          let q60 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 5, n := nat_lit 0, d := nat_lit 0 } Cash.Proof.eps) q54
                          have q61 := @Cash.Proof.left0 _ q2 _ _ _ _ _ q59 (@Cash.Proof.aj ℝ q2 q60 q52)
                          have q62 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q60 q52) q12
                          have q63 := @Cash.Proof.normAdd _ q2 _ _ _ _ _ (Eq.trans q41 q58) (@Cash.Proof.normNat ℝ q2 5) (@Cash.Proof.left0 _ q2 _ _ _ _ _ q61 q62)
                          have q64 := Eq.trans (@Cash.Rules.castNatAdd ℝ q2 (Trio.total f) 5) q63
                          have q65 := @Cash.Proof.cLeaf ℝ q2 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q66 := @Cash.Proof.cLeaf ℝ q2 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q67 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
                          have q68 := @Cash.Proof.cLeaf ℝ q2 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q69 := @Cash.Proof.both ℝ q2 (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps) q54 (Cash.Proof.leaf ⟨0, 5, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q53) Cash.Proof.z Cash.Proof.z Cash.Proof.z q67 q68
                            (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q70 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q69 q66 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q71 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q70 q65 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          let q72 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q11
                          have q73 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 5, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q53)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q51)) (Cash.Proof.node q72 q27)
                          have q74 := @Cash.Proof.right1 _ q2 _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q27 q72) q73
                          have q75 := @Cash.Proof.normSub _ q2 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) (@Cash.Proof.normNeg _ q2 _ _ _ q64 q71) q74
                          have q77 := @Cash.Proof.ajs ℝ q2 q52 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                          let q78 := @HMul.hMul ℝ ℝ ℝ _ (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 1) _)) q5
                          have q79 := Eq.trans (@Cash.Rules.castIntToNat ℝ q2 ⌊q78⌋) (@Cash.Proof.normAtom ℝ q2 q45)
                          have q80 := @Cash.Proof.normAdd _ q2 _ _ _ _ _ (Eq.trans (Cash.Rules.realNFloor q78) q79) (@Cash.Proof.normOne ℝ q2) q77
                          have q81 := @Cash.Proof.normAtom ℝ q2 (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 1) _))
                          let q82 := @Cash.Proof.pre ℝ _ (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 1) _)) (nat_lit 1) Cash.Proof.eps
                          have q83 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q82) rfl
                          have q84 := @Cash.Proof.preR _ q2 (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q82)
                          have q85 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 rfl
                          let q86 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } q82
                          let q87 := Cash.Proof.pre (Nat.cast k) (nat_lit 1) q82
                          let q88 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q87
                          have q89 := @Cash.Proof.mulR _ q2 _ _ _ _ _ _ q83 q85 (@Cash.Proof.aj ℝ q2 q86 q88)
                          have q90 := @Cash.Proof.cLeaf ℝ q2 q82 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q91 := @Cash.Proof.cLeaf ℝ q2 q87 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          let q92 := Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q82
                          have q93 := @Cash.Proof.both ℝ q2 q86 q88 q92 (Cash.Proof.leaf ⟨0, 1, 0⟩ q87) Cash.Proof.z Cash.Proof.z Cash.Proof.z q90 q91 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q94 := @Cash.Proof.normNeg _ q2 _ _ _ (@Cash.Proof.normMul _ q2 _ _ _ _ _ q81 q29 q89) q93
                          let q95 := Cash.Proof.node q92 q52
                          have q96 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q95
                          have q97 := @Cash.Proof.left1 _ q2 _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q52 q92) q96
                          have q98 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q95) (Cash.Proof.leaf ⟨0, 1, 0⟩ q87)
                          have q99 := @Cash.Proof.normSub _ q2 _ _ _ _ _ q80 q94 (@Cash.Proof.right0 _ q2 _ _ _ _ _ q97 q98)
                          have q100 := And.right (hf (@OfNat.ofNat (Fin 3) (nat_lit 1) _))
                          have q101 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q99 q100
                          have q102 := @Cash.Proof.ajs ℝ q2 q54 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                          let q103 := @HMul.hMul ℝ ℝ ℝ _ (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 2) _)) q5
                          have q104 := Eq.trans (@Cash.Rules.castIntToNat ℝ q2 ⌊q103⌋) (@Cash.Proof.normAtom ℝ q2 q49)
                          have q105 := @Cash.Proof.normAdd _ q2 _ _ _ _ _ (Eq.trans (Cash.Rules.realNFloor q103) q104) (@Cash.Proof.normOne ℝ q2) q102
                          have q106 := @Cash.Proof.normAtom ℝ q2 (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 2) _))
                          let q107 := @Cash.Proof.pre ℝ _ (@Subtype.val (Trio ℝ) (fun v => Interior v) s (@OfNat.ofNat (Fin 3) (nat_lit 2) _)) (nat_lit 1) Cash.Proof.eps
                          have q108 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q107) rfl
                          have q109 := @Cash.Proof.preR _ q2 (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q107)
                          have q110 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q109 rfl
                          let q111 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } q107
                          let q112 := Cash.Proof.pre (Nat.cast k) (nat_lit 1) q107
                          let q113 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q112
                          have q114 := @Cash.Proof.mulR _ q2 _ _ _ _ _ _ q108 q110 (@Cash.Proof.ajs ℝ q2 q111 q113)
                          have q115 := @Cash.Proof.cLeaf ℝ q2 q112 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q116 := @Cash.Proof.cLeaf ℝ q2 q107 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q117 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q112
                          have q118 := @Cash.Proof.both ℝ q2 q113 q111 q117 (Cash.Proof.leaf ⟨2, 0, 0⟩ q107) Cash.Proof.z Cash.Proof.z Cash.Proof.z q115 q116 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q119 := @Cash.Proof.normNeg _ q2 _ _ _ (@Cash.Proof.normMul _ q2 _ _ _ _ _ q106 q29 q114) q118
                          let q120 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } Cash.Proof.eps) q54
                          have q121 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q120 q117) (Cash.Proof.leaf ⟨2, 0, 0⟩ q107)
                          have q122 := @Cash.Proof.right0 _ q2 _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q120 q117) q121
                          have q123 := @Cash.Proof.normSub _ q2 _ _ _ _ _ q105 q119 q122
                          have q124 := And.right (hf (@OfNat.ofNat (Fin 3) (nat_lit 2) _))
                          have q125 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q123 q124
                          let q126 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q82
                          let q127 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q107
                          have q128 := @Cash.Proof.normAdd _ q2 _ _ _ _ _ q81 q106 (@Cash.Proof.aj ℝ q2 q126 q127)
                          let q129 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q16
                          have q130 := @Cash.Proof.aj ℝ q2 q126 (Cash.Proof.node q127 q129)
                          have q131 := @Cash.Proof.right1 _ q2 _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q129 q127) q130
                          have q132 := @Cash.Proof.cLeaf ℝ q2 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q133 := @Cash.Proof.cLeaf ℝ q2 q107 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q134 := @Cash.Proof.cLeaf ℝ q2 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q135 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q133 q134 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q136 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q132 q135 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q137 := @Cash.Proof.normNeg _ q2 _ _ _ (@Cash.Proof.normAdd _ q2 _ _ _ _ _ q15 q128 q131) q136
                          let q138 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q82
                          have q139 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q138
                          let q140 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } Cash.Proof.eps) q138
                          let q141 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q107
                          let q142 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q16
                          let q143 := Cash.Proof.node q141 q142
                          have q144 := @Cash.Proof.right0 _ q2 _ _ _ _ _ q139 (@Cash.Proof.aj ℝ q2 q140 q143)
                          have q145 := @Cash.Proof.normSub _ q2 _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q137 q144
                          have q146 := @Subtype.property (Trio ℝ) (fun v => Interior v) s
                          have q147 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.eq _ _ _ q145 (Interior.total q146)
                          have q148 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                          have q149 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q82) rfl
                          have q150 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q2 q26) rfl
                          have q151 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) q84 rfl
                          let q152 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q26
                          let q153 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q87
                          have q154 := @Cash.Proof.mulL _ q2 _ _ _ _ _ _ q150 q151 (@Cash.Proof.ajs ℝ q2 q152 q153)
                          have q155 := @Cash.Proof.aj ℝ q2 q140 (Cash.Proof.node q153 q152)
                          have q156 := @Cash.Proof.mulR _ q2 _ _ _ _ _ _ (@Cash.Proof.mulL _ q2 _ _ _ _ _ _ q148 q149 q139) q154 q155
                          let q157 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q112
                          let q158 := Cash.Proof.node q138 q157
                          let q159 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q21
                          have q160 := @Cash.Proof.right0 _ q2 _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q138 q157) (@Cash.Proof.aj ℝ q2 q158 q159)
                          let q161 := Cash.Proof.node q158 q159
                          have q162 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q161
                          let q163 := Cash.Proof.node q152 q142
                          have q164 := @Cash.Proof.right1 _ q2 _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q152 q142) (@Cash.Proof.aj ℝ q2 q141 q163)
                          let q165 := Cash.Proof.node q141 q163
                          have q166 := @Cash.Proof.left1 _ q2 _ _ _ _ _ q164 (@Cash.Proof.aj ℝ q2 q153 q165)
                          have q167 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q161) (Cash.Proof.node q153 q165)
                          have q168 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ q2 _ _ _ _ _ q160 q162) q166 q167
                          have q169 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q107) rfl
                          have q170 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q16) rfl
                          have q171 := @Cash.Proof.mulL ℝ q2 q141 q142 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q141 q142 q143 q169 q170 (@Cash.Proof.aj ℝ q2 q141 q142)
                          have q172 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) q109 rfl
                          have q173 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) q18 rfl
                          have q174 := @Cash.Proof.mulL ℝ q2 q141 q142 q152 q157 q159 (Cash.Proof.node q157 q159) q172 q173 (@Cash.Proof.aj ℝ q2 q157 q159)
                          have q175 := @Cash.Proof.ajs ℝ q2 q143 (Cash.Proof.node q157 q159)
                          have q176 := @Cash.Proof.mulL _ q2 _ _ _ _ _ _ q156 (@Cash.Proof.mulR _ q2 _ _ _ _ _ _ q171 q174 q175) q168
                          have q177 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                          have q178 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q21) (@Eq.refl Bool true)
                          have q179 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q82) rfl
                          have q180 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q112) (@Eq.refl Bool true)
                          let q181 := Cash.Proof.node q86 q113
                          have q182 := @Cash.Proof.mulL ℝ q2 q138 q157 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q86 q113 q181 q179 q180 (@Cash.Proof.aj ℝ q2 q86 q113)
                          have q183 := @Cash.Proof.mulL _ q2 _ _ _ _ _ _ q182 q178 (@Cash.Proof.aj ℝ q2 q181 q22)
                          let q184 := Cash.Proof.node q181 q22
                          have q185 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q184
                          have q186 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q87) (@Eq.refl Bool true)
                          have q187 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q107) rfl
                          have q188 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q26) rfl
                          have q189 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q16) rfl
                          have q190 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q26) q20
                          let q191 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q26) q20
                          have q192 := @Cash.Proof.mulL ℝ q2 q152 q142 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q26) q20 q191 q188 q189 q190
                          have q193 := @Cash.Proof.mulL _ q2 _ _ _ _ _ _ q187 q192 (@Cash.Proof.aj ℝ q2 q111 q191)
                          let q194 := Cash.Proof.node q111 q191
                          have q195 := @Cash.Proof.mulL _ q2 _ _ _ _ _ _ q186 q193 (@Cash.Proof.aj ℝ q2 q88 q194)
                          have q196 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q184) (Cash.Proof.node q88 q194)
                          have q197 := @Cash.Proof.mulL _ q2 _ _ _ _ _ _ (@Cash.Proof.mulL _ q2 _ _ _ _ _ _ q177 q183 q185) q195 q196
                          have q198 := @Cash.Proof.heqMul _ q2 _ _ _ (@Cash.Proof.heqMul _ q2 _ _ _ q147 q176) q197
                          have q199 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                          have q200 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) q54
                          let q201 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 3, n := nat_lit 0, d := nat_lit 0 } Cash.Proof.eps) q54
                          have q202 := @Cash.Proof.left0 ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q54 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) q201 q199 q200
                          have q203 := @Cash.Proof.cLeaf ℝ q2 q112 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q204 := @Cash.Proof.right1 ℝ q2 q86 q113 q117 Cash.Proof.z q86 q203 (@Cash.Proof.azr ℝ q2 q86)
                          let q205 := Cash.Proof.node q86 q22
                          have q206 := @Cash.Proof.right0 ℝ q2 q181 q22 q117 q86 q205 q204 (@Cash.Proof.aj ℝ q2 q86 q22)
                          have q207 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q202 q206 (@Cash.Proof.aj ℝ q2 q201 q205)
                          have q208 := @Cash.Proof.cLeaf ℝ q2 q107 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                          have q209 := @Cash.Proof.right0 ℝ q2 q111 q191 (Cash.Proof.leaf ⟨2, 0, 0⟩ q107) Cash.Proof.z q191 q208 (@Cash.Proof.azl ℝ q2 q191)
                          have q210 := @Cash.Proof.right1 _ q2 _ _ _ _ _ q209 (@Cash.Proof.aj ℝ q2 q88 q191)
                          have q211 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q201 q205) (Cash.Proof.node q88 q191)
                          have q212 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q207 q210 q211
                          have q213 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                          have q214 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q54
                          let q215 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 4, n := nat_lit 0, d := nat_lit 0 } Cash.Proof.eps) q54
                          have q216 := @Cash.Proof.right0 ℝ q2 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) q54 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q215 q213 q214
                          have q217 := @Cash.Proof.cLeaf ℝ q2 q82 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                          let q218 := Cash.Proof.node q52 q22
                          have q219 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q217 (@Cash.Proof.aj ℝ q2 q52 q22) (@Cash.Proof.azl ℝ q2 q218)
                          have q220 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q216 q219 (@Cash.Proof.aj ℝ q2 q215 q218)
                          have q221 := @Cash.Proof.cLeaf ℝ q2 q87 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q222 := @Cash.Proof.right0 ℝ q2 q88 q191 (Cash.Proof.leaf ⟨0, 1, 0⟩ q87) Cash.Proof.z q191 q221 (@Cash.Proof.azl ℝ q2 q191)
                          have q223 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q215 q218) q191
                          have q224 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q220 q222 q223
                          have q225 := @Cash.Proof.hadd _ q2 _ Cash.Proof.Kind.gt _ _ _ q101 (@Cash.Proof.hadd _ q2 _ _ _ _ _ q125 q198 q212) q224
                          have q226 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q22
                          have q227 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨0, 5, 0⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q228 := @Cash.Proof.cLeaf ℝ q2 q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q229 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                          have q230 := @Cash.Proof.both ℝ q2 (Cash.Proof.leaf ⟨0, 5, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q53) (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q54 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) Cash.Proof.z
                            (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q227 q228 q229
                          have q231 := @Cash.Proof.cLeaf ℝ q2 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q232 := @Cash.Proof.right0 ℝ q2 q52 q22 (Cash.Proof.leaf ⟨0, 1, 0⟩ q51) Cash.Proof.z q22 q231 (@Cash.Proof.azl ℝ q2 q22)
                          have q233 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q230 q232 q226
                          have q234 := @Cash.Proof.cLeaf ℝ q2 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q235 := @Cash.Proof.right0 ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q26) q20 q27 Cash.Proof.z q20 q234 (@Cash.Proof.azl ℝ q2 q20)
                          have q236 := @Cash.Proof.left1 ℝ q2 q72 q27 q191 q20 (Cash.Proof.node q72 q20) q235 (@Cash.Proof.aj ℝ q2 q72 q20)
                          have q237 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q22) (Cash.Proof.node q72 q20)
                          have q238 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q233 q236 q237
                          have q240 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q241 := @Cash.Proof.cLeaf ℝ q2 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q242 := @Cash.Proof.both ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q32 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q22 Cash.Proof.z Cash.Proof.z Cash.Proof.z q240 q241 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q243 := @Cash.Proof.cLeaf ℝ q2 q16 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                          have q244 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q65 q243 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q245 := @Cash.Proof.both ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q32) (Cash.Proof.node q12 q33) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q22)
                            (Cash.Proof.node q72 q20) Cash.Proof.z Cash.Proof.z Cash.Proof.z q242 q244 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q247 := fun (q1 : ¬k < Trio.total f + 5) => have q76 := (@Cash.Proof.sendCmp ℝ q2 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge (Trio.total f + 5) k (Cash.Proof.negLT _ _ _ q1) :);
                            have q239 := (@Cash.Proof.hadd _ q2 _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.certify _ q2 _ _ _ _ q75 q76) q225 q238 :); have q246 := (@Cash.Proof.hadd _ q2 _ Cash.Proof.Kind.gt _ _ _ q40 q239 q245 :);
                            (@Cash.Proof.hfalse _ q2 q246 :)
                          exact Classical.byContradiction q247))
    unfold r; omega
  let n : Trio ℕ := fun l =>
    f l + (if l = i then r else 0) + (if l = j then 1 else 0)
  have e : n.total = k := by
    rw [← sum_total]
    simpa [n,Finset.sum_add_distrib,sum_total] using hr.2.2
  have n0 (l) : n l ≤ k := e ▸ side l
  refine ⟨n,e,?_,?_,?_⟩
  · have ni : k * (0.01 : ℝ) ≤ n i := by
      simp [n,hij]; (set_option backward.isDefEq.respectTransparency false in
                     let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     let q4 := ⌊s.val i * (Nat.cast k - 2)⌋
                     let q5 : ℝ := Int.cast q4
                     have q6 := And.left (And.right (@Cash.Rules.max_rule ℝ q2 q5 0))
                     have q7 := @Cash.Proof.normNeg _ q2 _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                     let q8 := max q5 0
                     let q9 := Cash.Proof.pre q8 (nat_lit 1) Cash.Proof.eps
                     let q10 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q9
                     have q11 := @Cash.Proof.normSub _ q2 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q8) q7 (@Cash.Proof.azr ℝ q2 q10)
                     have q12 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q11 q6
                     have q13 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨49, 0, 0⟩) (⟨49, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                     have q14 := @Cash.Proof.hmul _ q2 _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨49, 0, 0⟩) rfl) q13
                     have q15 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (⟨50, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q9) (@Eq.refl Bool true)
                     have q16 := @Cash.Proof.hmul ℝ q2 Cash.Proof.Kind.ge Cash.Proof.Kind.gt q10 (Cash.Proof.leaf ⟨50, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50, 0, 0⟩ q9) q12 (@Cash.Proof.hpos ℝ q2 (⟨50, 0, 0⟩) rfl) q15
                     have q17 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨49, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50, 0, 0⟩ q9)
                     have q18 := @Cash.Proof.hadd _ q2 Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q14 q16 q17
                     have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                     have q20 := @Cash.Proof.normPowOne _ q2 _ _ (@Cash.Proof.normNat ℝ q2 10)
                     have q21 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                     have q22 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                     have q23 := @Cash.Proof.invConst _ q2 _ _ _ (@Cash.Proof.powDouble _ q2 _ _ _ _ q20 q21) q22
                     have q24 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                     have q25 := @Cash.Proof.normMul _ q2 _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 1) q23 q24
                     have q26 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (Nat.cast 1) (10 ^ 2)) q25
                     let q27 : ℝ := Cash.Proof.pre (Nat.cast k) (nat_lit 1) Cash.Proof.eps
                     have q28 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) (@Cash.Proof.epsR ℝ q2 q27) rfl
                     have q29 := @Cash.Proof.normMul _ q2 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) (Eq.trans (@Cash.Rules.decimalNeg ℝ q2 1 2) q26) q28
                     have q30 := Cash.Rules.realNFloor (s.val i * (Nat.cast k - 2))
                     have q31 := @Eq.trans ℝ (Nat.cast (Int.toNat q4)) q8 q10 (@Cash.Rules.castIntToNat ℝ q2 q4) (@Cash.Proof.normAtom ℝ q2 q8)
                     have q32 := @Cash.Rules.castNatSub ℝ q2 (k - 1) (Trio.total f)
                     let q33 : ℝ := max (Nat.cast (k - 1) - Nat.cast (Trio.total f)) 0
                     let q34 := Cash.Proof.pre q33 (nat_lit 1) Cash.Proof.eps
                     let q35 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q34
                     have q36 := @Cash.Proof.normAdd _ q2 _ _ _ _ _ (Eq.trans q30 q31) (Eq.trans q32 (@Cash.Proof.normAtom ℝ q2 q33)) (@Cash.Proof.ajs ℝ q2 q10 q35)
                     have q37 := @Cash.Proof.cLeaf ℝ q2 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q38 := @Cash.Proof.cLeaf ℝ q2 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     let q39 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q34
                     let q40 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q9
                     have q41 := @Cash.Proof.both ℝ q2 q35 q10 q39 q40 Cash.Proof.z Cash.Proof.z Cash.Proof.z q37 q38 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                     have q42 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 99⟩ q27) q39
                     have q43 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 99⟩ q27) q39) q40
                     have q44 := @Cash.Proof.normSub _ q2 _ _ _ _ _ q29 (@Cash.Proof.normNeg _ q2 _ _ _ q36 q41) (@Cash.Proof.right0 _ q2 _ _ _ _ _ q42 q43)
                     have q46 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) (@Cash.Proof.epsR ℝ q2 q9) rfl
                     have q47 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 99⟩) (⟨50, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q2 q27) rfl
                     have q48 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) (@Cash.Proof.epsR ℝ q2 q34) (@Eq.refl Bool true)
                     let q49 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q27
                     let q50 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 50, d := nat_lit 0 } q34
                     have q51 := @Cash.Proof.mulL _ q2 _ _ _ _ _ _ q47 q48 (@Cash.Proof.aj ℝ q2 q49 q50)
                     have q52 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q49 q50) (Cash.Proof.leaf ⟨0, 50, 0⟩ q9)
                     have q54 := @Cash.Proof.cLeaf ℝ q2 q9 (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) rfl
                     have q55 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨49, 0, 0⟩ Cash.Proof.eps) q49
                     let q56 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 49, n := nat_lit 0, d := nat_lit 0 } Cash.Proof.eps) q49
                     have q57 := @Cash.Proof.right0 _ q2 _ _ _ _ _ q55 (@Cash.Proof.aj ℝ q2 q56 q50)
                     have q58 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q57 q54 (@Cash.Proof.azr ℝ q2 (Cash.Proof.node q56 q50))
                     have q60 := @Cash.Proof.sendCmp ℝ q2 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 1 r (And.left hr)
                     have q61 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q62 := @Cash.Proof.normNeg _ q2 _ _ _ (@Cash.Proof.normNat ℝ q2 1) q61
                     have q63 := @Cash.Proof.ajs ℝ q2 q35 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                     have q64 := @Cash.Proof.normSub _ q2 _ _ _ _ _ (Eq.trans q32 (@Cash.Proof.normAtom ℝ q2 q33)) q62 q63
                     have q65 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                     have q66 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (⟨50, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q34) rfl
                     let q67 := Cash.Proof.leaf { p := nat_lit 50, n := nat_lit 0, d := nat_lit 0 } q34
                     have q68 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 50, 0⟩ Cash.Proof.eps) q67
                     have q69 := @Cash.Proof.hmul _ q2 _ _ _ _ _ (@Cash.Proof.certify _ q2 _ _ _ _ q64 q60) (@Cash.Proof.hpos ℝ q2 (⟨50, 0, 0⟩) rfl) (@Cash.Proof.mulL _ q2 _ _ _ _ _ _ q65 q66 q68)
                     have q70 := @Cash.Proof.cLeaf ℝ q2 q34 (⟨0, 50, 0⟩) (⟨50, 0, 0⟩) rfl
                     have q71 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨49, 0, 0⟩) (⟨0, 50, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q72 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q49
                     have q73 := @Cash.Proof.azr ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q49)
                     have q74 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ (@Cash.Proof.left0 _ q2 _ _ _ _ _ q71 q72) q70 q73
                     have q76 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 48)
                     have q77 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨50, 0, 0⟩) (⟨1, 0, 49⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                     have q78 := @Cash.Proof.invConst _ q2 _ _ _ (@Cash.Proof.normNat ℝ q2 50) q77
                     have q79 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 49⟩) (⟨1, 0, 49⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                     have q80 := @Cash.Proof.normMul _ q2 _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q78 q79
                     have q81 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 49⟩) (⟨0, 1, 49⟩) rfl
                     have q82 := @Cash.Proof.normNeg _ q2 _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 1 50) q80) q81
                     let q83 := Cash.Proof.pre (s.val i) (nat_lit 1) Cash.Proof.eps
                     have q84 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q83) (Cash.Proof.leaf ⟨0, 1, 49⟩ Cash.Proof.eps)
                     have q85 := @Cash.Proof.normSub _ q2 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (s.val i)) q82 q84
                     have q86 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q85 hi
                     have q87 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 49⟩) (⟨50, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                     have q88 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (⟨50, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q83) rfl
                     have q89 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50, 0, 0⟩ q83)
                     have q90 := @Cash.Proof.hmul _ q2 _ _ _ _ _ q86 (@Cash.Proof.hpos ℝ q2 (⟨50, 0, 0⟩) rfl) (@Cash.Proof.mulL _ q2 _ _ _ _ _ _ q87 q88 q89)
                     have q91 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) (@Cash.Proof.epsL ℝ q2 q83) rfl
                     have q92 := @Cash.Proof.preL _ q2 (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q83)
                     have q93 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 1⟩) (⟨50, 0, 0⟩) (⟨25, 0, 0⟩) q92 rfl
                     let q94 := Cash.Proof.pre (Nat.cast k) (nat_lit 1) q83
                     let q95 := Cash.Proof.leaf { p := nat_lit 25, n := nat_lit 0, d := nat_lit 0 } q94
                     have q96 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨0, 50, 0⟩ q83) q95
                     have q97 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                     have q98 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q2 q27) rfl
                     let q99 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q27
                     have q100 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q99
                     have q101 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q99) (Cash.Proof.node q95 (Cash.Proof.leaf ⟨0, 50, 0⟩ q83))
                     have q102 := @Cash.Proof.mulR _ q2 _ _ _ _ _ _ (@Cash.Proof.mulL _ q2 _ _ _ _ _ _ q97 q98 q100) (@Cash.Proof.mulL _ q2 _ _ _ _ _ _ q91 q93 q96) q101
                     have q104 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                     have q105 := @Cash.Proof.normNeg _ q2 _ _ _ (@Cash.Proof.normNat ℝ q2 2) q104
                     have q106 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q27) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                     have q107 := @Cash.Proof.normSub _ q2 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q105 q106
                     have q108 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q83) rfl
                     have q109 := @Cash.Proof.preR _ q2 (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q83)
                     have q110 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q109 rfl
                     have q111 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨0, 2, 0⟩ q83) (Cash.Proof.leaf ⟨1, 0, 0⟩ q94)
                     have q112 := @Cash.Proof.normMul _ q2 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (s.val i)) q107 (@Cash.Proof.mulR _ q2 _ _ _ _ _ _ q108 q110 q111)
                     have q113 := @Cash.Proof.cLeaf ℝ q2 q94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q114 := @Cash.Proof.cLeaf ℝ q2 q83 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                     let q115 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q94
                     have q116 := @Cash.Proof.both ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q94) (Cash.Proof.leaf ⟨0, 2, 0⟩ q83) q115 (Cash.Proof.leaf ⟨2, 0, 0⟩ q83) Cash.Proof.z Cash.Proof.z Cash.Proof.z q113 q114
                       (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                     have q117 := @Cash.Proof.ajs ℝ q2 q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                     have q118 := @Cash.Proof.normAdd _ q2 _ _ _ _ _ (Eq.trans q30 q31) (@Cash.Proof.normOne ℝ q2) q117
                     have q119 := @Cash.Proof.aj ℝ q2 q10 (Cash.Proof.leaf ⟨2, 0, 0⟩ q83)
                     let q120 := Cash.Proof.node q10 (Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q83)
                     have q121 := @Cash.Proof.right1 _ q2 _ _ _ _ _ q119 (@Cash.Proof.aj ℝ q2 q115 q120)
                     have q122 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q115 q120)
                     have q123 := @Cash.Proof.normSub _ q2 _ _ _ _ _ q118 (@Cash.Proof.normNeg _ q2 _ _ _ q112 q116) (@Cash.Proof.left1 _ q2 _ _ _ _ _ q121 q122)
                     have q124 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q123 (And.right (hf i))
                     have q125 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨49, 0, 0⟩) (⟨0, 49, 0⟩) (@Cash.Proof.epsR ℝ q2 q94) (@Eq.refl Bool true)
                     have q126 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨49, 0, 0⟩) (⟨49, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q9) rfl
                     have q127 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨2, 0, 0⟩) (⟨49, 0, 0⟩) (⟨98, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q83) rfl
                     let q128 := Cash.Proof.leaf { p := nat_lit 49, n := nat_lit 0, d := nat_lit 0 } q9
                     have q129 := @Cash.Proof.aj ℝ q2 q128 (Cash.Proof.leaf ⟨98, 0, 0⟩ q83)
                     let q130 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 49, d := nat_lit 0 } q94
                     let q131 := Cash.Proof.node q128 (Cash.Proof.leaf { p := nat_lit 98, n := nat_lit 0, d := nat_lit 0 } q83)
                     have q132 := @Cash.Proof.mulL _ q2 _ _ _ _ _ _ q125 (@Cash.Proof.mulL _ q2 _ _ _ _ _ _ q126 q127 q129) (@Cash.Proof.aj ℝ q2 q130 q131)
                     have q133 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨49, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q130 q131)
                     have q134 := @Cash.Proof.hmul _ q2 _ _ _ _ _ q124 (@Cash.Proof.hpos ℝ q2 (⟨49, 0, 0⟩) rfl) (@Cash.Proof.mulL _ q2 _ _ _ _ _ _ q13 q132 q133)
                     have q135 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨49, 0, 0⟩) (⟨50, 0, 0⟩) rfl
                     have q136 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨50, 0, 0⟩ Cash.Proof.eps) q99
                     have q137 := @Cash.Proof.aLeaf ℝ q2 q94 (⟨25, 0, 0⟩) (⟨0, 49, 0⟩) (⟨0, 24, 0⟩) rfl
                     have q138 := @Cash.Proof.aLeaf ℝ q2 q83 (⟨0, 50, 0⟩) (⟨98, 0, 0⟩) (⟨48, 0, 0⟩) rfl
                     let q139 := Cash.Proof.leaf { p := nat_lit 48, n := nat_lit 0, d := nat_lit 0 } q83
                     have q140 := @Cash.Proof.right1 _ q2 _ _ _ _ _ q138 (@Cash.Proof.aj ℝ q2 q128 q139)
                     let q141 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 24, d := nat_lit 0 } q94
                     let q142 := Cash.Proof.node q128 q139
                     have q143 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q137 q140 (@Cash.Proof.aj ℝ q2 q141 q142)
                     have q144 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨50, 0, 0⟩ Cash.Proof.eps) q99) (Cash.Proof.node q141 q142)
                     have q145 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ (@Cash.Proof.left0 _ q2 _ _ _ _ _ q135 q136) q143 q144
                     have q147 := @Cash.Proof.cLeaf ℝ q2 q27 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                     have q148 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨50, 0, 0⟩ Cash.Proof.eps)
                     have q149 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨50, 0, 0⟩ Cash.Proof.eps) q50
                     have q150 := @Cash.Proof.right0 ℝ q2 q49 q50 (Cash.Proof.node (Cash.Proof.leaf ⟨50, 0, 0⟩ Cash.Proof.eps) q99) (Cash.Proof.leaf ⟨50, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
                       ⟨50, 0, 0⟩ Cash.Proof.eps) q50) (@Cash.Proof.left1 _ q2 _ _ _ _ _ q147 q148) q149
                     have q151 := @Cash.Proof.aLeaf ℝ q2 q9 (⟨49, 0, 0⟩) (⟨0, 50, 0⟩) (⟨0, 1, 0⟩) rfl
                     let q152 := Cash.Proof.node q40 q139
                     have q153 := @Cash.Proof.left0 ℝ q2 q128 q139 (Cash.Proof.leaf ⟨0, 50, 0⟩ q9) q40 q152 q151 (@Cash.Proof.aj ℝ q2 q40 q139)
                     have q154 := @Cash.Proof.left1 _ q2 _ _ _ _ _ q153 (@Cash.Proof.aj ℝ q2 q141 q152)
                     have q155 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨50, 0, 0⟩ Cash.Proof.eps) q50) (Cash.Proof.node q141 q152)
                     have q156 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q150 q154 q155
                     have q158 := @Cash.Proof.hmul _ q2 _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 49⟩) rfl) q79
                     have q159 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q83)
                     have q160 := @Cash.Proof.hadd _ q2 Cash.Proof.Kind.gt _ _ _ _ q158 q86 (@Cash.Proof.right0 _ q2 _ _ _ _ _ q81 q159)
                     have q161 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q83) rfl
                     have q162 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q109 rfl
                     have q163 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q83) (Cash.Proof.leaf ⟨1, 0, 1⟩ q94)
                     have q165 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 1⟩) (⟨48, 0, 0⟩) (⟨24, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q94) rfl
                     have q166 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨48, 0, 0⟩) (⟨0, 48, 0⟩) (@Cash.Proof.epsR ℝ q2 q83) rfl
                     let q167 := Cash.Proof.leaf { p := nat_lit 24, n := nat_lit 0, d := nat_lit 0 } q94
                     have q168 := @Cash.Proof.aj ℝ q2 q167 (Cash.Proof.leaf ⟨0, 48, 0⟩ q83)
                     have q170 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 50, 0⟩ Cash.Proof.eps) q67) (Cash.Proof.node q167 (Cash.Proof.leaf ⟨0, 48, 0⟩ q83))
                     have q172 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) rfl
                     have q173 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q172 q70 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                     have q174 := @Cash.Proof.cLeaf ℝ q2 q94 (⟨0, 24, 0⟩) (⟨24, 0, 0⟩) rfl
                     have q175 := @Cash.Proof.cLeaf ℝ q2 q83 (⟨48, 0, 0⟩) (⟨0, 48, 0⟩) rfl
                     have q176 := @Cash.Proof.left1 ℝ q2 q40 q139 (Cash.Proof.leaf ⟨0, 48, 0⟩ q83) Cash.Proof.z q40 q175 (@Cash.Proof.azr ℝ q2 q40)
                     have q177 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q174 q176 (@Cash.Proof.azl ℝ q2 q40)
                     have q178 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q173 q177 (@Cash.Proof.azl ℝ q2 q40)
                     have q181 := fun (q1 : @Not (@LE.le ℝ _ (Nat.cast k * 0.01) (Nat.cast (f i) + Nat.cast r))) => have q45 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q44 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                       have q53 := (@Cash.Proof.hmul _ q2 _ _ _ _ _ q45 (@Cash.Proof.hpos ℝ q2 (⟨50, 0, 0⟩) rfl) (@Cash.Proof.mulL _ q2 _ _ _ _ _ _ q51 q46 q52) :);
                       have q59 := (@Cash.Proof.hadd _ q2 Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q18 q53 q58 :); have q75 := (@Cash.Proof.hadd _ q2 Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q59 q69 q74 :);
                       have q103 := (@Cash.Proof.hmul _ q2 Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q75 q90 q102 :); have q146 := (@Cash.Proof.hadd _ q2 Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q103 q134 q145 :);
                       have q157 := (@Cash.Proof.hadd _ q2 Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q146 q53 q156 :); have q164 := (@Cash.Proof.hmul _ q2 Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q160 q75
                       (@Cash.Proof.mulR _ q2 _ _ _ _ _ _ q161 q162 q163) :); have q169 := (@Cash.Proof.hmul _ q2 Cash.Proof.Kind.gt _ _ _ _ q164 (@Cash.Proof.hpos ℝ q2 (⟨48, 0, 0⟩) rfl)
                       (@Cash.Proof.mulL _ q2 _ _ _ _ _ _ q165 q166 q168) :); have q171 := (@Cash.Proof.hadd _ q2 Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q69 q169 q170 :);
                       have q179 := (@Cash.Proof.hadd _ q2 Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q157 q171 q178 :); have q180 := (@Cash.Proof.hadd _ q2 _ Cash.Proof.Kind.gt _ _ _ q12 q179 q38 :); (@Cash.Proof.hfalse _ q2 q180 :)
                     exact Classical.byContradiction q181)
    have nj : k * (0.01 : ℝ) ≤ n j := by
      simp [n,Ne.symm hij]; (set_option backward.isDefEq.respectTransparency false in
                             let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                             have q3 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨49, 0, 0⟩) (⟨49, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                             have q4 := @Cash.Proof.hmul _ q2 _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨49, 0, 0⟩) rfl) q3
                             have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                             have q6 := @Cash.Proof.normPowOne _ q2 _ _ (@Cash.Proof.normNat ℝ q2 10)
                             have q7 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                             have q8 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                             have q9 := @Cash.Proof.invConst _ q2 _ _ _ (@Cash.Proof.powDouble _ q2 _ _ _ _ q6 q7) q8
                             have q10 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                             have q11 := @Cash.Proof.normMul _ q2 _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 1) q9 q10
                             have q12 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (Nat.cast 1) (10 ^ 2)) q11
                             let q13 : ℝ := Cash.Proof.pre (Nat.cast k) (nat_lit 1) Cash.Proof.eps
                             have q14 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) (@Cash.Proof.epsR ℝ q2 q13) rfl
                             have q15 := @Cash.Proof.normMul _ q2 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) (Eq.trans (@Cash.Rules.decimalNeg ℝ q2 1 2) q12) q14
                             have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                             have q17 := Cash.Rules.realNFloor (s.val j * (Nat.cast k - 2))
                             let q18 := ⌊s.val j * (Nat.cast k - 2)⌋
                             let q19 : ℝ := Int.cast q18
                             let q20 := max q19 0
                             have q21 := Eq.trans (@Cash.Rules.castIntToNat ℝ q2 q18) (@Cash.Proof.normAtom ℝ q2 q20)
                             let q22 := Cash.Proof.pre q20 (nat_lit 1) Cash.Proof.eps
                             let q23 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q22
                             have q24 := @Cash.Proof.ajs ℝ q2 q23 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                             have q25 := @Cash.Proof.normAdd _ q2 _ _ _ _ _ (Eq.trans q17 q21) (@Cash.Proof.normOne ℝ q2) q24
                             have q26 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q27 := @Cash.Proof.cLeaf ℝ q2 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             let q28 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q22
                             have q29 := @Cash.Proof.both ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q23 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q28 Cash.Proof.z Cash.Proof.z Cash.Proof.z q26 q27 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                             have q30 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 99⟩ q13) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                             have q31 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 99⟩ q13)) q28
                             have q32 := @Cash.Proof.normSub _ q2 _ _ _ _ _ q15 (@Cash.Proof.normNeg _ q2 _ _ _ q25 q29) (@Cash.Proof.right0 _ q2 _ _ _ _ _ q30 q31)
                             have q34 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) (@Cash.Proof.epsR ℝ q2 q22) (@Eq.refl Bool true)
                             have q35 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                             have q36 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 99⟩) (⟨50, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q2 q13) rfl
                             let q37 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q13
                             have q38 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 50, 0⟩ Cash.Proof.eps) q37
                             let q39 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 50, d := nat_lit 0 } q22
                             have q40 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 50, 0⟩ Cash.Proof.eps) q37) q39
                             have q41 := @Cash.Proof.mulL _ q2 _ _ _ _ _ _ (@Cash.Proof.mulL _ q2 _ _ _ _ _ _ q35 q36 q38) q34 q40
                             have q43 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨49, 0, 0⟩) (⟨0, 50, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q44 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q37
                             let q45 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } Cash.Proof.eps) q37
                             have q46 := @Cash.Proof.right0 _ q2 _ _ _ _ _ (@Cash.Proof.right0 _ q2 _ _ _ _ _ q43 q44) (@Cash.Proof.aj ℝ q2 q45 q39)
                             have q48 := @Cash.Proof.normNeg _ q2 _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                             have q49 := @Cash.Proof.normSub ℝ q2 q20 0 q23 Cash.Proof.z q23 (@Cash.Proof.normAtom ℝ q2 q20) q48 (@Cash.Proof.azr ℝ q2 q23)
                             have q50 := @And.right (q19 ≤ q20) (0 ≤ q20 ∧ (q20 = q19 ∨ q20 = 0)) (@Cash.Rules.max_rule ℝ q2 q19 0)
                             have q51 := @Cash.Proof.certify ℝ q2 Cash.Proof.Kind.ge 0 q20 q23 q49 (And.left q50)
                             have q52 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (⟨50, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q22) rfl
                             have q53 := @Cash.Proof.hmul ℝ q2 Cash.Proof.Kind.ge Cash.Proof.Kind.gt q23 (Cash.Proof.leaf ⟨50, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50, 0, 0⟩ q22) q51 (@Cash.Proof.hpos ℝ q2 (⟨50, 0, 0⟩) rfl) q52
                             have q54 := @Cash.Proof.cLeaf ℝ q2 q22 (⟨0, 50, 0⟩) (⟨50, 0, 0⟩) rfl
                             have q55 := @Cash.Proof.left1 ℝ q2 q45 q39 (Cash.Proof.leaf ⟨50, 0, 0⟩ q22) Cash.Proof.z q45 q54 (@Cash.Proof.azr ℝ q2 q45)
                             have q57 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 48)
                             have q58 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨50, 0, 0⟩) (⟨1, 0, 49⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                             have q59 := @Cash.Proof.invConst _ q2 _ _ _ (@Cash.Proof.normNat ℝ q2 50) q58
                             have q60 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 49⟩) (⟨1, 0, 49⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                             have q61 := @Cash.Proof.normMul _ q2 _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q59 q60
                             have q62 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 49⟩) (⟨0, 1, 49⟩) rfl
                             have q63 := @Cash.Proof.normNeg _ q2 _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 1 50) q61) q62
                             let q64 := Cash.Proof.pre (s.val j) (nat_lit 1) Cash.Proof.eps
                             have q65 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q64) (Cash.Proof.leaf ⟨0, 1, 49⟩ Cash.Proof.eps)
                             have q66 := @Cash.Proof.normSub _ q2 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (s.val j)) q63 q65
                             have q67 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q66 hj
                             have q68 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 49⟩) (⟨50, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                             have q69 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (⟨50, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q64) rfl
                             have q70 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50, 0, 0⟩ q64)
                             have q71 := @Cash.Proof.hmul _ q2 _ _ _ _ _ q67 (@Cash.Proof.hpos ℝ q2 (⟨50, 0, 0⟩) rfl) (@Cash.Proof.mulL _ q2 _ _ _ _ _ _ q68 q69 q70)
                             have q72 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q2 q13) rfl
                             have q73 := @Cash.Proof.preL _ q2 (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q64)
                             have q74 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 1⟩) (⟨50, 0, 0⟩) (⟨25, 0, 0⟩) q73 rfl
                             let q75 := Cash.Proof.pre (Nat.cast k) (nat_lit 1) q64
                             let q76 := Cash.Proof.leaf { p := nat_lit 25, n := nat_lit 0, d := nat_lit 0 } q75
                             have q77 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨0, 1, 1⟩ q13) q76
                             have q78 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                             have q79 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) (@Cash.Proof.epsL ℝ q2 q64) rfl
                             have q80 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 50, 0⟩ q64)
                             have q81 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 50, 0⟩ q64)) (Cash.Proof.node q76 (Cash.Proof.leaf ⟨0, 1, 1⟩ q13))
                             have q82 := @Cash.Proof.mulL _ q2 _ _ _ _ _ _ (@Cash.Proof.mulR _ q2 _ _ _ _ _ _ q78 q79 q80) (@Cash.Proof.mulR _ q2 _ _ _ _ _ _ q72 q74 q77) q81
                             have q84 := @Cash.Proof.hmul _ q2 _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 49⟩) rfl) q60
                             have q85 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q64)
                             have q86 := @Cash.Proof.hadd _ q2 Cash.Proof.Kind.gt _ _ _ _ q84 q67 (@Cash.Proof.right0 _ q2 _ _ _ _ _ q62 q85)
                             have q87 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q64) rfl
                             have q88 := @Cash.Proof.preR _ q2 (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q64)
                             have q89 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q88 rfl
                             have q90 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q64) (Cash.Proof.leaf ⟨1, 0, 1⟩ q75)
                             have q92 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨48, 0, 0⟩) (⟨0, 48, 0⟩) (@Cash.Proof.epsR ℝ q2 q64) rfl
                             have q93 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 1⟩) (⟨48, 0, 0⟩) (⟨24, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q75) (@Eq.refl Bool true)
                             have q94 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 48, 0⟩ q64) (Cash.Proof.leaf ⟨24, 0, 0⟩ q75)
                             have q96 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                             have q97 := @Cash.Proof.normNeg _ q2 _ _ _ (@Cash.Proof.normNat ℝ q2 2) q96
                             have q98 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                             have q99 := @Cash.Proof.normSub _ q2 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q97 q98
                             have q100 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q64) rfl
                             have q101 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q88 rfl
                             have q102 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 2, 0⟩ q64) (Cash.Proof.leaf ⟨1, 0, 0⟩ q75)
                             have q103 := @Cash.Proof.normMul _ q2 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (s.val j)) q99 (@Cash.Proof.mulR _ q2 _ _ _ _ _ _ q100 q101 q102)
                             have q104 := @Cash.Proof.cLeaf ℝ q2 q64 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q105 := @Cash.Proof.cLeaf ℝ q2 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             let q106 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q75
                             have q107 := @Cash.Proof.both ℝ q2 (Cash.Proof.leaf ⟨0, 2, 0⟩ q64) (Cash.Proof.leaf ⟨1, 0, 0⟩ q75) (Cash.Proof.leaf ⟨2, 0, 0⟩ q64) q106 Cash.Proof.z Cash.Proof.z Cash.Proof.z q104 q105
                               (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                             have q108 := @Cash.Proof.normAdd _ q2 _ _ _ _ _ (@Eq.trans ℝ _ _ q23 q17 q21) (@Cash.Proof.normOne ℝ q2) q24
                             have q109 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q64)
                             let q110 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } Cash.Proof.eps) (Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q64)
                             have q111 := @Cash.Proof.right0 _ q2 _ _ _ _ _ q109 (@Cash.Proof.aj ℝ q2 q110 q106)
                             have q112 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q110 q106) q23
                             have q113 := @Cash.Proof.normSub _ q2 _ _ _ _ _ q108 (@Cash.Proof.normNeg _ q2 _ _ _ q103 q107) (@Cash.Proof.left0 _ q2 _ _ _ _ _ q111 q112)
                             have q114 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q113 (And.right (hf j))
                             have q115 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨49, 0, 0⟩) (⟨49, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q22) rfl
                             have q116 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨49, 0, 0⟩) (⟨0, 49, 0⟩) (@Cash.Proof.epsR ℝ q2 q75) rfl
                             have q117 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨2, 0, 0⟩) (⟨49, 0, 0⟩) (⟨98, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q64) rfl
                             let q118 := Cash.Proof.leaf { p := nat_lit 98, n := nat_lit 0, d := nat_lit 0 } q64
                             have q119 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨49, 0, 0⟩ Cash.Proof.eps) q118
                             let q120 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 49, n := nat_lit 0, d := nat_lit 0 } Cash.Proof.eps) q118
                             let q121 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 49, d := nat_lit 0 } q75
                             have q122 := @Cash.Proof.mulL _ q2 _ _ _ _ _ _ (@Cash.Proof.mulL _ q2 _ _ _ _ _ _ q3 q117 q119) q116 (@Cash.Proof.aj ℝ q2 q120 q121)
                             have q123 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q120 q121) (Cash.Proof.leaf ⟨49, 0, 0⟩ q22)
                             have q124 := @Cash.Proof.hmul _ q2 _ _ _ _ _ q114 (@Cash.Proof.hpos ℝ q2 (⟨49, 0, 0⟩) rfl) (@Cash.Proof.mulL _ q2 _ _ _ _ _ _ q122 q115 q123)
                             have q125 := @Cash.Proof.aLeaf ℝ q2 q22 (⟨49, 0, 0⟩) (⟨0, 50, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q126 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q118
                             let q127 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } Cash.Proof.eps) q118
                             have q128 := @Cash.Proof.left0 ℝ q2 (Cash.Proof.leaf ⟨49, 0, 0⟩ Cash.Proof.eps) q118 (Cash.Proof.leaf ⟨0, 50, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q127 q43 q126
                             let q129 := Cash.Proof.node q121 q37
                             have q130 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q128 (@Cash.Proof.aj ℝ q2 q121 q37) (@Cash.Proof.aj ℝ q2 q127 q129)
                             have q131 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q127 q129) q28
                             have q132 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q130 q125 q131
                             have q134 := @Cash.Proof.aLeaf ℝ q2 q64 (⟨0, 48, 0⟩) (⟨98, 0, 0⟩) (⟨50, 0, 0⟩) rfl
                             have q135 := @Cash.Proof.aLeaf ℝ q2 q75 (⟨24, 0, 0⟩) (⟨0, 49, 0⟩) (⟨0, 25, 0⟩) rfl
                             let q136 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 25, d := nat_lit 0 } q75
                             have q137 := @Cash.Proof.right0 _ q2 _ _ _ _ _ q135 (@Cash.Proof.aj ℝ q2 q136 q37)
                             let q138 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } Cash.Proof.eps) (Cash.Proof.leaf { p := nat_lit 50, n := nat_lit 0, d := nat_lit 0 } q64)
                             let q139 := Cash.Proof.node q136 q37
                             have q140 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ (@Cash.Proof.right1 _ q2 _ _ _ _ _ q134 q70) q137 (@Cash.Proof.aj ℝ q2 q138 q139)
                             let q141 := Cash.Proof.node q138 q139
                             have q142 := @Cash.Proof.right0 _ q2 _ _ _ _ _ q140 (@Cash.Proof.aj ℝ q2 q141 q28)
                             have q144 := @Cash.Proof.cLeaf ℝ q2 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q145 := @Cash.Proof.left1 ℝ q2 q141 q28 q23 Cash.Proof.z q141 q144 (@Cash.Proof.azr ℝ q2 q141)
                             have q147 := @Cash.Proof.cLeaf ℝ q2 q75 (⟨25, 0, 0⟩) (⟨0, 25, 0⟩) rfl
                             have q148 := @Cash.Proof.cLeaf ℝ q2 q13 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                             have q149 := @Cash.Proof.both ℝ q2 q76 (Cash.Proof.leaf ⟨0, 1, 1⟩ q13) q136 q37 Cash.Proof.z Cash.Proof.z Cash.Proof.z q147 q148 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                             have q150 := @Cash.Proof.cLeaf ℝ q2 q64 (⟨0, 50, 0⟩) (⟨50, 0, 0⟩) rfl
                             have q151 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q26 q150 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                             have q152 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q151 q149 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                             have q154 := fun (q1 : @Not (@LE.le ℝ _ (Nat.cast k * 0.01) (Nat.cast (f j) + 1))) => have q33 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q32 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                               have q42 := (@Cash.Proof.hmul _ q2 _ _ _ _ _ q33 (@Cash.Proof.hpos ℝ q2 (⟨50, 0, 0⟩) rfl) q41 :); have q47 := (@Cash.Proof.hadd _ q2 Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q4 q42 q46 :);
                               have q56 := (@Cash.Proof.hadd _ q2 Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q47 q53 q55 :); have q83 := (@Cash.Proof.hmul _ q2 Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q56 q71 q82 :);
                               have q91 := (@Cash.Proof.hmul _ q2 Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q86 q56 (@Cash.Proof.mulR _ q2 _ _ _ _ _ _ q87 q89 q90) :); have q95 := (@Cash.Proof.hmul _ q2 Cash.Proof.Kind.gt _ _ _ _ q91
                               (@Cash.Proof.hpos ℝ q2 (⟨48, 0, 0⟩) rfl) (@Cash.Proof.mulL _ q2 _ _ _ _ _ _ q92 q93 q94) :); have q133 := (@Cash.Proof.hadd _ q2 Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q124 q42 q132 :);
                               have q143 := (@Cash.Proof.hadd _ q2 Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q95 q133 q142 :); have q146 := (@Cash.Proof.hadd ℝ q2 Cash.Proof.Kind.gt Cash.Proof.Kind.ge
                               (Cash.Proof.node q141 q28) q23 q141 q143 q51 q145 :); have q153 := (@Cash.Proof.hadd _ q2 Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q83 q146 q152 :); (@Cash.Proof.hfalse _ q2 q153 :)
                             exact Classical.byContradiction q154)
    intro l
    by_cases h : l = i
    · rw [h]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
       let q3 := if j = i then r else 0
       let q4 := if j = j then 1 else 0
       have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q6 : ℝ := Nat.cast k - 2
       let q7 := ⌊s.val j * q6⌋
       let q8 : ℝ := max (Int.cast q7) 0
       have q9 := Eq.trans (@Cash.Rules.castIntToNat ℝ q2 q7) (@Cash.Proof.normAtom ℝ q2 q8)
       have q10 := Eq.trans (Cash.Rules.realNFloor (s.val j * q6)) q9
       let q11 := Cash.Proof.pre q8 (nat_lit 1) Cash.Proof.eps
       let q12 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q11
       let q13 : ℝ := Cash.Proof.pre (Nat.cast q3) (nat_lit 1) Cash.Proof.eps
       let q14 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q13
       have q15 := @Cash.Proof.normAdd _ q2 _ _ _ _ _ q10 (@Cash.Proof.normAtom ℝ q2 (Nat.cast q3)) (@Cash.Proof.ajs ℝ q2 q12 q14)
       have q16 := Eq.trans (@Cash.Rules.castNatAdd ℝ q2 (f j) q3) q15
       let q17 : ℝ := Cash.Proof.pre (Nat.cast q4) (nat_lit 1) Cash.Proof.eps
       let q18 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q17
       have q19 := @Cash.Proof.aj ℝ q2 q14 (Cash.Proof.node q18 q12)
       have q20 := @Cash.Proof.left1 _ q2 _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q12 q18) q19
       have q21 := @Cash.Proof.normAdd _ q2 _ _ _ _ _ q16 (@Cash.Proof.normAtom ℝ q2 (Nat.cast q4)) q20
       have q22 := Eq.trans (@Cash.Rules.castNatAdd ℝ q2 (f j + q3) q4) q21
       have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
       have q24 := @Cash.Proof.normPowOne _ q2 _ _ (@Cash.Proof.normNat ℝ q2 10)
       have q25 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
       have q26 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
       have q27 := @Cash.Proof.invConst _ q2 _ _ _ (@Cash.Proof.powDouble _ q2 _ _ _ _ q24 q25) q26
       have q28 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
       have q29 := @Cash.Proof.normMul _ q2 _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 1) q27 q28
       have q30 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (Nat.cast 1) (10 ^ 2)) q29
       let q31 : ℝ := Cash.Proof.pre (Nat.cast k) (nat_lit 1) Cash.Proof.eps
       have q32 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) (@Cash.Proof.epsR ℝ q2 q31) rfl
       have q33 := @Cash.Proof.normMul _ q2 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) (Eq.trans (@Cash.Rules.decimalNeg ℝ q2 1 2) q30) q32
       have q34 := @Cash.Proof.cLeaf ℝ q2 q31 (⟨1, 0, 99⟩) (⟨0, 1, 99⟩) rfl
       have q35 := @Cash.Proof.ajs ℝ q2 q12 (Cash.Proof.leaf ⟨0, 1, 99⟩ q31)
       let q36 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 99 } q31) q12
       have q37 := @Cash.Proof.left1 _ q2 _ _ _ _ _ q35 (@Cash.Proof.aj ℝ q2 q18 q36)
       let q38 := Cash.Proof.node q18 q36
       have q39 := @Cash.Proof.left1 _ q2 _ _ _ _ _ q37 (@Cash.Proof.aj ℝ q2 q14 q38)
       have q40 := @Cash.Proof.normSub _ q2 _ _ _ _ _ q22 (@Cash.Proof.normNeg _ q2 _ _ _ q33 q34) q39
       have q41 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q40 nj
       have q42 := @Cash.Proof.sendCmp ℝ q2 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.eq (Trio.total n) k e
       have q43 := @Cash.Proof.normAtom ℝ q2 (Nat.cast (Trio.total n))
       let q44 : ℝ := Cash.Proof.pre (Nat.cast (Trio.total n)) (nat_lit 1) Cash.Proof.eps
       have q45 := @Cash.Proof.cLeaf ℝ q2 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q46 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q44
       have q47 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) q46
       have q48 := @Cash.Proof.normSub _ q2 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) (@Cash.Proof.normNeg _ q2 _ _ _ q43 q45) q47
       let q49 := if i = i then r else 0
       let q50 := if i = j then 1 else 0
       let q51 := ⌊s.val i * q6⌋
       let q52 : ℝ := max (Int.cast q51) 0
       have q53 := Eq.trans (@Cash.Rules.castIntToNat ℝ q2 q51) (@Cash.Proof.normAtom ℝ q2 q52)
       have q54 := Eq.trans (Cash.Rules.realNFloor (s.val i * q6)) q53
       let q55 := Cash.Proof.pre q52 (nat_lit 1) Cash.Proof.eps
       let q56 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q55
       let q57 : ℝ := Cash.Proof.pre (Nat.cast q49) (nat_lit 1) Cash.Proof.eps
       let q58 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q57
       have q59 := @Cash.Proof.normAdd _ q2 _ _ _ _ _ q54 (@Cash.Proof.normAtom ℝ q2 (Nat.cast q49)) (@Cash.Proof.ajs ℝ q2 q56 q58)
       have q60 := Eq.trans (@Cash.Rules.castNatAdd ℝ q2 (f i) q49) q59
       let q61 := Cash.Proof.node q58 q56
       let q62 : ℝ := Cash.Proof.pre (Nat.cast q50) (nat_lit 1) Cash.Proof.eps
       let q63 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q62
       have q64 := @Cash.Proof.normAdd _ q2 _ _ _ _ _ q60 (@Cash.Proof.normAtom ℝ q2 (Nat.cast q50)) (@Cash.Proof.aj ℝ q2 q61 q63)
       have q65 := Eq.trans (@Cash.Rules.castNatAdd ℝ q2 (f i + q49) q50) q64
       have q66 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨99, 0, 0⟩) (⟨1, 0, 99⟩) (⟨99, 0, 99⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
       have q67 := @Cash.Proof.normMul _ q2 _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 99) q27 q66
       have q68 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (Nat.cast 99) (10 ^ 2)) q67
       have q69 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨99, 0, 99⟩) (⟨1, 0, 0⟩) (⟨99, 0, 99⟩) (@Cash.Proof.epsL ℝ q2 q31) rfl
       have q70 := @Cash.Proof.normMul _ q2 _ _ _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q2 99 2) q68) (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q69
       have q71 := @Cash.Proof.cLeaf ℝ q2 q31 (⟨99, 0, 99⟩) (⟨0, 99, 99⟩) rfl
       let q72 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 99, d := nat_lit 99 } q31
       have q73 := @Cash.Proof.aj ℝ q2 q61 (Cash.Proof.node q72 q63)
       have q74 := @Cash.Proof.left1 _ q2 _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q63 q72) q73
       have q75 := @Cash.Proof.normSub _ q2 _ _ _ _ _ q65 (@Cash.Proof.normNeg _ q2 _ _ _ q70 q71) q74
       have q77 := @Cash.Proof.aLeaf ℝ q2 q31 (⟨1, 0, 0⟩) (⟨0, 99, 99⟩) (⟨1, 0, 99⟩) rfl
       let q78 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 99 } q31
       let q79 := Cash.Proof.node q78 q63
       have q80 := @Cash.Proof.right0 ℝ q2 q72 q63 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) q78 q79 q77 (@Cash.Proof.aj ℝ q2 q78 q63)
       have q81 := @Cash.Proof.left1 _ q2 _ _ _ _ _ q80 (@Cash.Proof.aj ℝ q2 q46 q79)
       have q82 := @Cash.Proof.aj ℝ q2 q61 (Cash.Proof.node q46 q79)
       have q84 := Eq.trans (@Cash.Rules.castNatAdd ℝ q2 (f i + q49) q50) q64
       have q85 := Eq.trans (@Cash.Rules.castNatAdd ℝ q2 (f j + q3) q4) q21
       let q86 := Cash.Proof.node q14 q56
       have q87 := @Cash.Proof.left1 _ q2 _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q56 q14) (@Cash.Proof.aj ℝ q2 q58 q86)
       let q88 := Cash.Proof.node q63 q12
       have q89 := @Cash.Proof.right1 _ q2 _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q63 q12) (@Cash.Proof.aj ℝ q2 q18 q88)
       have q90 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q58 q86) (Cash.Proof.node q18 q88)
       have q91 := @Cash.Proof.normAdd _ q2 _ _ _ _ _ q84 q85 (@Cash.Proof.both _ q2 _ _ _ _ _ _ _ q87 q89 q90)
       have q92 := Eq.trans (@Cash.Rules.castNatAdd ℝ q2 (n i) (n j)) q91
       have q93 := @Cash.Proof.cLeaf ℝ q2 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q94 := @Cash.Proof.cLeaf ℝ q2 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q95 := @Cash.Proof.cLeaf ℝ q2 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q96 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q13
       let q97 := Cash.Proof.leaf ⟨0, 1, 0⟩ q55
       have q98 := @Cash.Proof.both ℝ q2 q14 q56 q96 q97 Cash.Proof.z Cash.Proof.z Cash.Proof.z q94 q95 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
       have q99 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q93 q98 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
       have q100 := @Cash.Proof.cLeaf ℝ q2 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q101 := @Cash.Proof.cLeaf ℝ q2 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q102 := @Cash.Proof.cLeaf ℝ q2 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q103 := Cash.Proof.leaf ⟨0, 1, 0⟩ q62
       let q104 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q11
       have q105 := @Cash.Proof.both ℝ q2 q63 q12 q103 q104 Cash.Proof.z Cash.Proof.z Cash.Proof.z q101 q102 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
       have q106 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q100 q105 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
       have q107 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q99 q106 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
       let q108 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q17
       let q109 := Cash.Proof.node q108 (Cash.Proof.node q103 q104)
       have q110 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q44) q109
       have q111 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q57) (Cash.Proof.node q96 q97)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q44) q109)
       have q112 := @Cash.Proof.normSub _ q2 _ _ _ _ _ q43 (@Cash.Proof.normNeg _ q2 _ _ _ q92 q107) (@Cash.Proof.right1 _ q2 _ _ _ _ _ q110 q111)
       have q113 := @Cash.Proof.sendCmp ℝ q2 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge (n i + n j) (Trio.total n) (@sides n _ _ hij)
       have q114 := @Cash.Proof.cLeaf ℝ q2 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q115 := @Cash.Proof.right0 ℝ q2 q103 q104 q63 Cash.Proof.z q104 q101 (@Cash.Proof.azl ℝ q2 q104)
       let q116 := Cash.Proof.node q78 q104
       have q117 := @Cash.Proof.left1 ℝ q2 q78 q63 (Cash.Proof.node q103 q104) q104 q116 q115 (@Cash.Proof.aj ℝ q2 q78 q104)
       have q118 := @Cash.Proof.right1 _ q2 _ _ _ _ _ q117 (@Cash.Proof.aj ℝ q2 q108 q116)
       let q119 := Cash.Proof.node q108 q116
       have q120 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q114 q118 (@Cash.Proof.azl ℝ q2 q119)
       have q121 := @Cash.Proof.right1 ℝ q2 q96 q97 q56 Cash.Proof.z q96 q95 (@Cash.Proof.azr ℝ q2 q96)
       have q122 := @Cash.Proof.both ℝ q2 q58 q56 (Cash.Proof.leaf ⟨0, 1, 0⟩ q57) (Cash.Proof.node q96 q97) Cash.Proof.z q96 q96 q93 q121 (@Cash.Proof.azl ℝ q2 q96)
       have q123 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q122 q120 (@Cash.Proof.aj ℝ q2 q96 q119)
       have q125 := @Cash.Proof.cLeaf ℝ q2 q31 (⟨0, 1, 99⟩) (⟨1, 0, 99⟩) rfl
       have q126 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q125 q102 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
       have q127 := @Cash.Proof.both ℝ q2 q18 q36 q108 q116 Cash.Proof.z Cash.Proof.z Cash.Proof.z q100 q126 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
       have q128 := @Cash.Proof.both ℝ q2 q14 q38 q96 q119 Cash.Proof.z Cash.Proof.z Cash.Proof.z q94 q127 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
       have q130 := fun (q1 : @Not (@LE.le ℝ _ (Nat.cast (n i)) (0.99 * Nat.cast k))) => have q76 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q75 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q83 := (@Cash.Proof.hadd _ q2 _ _ _ _ _
         (@Cash.Proof.certify _ q2 _ _ _ _ q48 q42) q76 (@Cash.Proof.right1 _ q2 _ _ _ _ _ q81 q82) :); have q124 := (@Cash.Proof.hadd _ q2 Cash.Proof.Kind.gt _ _ _ _ q83 (@Cash.Proof.certify _ q2 _ _ _ _ q112 q113) q123 :);
         have q129 := (@Cash.Proof.hadd _ q2 _ Cash.Proof.Kind.gt _ _ _ q41 q124 q128 :); (@Cash.Proof.hfalse _ q2 q129 :)
       exact Classical.byContradiction q130)
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q3 := if i = i then r else 0
     let q4 := if i = j then 1 else 0
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q6 : ℝ := Nat.cast k - 2
     let q7 := ⌊s.val i * q6⌋
     let q8 : ℝ := max (Int.cast q7) 0
     have q9 := Eq.trans (@Cash.Rules.castIntToNat ℝ q2 q7) (@Cash.Proof.normAtom ℝ q2 q8)
     have q10 := Eq.trans (Cash.Rules.realNFloor (s.val i * q6)) q9
     let q11 := Cash.Proof.pre q8 (nat_lit 1) Cash.Proof.eps
     let q12 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q11
     let q13 : ℝ := Cash.Proof.pre (Nat.cast q3) (nat_lit 1) Cash.Proof.eps
     let q14 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q13
     have q15 := @Cash.Proof.normAdd _ q2 _ _ _ _ _ q10 (@Cash.Proof.normAtom ℝ q2 (Nat.cast q3)) (@Cash.Proof.ajs ℝ q2 q12 q14)
     have q16 := Eq.trans (@Cash.Rules.castNatAdd ℝ q2 (f i) q3) q15
     let q17 : ℝ := Cash.Proof.pre (Nat.cast q4) (nat_lit 1) Cash.Proof.eps
     let q18 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q17
     have q19 := @Cash.Proof.aj ℝ q2 q14 (Cash.Proof.node q18 q12)
     have q20 := @Cash.Proof.left1 _ q2 _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q12 q18) q19
     have q21 := @Cash.Proof.normAdd _ q2 _ _ _ _ _ q16 (@Cash.Proof.normAtom ℝ q2 (Nat.cast q4)) q20
     have q22 := Eq.trans (@Cash.Rules.castNatAdd ℝ q2 (f i + q3) q4) q21
     have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q24 := @Cash.Proof.normPowOne _ q2 _ _ (@Cash.Proof.normNat ℝ q2 10)
     have q25 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
     have q26 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
     have q27 := @Cash.Proof.invConst _ q2 _ _ _ (@Cash.Proof.powDouble _ q2 _ _ _ _ q24 q25) q26
     have q28 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
     have q29 := @Cash.Proof.normMul _ q2 _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 1) q27 q28
     have q30 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (Nat.cast 1) (10 ^ 2)) q29
     let q31 : ℝ := Cash.Proof.pre (Nat.cast k) (nat_lit 1) Cash.Proof.eps
     have q32 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) (@Cash.Proof.epsR ℝ q2 q31) rfl
     have q33 := @Cash.Proof.normMul _ q2 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) (Eq.trans (@Cash.Rules.decimalNeg ℝ q2 1 2) q30) q32
     have q34 := @Cash.Proof.cLeaf ℝ q2 q31 (⟨1, 0, 99⟩) (⟨0, 1, 99⟩) rfl
     have q35 := @Cash.Proof.ajs ℝ q2 q12 (Cash.Proof.leaf ⟨0, 1, 99⟩ q31)
     let q36 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 99 } q31) q12
     have q37 := @Cash.Proof.left1 _ q2 _ _ _ _ _ q35 (@Cash.Proof.aj ℝ q2 q18 q36)
     let q38 := Cash.Proof.node q18 q36
     have q39 := @Cash.Proof.left1 _ q2 _ _ _ _ _ q37 (@Cash.Proof.aj ℝ q2 q14 q38)
     have q40 := @Cash.Proof.normSub _ q2 _ _ _ _ _ q22 (@Cash.Proof.normNeg _ q2 _ _ _ q33 q34) q39
     have q41 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q40 ni
     have q42 := @Cash.Proof.sendCmp ℝ q2 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.eq (Trio.total n) k e
     have q43 := @Cash.Proof.normAtom ℝ q2 (Nat.cast (Trio.total n))
     let q44 : ℝ := Cash.Proof.pre (Nat.cast (Trio.total n)) (nat_lit 1) Cash.Proof.eps
     have q45 := @Cash.Proof.cLeaf ℝ q2 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q46 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q44
     have q47 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) q46
     have q48 := @Cash.Proof.normSub _ q2 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) (@Cash.Proof.normNeg _ q2 _ _ _ q43 q45) q47
     let q49 := if l = i then r else 0
     let q50 := if l = j then 1 else 0
     let q51 := ⌊s.val l * q6⌋
     let q52 : ℝ := max (Int.cast q51) 0
     have q53 := Eq.trans (@Cash.Rules.castIntToNat ℝ q2 q51) (@Cash.Proof.normAtom ℝ q2 q52)
     have q54 := Eq.trans (Cash.Rules.realNFloor (s.val l * q6)) q53
     let q55 := Cash.Proof.pre q52 (nat_lit 1) Cash.Proof.eps
     let q56 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q55
     let q57 : ℝ := Cash.Proof.pre (Nat.cast q49) (nat_lit 1) Cash.Proof.eps
     let q58 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q57
     have q59 := @Cash.Proof.normAdd _ q2 _ _ _ _ _ q54 (@Cash.Proof.normAtom ℝ q2 (Nat.cast q49)) (@Cash.Proof.ajs ℝ q2 q56 q58)
     have q60 := Eq.trans (@Cash.Rules.castNatAdd ℝ q2 (f l) q49) q59
     let q61 := Cash.Proof.node q58 q56
     let q62 : ℝ := Cash.Proof.pre (Nat.cast q50) (nat_lit 1) Cash.Proof.eps
     let q63 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q62
     have q64 := @Cash.Proof.normAdd _ q2 _ _ _ _ _ q60 (@Cash.Proof.normAtom ℝ q2 (Nat.cast q50)) (@Cash.Proof.aj ℝ q2 q61 q63)
     have q65 := Eq.trans (@Cash.Rules.castNatAdd ℝ q2 (f l + q49) q50) q64
     have q66 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨99, 0, 0⟩) (⟨1, 0, 99⟩) (⟨99, 0, 99⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
     have q67 := @Cash.Proof.normMul _ q2 _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 99) q27 q66
     have q68 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (Nat.cast 99) (10 ^ 2)) q67
     have q69 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨99, 0, 99⟩) (⟨1, 0, 0⟩) (⟨99, 0, 99⟩) (@Cash.Proof.epsL ℝ q2 q31) rfl
     have q70 := @Cash.Proof.normMul _ q2 _ _ _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q2 99 2) q68) (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q69
     have q71 := @Cash.Proof.cLeaf ℝ q2 q31 (⟨99, 0, 99⟩) (⟨0, 99, 99⟩) rfl
     let q72 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 99, d := nat_lit 99 } q31
     have q73 := @Cash.Proof.aj ℝ q2 q61 (Cash.Proof.node q72 q63)
     have q74 := @Cash.Proof.left1 _ q2 _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q63 q72) q73
     have q75 := @Cash.Proof.normSub _ q2 _ _ _ _ _ q65 (@Cash.Proof.normNeg _ q2 _ _ _ q70 q71) q74
     have q77 := @Cash.Proof.aLeaf ℝ q2 q31 (⟨1, 0, 0⟩) (⟨0, 99, 99⟩) (⟨1, 0, 99⟩) rfl
     let q78 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 99 } q31
     let q79 := Cash.Proof.node q78 q63
     have q80 := @Cash.Proof.right0 ℝ q2 q72 q63 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) q78 q79 q77 (@Cash.Proof.aj ℝ q2 q78 q63)
     have q81 := @Cash.Proof.left1 _ q2 _ _ _ _ _ q80 (@Cash.Proof.aj ℝ q2 q46 q79)
     have q82 := @Cash.Proof.aj ℝ q2 q61 (Cash.Proof.node q46 q79)
     have q84 := Eq.trans (@Cash.Rules.castNatAdd ℝ q2 (f l + q49) q50) q64
     have q85 := Eq.trans (@Cash.Rules.castNatAdd ℝ q2 (f i + q3) q4) q21
     let q86 := Cash.Proof.node q14 q56
     have q87 := @Cash.Proof.left1 _ q2 _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q56 q14) (@Cash.Proof.aj ℝ q2 q58 q86)
     let q88 := Cash.Proof.node q63 q12
     have q89 := @Cash.Proof.right1 _ q2 _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q63 q12) (@Cash.Proof.aj ℝ q2 q18 q88)
     have q90 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q58 q86) (Cash.Proof.node q18 q88)
     have q91 := @Cash.Proof.normAdd _ q2 _ _ _ _ _ q84 q85 (@Cash.Proof.both _ q2 _ _ _ _ _ _ _ q87 q89 q90)
     have q92 := Eq.trans (@Cash.Rules.castNatAdd ℝ q2 (n l) (n i)) q91
     have q93 := @Cash.Proof.cLeaf ℝ q2 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q94 := @Cash.Proof.cLeaf ℝ q2 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q95 := @Cash.Proof.cLeaf ℝ q2 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q96 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q13
     let q97 := Cash.Proof.leaf ⟨0, 1, 0⟩ q55
     have q98 := @Cash.Proof.both ℝ q2 q14 q56 q96 q97 Cash.Proof.z Cash.Proof.z Cash.Proof.z q94 q95 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q99 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q93 q98 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q100 := @Cash.Proof.cLeaf ℝ q2 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q101 := @Cash.Proof.cLeaf ℝ q2 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q102 := @Cash.Proof.cLeaf ℝ q2 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q103 := Cash.Proof.leaf ⟨0, 1, 0⟩ q62
     let q104 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q11
     have q105 := @Cash.Proof.both ℝ q2 q63 q12 q103 q104 Cash.Proof.z Cash.Proof.z Cash.Proof.z q101 q102 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q106 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q100 q105 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q107 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q99 q106 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     let q108 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q17
     let q109 := Cash.Proof.node q108 (Cash.Proof.node q103 q104)
     have q110 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q44) q109
     have q111 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q57) (Cash.Proof.node q96 q97)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q44) q109)
     have q112 := @Cash.Proof.normSub _ q2 _ _ _ _ _ q43 (@Cash.Proof.normNeg _ q2 _ _ _ q92 q107) (@Cash.Proof.right1 _ q2 _ _ _ _ _ q110 q111)
     have q113 := @Cash.Proof.sendCmp ℝ q2 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge (n l + n i) (Trio.total n) (@sides n _ _ h)
     have q114 := @Cash.Proof.cLeaf ℝ q2 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q115 := @Cash.Proof.right0 ℝ q2 q103 q104 q63 Cash.Proof.z q104 q101 (@Cash.Proof.azl ℝ q2 q104)
     let q116 := Cash.Proof.node q78 q104
     have q117 := @Cash.Proof.left1 ℝ q2 q78 q63 (Cash.Proof.node q103 q104) q104 q116 q115 (@Cash.Proof.aj ℝ q2 q78 q104)
     have q118 := @Cash.Proof.right1 _ q2 _ _ _ _ _ q117 (@Cash.Proof.aj ℝ q2 q108 q116)
     let q119 := Cash.Proof.node q108 q116
     have q120 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q114 q118 (@Cash.Proof.azl ℝ q2 q119)
     have q121 := @Cash.Proof.right1 ℝ q2 q96 q97 q56 Cash.Proof.z q96 q95 (@Cash.Proof.azr ℝ q2 q96)
     have q122 := @Cash.Proof.both ℝ q2 q58 q56 (Cash.Proof.leaf ⟨0, 1, 0⟩ q57) (Cash.Proof.node q96 q97) Cash.Proof.z q96 q96 q93 q121 (@Cash.Proof.azl ℝ q2 q96)
     have q123 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q122 q120 (@Cash.Proof.aj ℝ q2 q96 q119)
     have q125 := @Cash.Proof.cLeaf ℝ q2 q31 (⟨0, 1, 99⟩) (⟨1, 0, 99⟩) rfl
     have q126 := @Cash.Proof.both _ q2 _ _ _ _ _ _ _ q125 q102 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q127 := @Cash.Proof.both ℝ q2 q18 q36 q108 q116 Cash.Proof.z Cash.Proof.z Cash.Proof.z q100 q126 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q128 := @Cash.Proof.both ℝ q2 q14 q38 q96 q119 Cash.Proof.z Cash.Proof.z Cash.Proof.z q94 q127 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q130 := fun (q1 : @Not (@LE.le ℝ _ (Nat.cast (n l)) (0.99 * Nat.cast k))) => have q76 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q75 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q83 := (@Cash.Proof.hadd _ q2 _ _ _ _ _
       (@Cash.Proof.certify _ q2 _ _ _ _ q48 q42) q76 (@Cash.Proof.right1 _ q2 _ _ _ _ _ q81 q82) :); have q124 := (@Cash.Proof.hadd _ q2 Cash.Proof.Kind.gt _ _ _ _ q83 (@Cash.Proof.certify _ q2 _ _ _ _ q112 q113) q123 :);
       have q129 := (@Cash.Proof.hadd _ q2 _ Cash.Proof.Kind.gt _ _ _ q41 q124 q128 :); (@Cash.Proof.hfalse _ q2 q129 :)
     exact Classical.byContradiction q130)
  · intro l
    have h : f l ≤ n l ∧ n l ≤ f l + 4 := by
      unfold n; split_ifs <;> omega
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := s.val l
     let q3 := Nat.cast (n l) - q2 * Nat.cast k
     let q4 := |q3|
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q8 := |q3|
     let q9 := if l = i then r else 0
     let q10 := if l = j then 1 else 0
     let q11 : ℝ := Nat.cast q9
     have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q13 := ⌊q2 * (Nat.cast k - 2)⌋
     let q14 : ℝ := max (Int.cast q13) 0
     have q15 := Eq.trans (@Cash.Rules.castIntToNat ℝ q7 q13) (@Cash.Proof.normAtom ℝ q7 q14)
     have q16 := Eq.trans (Cash.Rules.realNFloor (q2 * (Nat.cast k - 2))) q15
     let q17 := Cash.Proof.pre q14 1 Cash.Proof.eps
     let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
     let q19 := Cash.Proof.pre q11 1 Cash.Proof.eps
     let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
     have q21 := Cash.Proof.normAdd _ _ _ _ _ q16 (@Cash.Proof.normAtom ℝ q7 q11) (@Cash.Proof.aj ℝ q7 q18 q20)
     have q22 := Eq.trans (@Cash.Rules.castNatAdd ℝ q7 (f l) q9) q21
     have q23 := Cash.Proof.normAdd _ _ _ _ _ q22 (@Cash.Proof.normAtom ℝ q7 (Nat.cast q10)) (@Cash.Proof.left0 ℝ _ q18 q20 _ _ _ (@Cash.Proof.ajs ℝ _ q18 _) (@Cash.Proof.aj ℝ _ _ q20))
     have q24 := Eq.trans (@Cash.Rules.castNatAdd ℝ q7 (f l + q9) q10) q23
     have q25 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)
     have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q25) rfl
     have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) (@Cash.Proof.normAtom ℝ q7 (Nat.cast k)) q26
     let q28 := Cash.Proof.pre q2 1 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)
     have q29 := @Cash.Proof.cLeaf ℝ q7 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q30 := Cash.Proof.normSub _ _ _ _ _ q24 (Cash.Proof.normNeg _ _ _ q27 q29) (@Cash.Proof.left1 ℝ _ _ q20 _ _ _ (@Cash.Proof.ajs ℝ _ q20 _) (@Cash.Proof.aj ℝ _ _ _))
     let q31 := Cash.Proof.pre q4 1 Cash.Proof.eps
     have q32 := @Cash.Proof.cLeaf ℝ q7 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q32
     let q34 := Cash.Proof.leaf ⟨0, 1, 0⟩ q31
     let q35 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
     let q36 := Cash.Proof.node q34 q20
     have q37 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q20 q34) (@Cash.Proof.aj ℝ q7 q35 q36)
     let q38 : ℝ := Cash.Proof.pre (Nat.cast q10) 1 Cash.Proof.eps
     let q39 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q38) q18
     let q40 := Cash.Proof.node q35 q36
     have q41 := Cash.Proof.left1 _ _ _ _ _ q37 (@Cash.Proof.aj ℝ q7 q39 q40)
     have q43 := fun (q6 : q8 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q30 q33 q41) q6
     have q45 := @Cash.Proof.cLeaf ℝ q7 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q46 := @Cash.Proof.cLeaf ℝ q7 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q47 := Cash.Proof.both _ _ _ _ _ _ _ q45 q46 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q48 := @Cash.Proof.cLeaf ℝ q7 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q49 := @Cash.Proof.cLeaf ℝ q7 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q50 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
     have q51 := @Cash.Proof.both ℝ _ q35 q20 (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) q50 Cash.Proof.z Cash.Proof.z Cash.Proof.z q48 q49 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q52 := Cash.Proof.both _ _ _ _ _ _ _ q47 q51 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q53 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q30 q52) q33 (@Cash.Proof.left1 ℝ _ _ _ q34 _ _ (@Cash.Proof.left1 ℝ _ _ q50 q34 _ _ (@Cash.Proof.ajs ℝ _ q50 q34) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q55 := fun (q44 : q8 = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q53 q44
     have q56 := And.right (And.right (@Cash.Rules.abs_rule ℝ q7 q3))
     have q58 := @Subtype.property (Trio ℝ) (fun v => Interior v) s
     have q59 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q7 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) (Interior.nonneg q58 l)
     let q60 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
     have q61 := Cash.Proof.right1 _ _ _ _ _ q46 (@Cash.Proof.azr ℝ q7 q60)
     have q62 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q60
     have q63 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q60) q50
     have q64 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q61 q62) q63
     have q65 := Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.castNatAdd ℝ _ _ _) (@Cash.Proof.normAdd ℝ _ _ _ q18 _ _ q16 (@Cash.Proof.normNat ℝ _ 4) (@Cash.Proof.ajs ℝ _ q18 _))) (@Cash.Proof.normNeg ℝ _ _ _ _
       (@Eq.trans ℝ _ _ _ (@Cash.Rules.castNatAdd ℝ q7 (f l + q9) q10) q23) (@Cash.Proof.both ℝ _ q39 q20 _ q50 _ _ _ q47 q49 (@Cash.Proof.azl ℝ q7 Cash.Proof.z))) q64
     have q66 := @Cash.Proof.sendCmp ℝ q7 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge (n l) (f l + 4) (And.right h)
     have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q19) (@Eq.refl Bool true)
     have q68 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q69 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q38) rfl
     have q70 := Cash.Proof.mulL _ _ _ _ _ _ q68 q69 (@Cash.Proof.aj ℝ _ _ _)
     let q71 := Cash.Proof.leaf ⟨0, 1, 1⟩ q38
     let q72 := Cash.Proof.leaf ⟨0, 1, 1⟩ q19
     have q73 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q71) q72
     have q74 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.certify _ _ _ _ q65 q66) (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q70 q67 q73)
     have q75 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q76 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q7 2) q75
     have q77 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
     have q78 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Nat.cast k)) q76 q77
     let q79 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q79) rfl
     have q81 := Cash.Proof.mulR _ _ _ _ _ _ q80 q26 (@Cash.Proof.aj ℝ _ _ _)
     have q82 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q78 q81
     have q83 := Cash.Proof.normSub _ _ _ _ _ q82 (@Cash.Proof.normNeg ℝ _ _ q18 _ (@Eq.trans ℝ _ _ q18 (Cash.Rules.realNFloor (q2 * (Nat.cast k - 2))) q15) q46) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
       (@Cash.Proof.aj ℝ _ _ _))
     have q84 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q83 (And.left (hf l))
     have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q28) (@Eq.refl Bool true)
     have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q79) rfl
     have q87 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q17) rfl
     have q88 := Cash.Proof.mulL _ _ _ _ _ _ q86 q87 (@Cash.Proof.aj ℝ _ _ _)
     let q89 := Cash.Proof.leaf ⟨0, 1, 0⟩ q79
     have q90 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q89 (Cash.Proof.leaf ⟨0, 1, 1⟩ q17)) (Cash.Proof.leaf ⟨1, 0, 1⟩ q28)
     have q91 := Cash.Proof.hmul _ _ _ _ _ q84 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q88 q85 q90)
     have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q28) rfl
     have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q31) (@Eq.refl Bool true)
     have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q19) rfl
     let q95 := Cash.Proof.leaf ⟨0, 1, 1⟩ q31
     let q96 := Cash.Proof.leaf ⟨1, 0, 1⟩ q19
     have q97 := Cash.Proof.mulL _ _ _ _ _ _ q93 q94 (@Cash.Proof.aj ℝ q7 q95 q96)
     let q98 := Cash.Proof.leaf ⟨0, 1, 1⟩ q28
     let q99 := Cash.Proof.node q95 q96
     have q100 := Cash.Proof.mulL _ _ _ _ _ _ q92 q97 (@Cash.Proof.aj ℝ q7 q98 q99)
     have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q38) rfl
     have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q17) rfl
     have q103 := Cash.Proof.mulL _ _ _ _ _ _ q101 q102 (@Cash.Proof.aj ℝ _ _ _)
     let q104 := Cash.Proof.leaf ⟨1, 0, 1⟩ q38
     let q105 := Cash.Proof.leaf ⟨1, 0, 1⟩ q17
     have q106 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q104 q105) (Cash.Proof.node q98 q99)
     have q108 := @Cash.Proof.cLeaf ℝ q7 q17 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q109 := @Cash.Proof.right1 ℝ _ q104 q105 (Cash.Proof.leaf ⟨0, 1, 1⟩ q17) Cash.Proof.z q104 q108 (@Cash.Proof.azr ℝ q7 q104)
     have q110 := Cash.Proof.left1 _ _ _ _ _ q109 (@Cash.Proof.aj ℝ q7 q89 q104)
     have q111 := @Cash.Proof.cLeaf ℝ q7 q28 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q112 := @Cash.Proof.right0 ℝ _ q98 q99 (Cash.Proof.leaf ⟨1, 0, 1⟩ q28) Cash.Proof.z q99 q111 (@Cash.Proof.azl ℝ q7 q99)
     have q113 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q89 q104) q99
     have q116 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q117 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q7 4) q116
     have q118 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q117 (@Cash.Proof.ajs ℝ _ _ _)
     have q120 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q31) rfl
     have q122 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q31)
     have q125 := @Cash.Proof.cLeaf ℝ q7 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q129 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q130 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q7 10)
     have q131 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q132 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q133 := Cash.Proof.invConst _ _ _ (Cash.Proof.powDouble _ _ _ _ q130 q131) q132
     have q134 := Cash.Proof.mLeaf _ _ _ (⟨95, 0, 0⟩) (⟨1, 0, 99⟩) (⟨19, 0, 19⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q135 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 95) q133 q134
     have q136 := Eq.trans (@Cash.Rules.div_rule ℝ q7 (Nat.cast 95) (10 ^ 2)) q135
     have q137 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨19, 0, 19⟩ Cash.Proof.eps) q89
     have q138 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q7 95 2) q136) (@Cash.Proof.normNeg ℝ _ q2 _ q89 (@Cash.Proof.normAtom ℝ q7 q2) q125) q137
     have q139 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q138 (Interior.upper q58 l)
     have q140 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨11, 0, 19⟩) (⟨11, 0, 19⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q141 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨11, 0, 19⟩) rfl) q140
     have q142 := Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.castNatAdd ℝ q7 (f l + q9) q10) q23) (@Cash.Proof.normNeg ℝ _ _ q18 _ (@Eq.trans ℝ _ _ q18 (Cash.Rules.realNFloor (q2 * (Nat.cast k - 2))) q15) q46)
       (@Cash.Proof.left0 ℝ _ q39 q20 _ _ _ (@Cash.Proof.left1 ℝ _ _ q18 _ _ _ q46 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ q20))
     have q143 := @Cash.Proof.sendCmp ℝ q7 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge (f l) (n l) (And.left h)
     have q144 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.certify _ _ _ _ q142 q143) (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.mulL ℝ _ _ q20 _ q104 q96 _ q101 q94 (@Cash.Proof.aj ℝ _ q104 q96))
     have q145 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q141 q144 (@Cash.Proof.right0 ℝ _ q104 q96 _ _ _ (@Cash.Proof.aj ℝ _ _ q104) (@Cash.Proof.aj ℝ _ _ q96))
     have q146 := @Cash.Proof.ajs ℝ q7 q18 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have q147 := Cash.Proof.normAdd _ _ _ _ _ (@Eq.trans ℝ _ _ q18 (Cash.Rules.realNFloor (q2 * (Nat.cast k - 2))) q15) (@Cash.Proof.normOne ℝ q7) q146
     have q148 := @Cash.Proof.cLeaf ℝ q7 q79 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q149 := Cash.Proof.both _ _ _ _ _ _ _ q148 q29 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q150 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q79)
     let q151 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q79)
     have q152 := Cash.Proof.left0 _ _ _ _ _ q150 (@Cash.Proof.aj ℝ q7 q151 q18)
     have q153 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q151 q18) q35
     have q154 := Cash.Proof.normSub _ _ _ _ _ q147 (Cash.Proof.normNeg _ _ _ q82 q149) (Cash.Proof.right0 _ _ _ _ _ q152 q153)
     have q155 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q154 (And.right (hf l))
     have q156 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q157 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q79) rfl
     have q158 := Cash.Proof.mulL _ _ _ _ _ _ q156 q157 (@Cash.Proof.aj ℝ _ _ _)
     let q159 := Cash.Proof.leaf ⟨1, 0, 0⟩ q79
     let q160 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q159
     have q161 := Cash.Proof.mulL _ _ _ _ _ _ q158 q102 (@Cash.Proof.aj ℝ q7 q160 q105)
     have q162 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q160 q105) q98
     have q163 := Cash.Proof.hmul _ _ _ _ _ q155 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q161 q92 q162)
     have q164 := Cash.Proof.mulL _ _ _ _ _ _ (@Cash.Proof.mulL ℝ _ q60 _ _ q71 _ _ q69 q87 (@Cash.Proof.aj ℝ _ q71 _)) (@Cash.Proof.mulL ℝ _ _ _ _ _ _ _ q85 (@Cash.Proof.mulL ℝ _ q34 q50 _ q95 q72 _ q93 q67 (@Cash.Proof.aj ℝ _ q95 q72))
       (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)
     have q165 := @Cash.Proof.cLeaf ℝ q7 q17 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q166 := @Cash.Proof.right1 ℝ _ q71 (Cash.Proof.leaf ⟨0, 1, 1⟩ q17) q105 Cash.Proof.z q71 q165 (@Cash.Proof.azr ℝ q7 q71)
     have q167 := Cash.Proof.left1 _ _ _ _ _ q166 (@Cash.Proof.aj ℝ q7 q160 q71)
     have q168 := @Cash.Proof.cLeaf ℝ q7 q28 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     let q169 := Cash.Proof.node q95 q72
     have q170 := Cash.Proof.right0 _ _ _ _ _ q168 (@Cash.Proof.azl ℝ q7 q169)
     have q171 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q160 q71) q169
     have q173 := @Cash.Proof.cLeaf ℝ q7 q19 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q174 := @Cash.Proof.right1 ℝ _ q95 q72 q96 Cash.Proof.z q95 q173 (@Cash.Proof.azr ℝ q7 q95)
     have q175 := @Cash.Proof.cLeaf ℝ q7 q38 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q176 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨11, 0, 19⟩) (⟨1, 0, 1⟩) (⟨21, 0, 19⟩) rfl
     have q177 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨21, 0, 19⟩ Cash.Proof.eps) q159
     let q178 := Cash.Proof.node (Cash.Proof.leaf ⟨21, 0, 19⟩ Cash.Proof.eps) q159
     have q179 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q159 (Cash.Proof.leaf ⟨11, 0, 19⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨21, 0, 19⟩ Cash.Proof.eps) q178 q176 q177
     have q180 := Cash.Proof.both _ _ _ _ _ _ _ q179 q175 (@Cash.Proof.azr ℝ q7 q178)
     have q181 := Cash.Proof.both _ _ _ _ _ _ _ q180 q174 (@Cash.Proof.aj ℝ q7 q178 q95)
     have q183 := @Cash.Proof.cLeaf ℝ q7 q31 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q184 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨21, 0, 19⟩) (⟨0, 2, 0⟩) (⟨0, 19, 19⟩) rfl
     have q185 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 19, 19⟩ Cash.Proof.eps) q159
     have q186 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨21, 0, 19⟩ Cash.Proof.eps) q159 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 19, 19⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
       ⟨0, 19, 19⟩ Cash.Proof.eps) q159) q184 q185
     have q187 := @Cash.Proof.azr ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 19, 19⟩ Cash.Proof.eps) q159)
     have q189 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨19, 0, 19⟩) (⟨0, 19, 19⟩) rfl
     have q190 := @Cash.Proof.cLeaf ℝ q7 q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q191 := Cash.Proof.both _ _ _ _ _ _ _ q189 q190 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q195 := fun (q1 : ¬q4 ≤ 4) => have q119 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q118 (Cash.Proof.negLE _ _ _ q1) :); have q123 := (Cash.Proof.hmul _ _ _ _ _ q119 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl)
       (Cash.Proof.mulL _ _ _ _ _ _ q120 q121 q122) :); have q127 := (fun (q57 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q39 q40)) => have q107 := (Cash.Proof.heqMul _ _ _ q57 (Cash.Proof.mulL _ _ _ _ _ _ q103 q100 q106) :);
       have q114 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q91 q107 (Cash.Proof.both _ _ _ _ _ _ _ q110 q112 q113) :); have q115 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q74 q114
       (@Cash.Proof.both ℝ _ _ q72 _ q99 _ q95 _ (@Cash.Proof.both ℝ _ _ q71 q89 q104 _ _ _ (@Cash.Proof.aj ℝ _ _ q89) (@Cash.Proof.cLeaf ℝ _ q38 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.right1 ℝ _ q95 q96 q72 _ q95
       (@Cash.Proof.cLeaf ℝ _ q19 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q95)) (@Cash.Proof.aj ℝ _ _ q95)) :); have q124 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q115 q123
       (@Cash.Proof.both ℝ _ _ q95 _ _ q89 _ q89 (@Cash.Proof.left0 ℝ _ _ q89 _ _ q89 q75 (@Cash.Proof.azl ℝ _ q89)) (@Cash.Proof.cLeaf ℝ _ q31 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q89)) :);
       have q126 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q59 q124 q125 :); (Cash.Proof.hfalse q126 :) :); have q193 := (fun (q128 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.node q60 (Cash.Proof.leaf
       ⟨0, 1, 0⟩ q17)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (Cash.Proof.node q34 q50)))) => have q172 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q163 (Cash.Proof.heqMul _ _ _ q128 q164)
       (Cash.Proof.both _ _ _ _ _ _ _ q167 q170 q171) :); have q182 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q145 q172 q181 :); have q188 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q182 q123
       (Cash.Proof.both _ _ _ _ _ _ _ q186 q183 q187) :); have q192 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q139 q188 q191 :); (Cash.Proof.hfalse q192 :) :); (Or.elim (Or.imp q43 q55 (And.right q56)) q127 q193 :)
     exact Classical.byContradiction q195)
  · intro l
    by_cases a : l = i
    · rw [a]; (set_option backward.isDefEq.respectTransparency false in
               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 48)
               let q3 := s.val i
               let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
               have q5 := Cash.Proof.mLeaf _ _ _ (⟨50, 0, 0⟩) (⟨1, 0, 49⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
               have q6 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 50) q5
               have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 49⟩) (⟨1, 0, 49⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
               have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q6 q7
               have q9 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 49⟩) (⟨0, 1, 49⟩) rfl
               have q10 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 1 50) q8) q9
               have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q10 (@Cash.Proof.ajs ℝ _ _ _)
               have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 hi
               have q13 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 49⟩) (⟨50, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
               let q14 := Cash.Proof.pre q3 1 Cash.Proof.eps
               have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (⟨50, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q14) rfl
               have q16 := Cash.Proof.mulL _ _ _ _ _ _ q13 q15 (@Cash.Proof.aj ℝ _ _ _)
               have q17 := Cash.Proof.hmul _ _ _ _ _ q12 (@Cash.Proof.hpos ℝ q4 (⟨50, 0, 0⟩) rfl) q16
               have q18 := @Cash.Proof.sendCmp ℝ q4 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 2 k hk
               have q19 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
               have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 2) q19
               let q21 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
               let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
               have q23 := @Cash.Proof.ajs ℝ q4 q22 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
               have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast k)) q20 q23
               have q25 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
               have q26 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q22
               have q27 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q24 q18) (Cash.Proof.right0 _ _ _ _ _ q25 q26)
               have q28 := Cash.Proof.mLeaf _ _ _ (⟨50, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 50, 0⟩) (@Cash.Proof.epsR ℝ q4 q14) rfl
               have q29 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q21)
               have q30 := Cash.Proof.mLeaf _ _ _ (⟨50, 0, 0⟩) (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) q29 rfl
               let q31 := Cash.Proof.pre q3 1 q21
               let q32 := Cash.Proof.leaf ⟨50, 0, 0⟩ q31
               have q33 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 50, 0⟩ q14) q32
               have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
               have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q21) rfl
               have q36 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q21)
               have q37 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q21)) (Cash.Proof.node q32 (Cash.Proof.leaf ⟨0, 50, 0⟩ q14))
               have q38 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q34 q35 q36) (Cash.Proof.mulR _ _ _ _ _ _ q28 q30 q33) q37
               have q39 := Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q17 q27 q38
               let q40 := if i = i then r else 0
               let q41 := if i = j then 1 else 0
               have q42 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
               let q43 := ⌊q3 * (Nat.cast k - 2)⌋
               let q44 : ℝ := max (Int.cast q43) 0
               have q45 := Eq.trans (@Cash.Rules.castIntToNat ℝ q4 q43) (@Cash.Proof.normAtom ℝ q4 q44)
               have q46 := Eq.trans (Cash.Rules.realNFloor (q3 * (Nat.cast k - 2))) q45
               let q47 := Cash.Proof.pre q44 1 Cash.Proof.eps
               let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ q47
               let q49 : ℝ := Cash.Proof.pre (Nat.cast q40) 1 Cash.Proof.eps
               let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
               have q51 := Cash.Proof.normAdd _ _ _ _ _ q46 (@Cash.Proof.normAtom ℝ q4 (Nat.cast q40)) (@Cash.Proof.aj ℝ q4 q48 q50)
               have q52 := Eq.trans (@Cash.Rules.castNatAdd ℝ q4 (f i) q40) q51
               have q53 := Cash.Proof.normAdd _ _ _ _ _ q52 (@Cash.Proof.normAtom ℝ q4 (Nat.cast q41)) (@Cash.Proof.left1 ℝ _ q48 q50 _ _ _ (@Cash.Proof.aj ℝ _ q50 _) (@Cash.Proof.aj ℝ _ q48 _))
               have q54 := Eq.trans (@Cash.Rules.castNatAdd ℝ q4 (f i + q40) q41) q53
               have q55 := @Cash.Proof.cLeaf ℝ q4 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q56 := @Cash.Proof.cLeaf ℝ q4 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               let q57 : ℝ := Cash.Proof.pre (Nat.cast q41) 1 Cash.Proof.eps
               have q58 := @Cash.Proof.cLeaf ℝ q4 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q59 := Cash.Proof.both _ _ _ _ _ _ _ q56 q58 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
               have q60 := Cash.Proof.both _ _ _ _ _ _ _ q55 q59 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
               have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast k)) (Cash.Proof.normNeg _ _ _ q54 q60) (@Cash.Proof.right0 ℝ _ _ _ q22 _ _ (@Cash.Proof.ajs ℝ _ q22 _) (@Cash.Proof.aj ℝ _ _ _))
               have q62 := @Cash.Proof.sendCmp ℝ q4 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge (n i) k (n0 i)
               have q63 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ q3 _ _ _ (@Cash.Proof.normNat ℝ q4 50) (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.mLeaf ℝ _ _ q14 q14 _ _ _ (@Cash.Proof.epsL ℝ _ q14) rfl))
                 (@Cash.Proof.normAtom ℝ q4 (Nat.cast k)) q30
               have q64 := @Cash.Proof.cLeaf ℝ q4 q31 (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) rfl
               let q65 := Cash.Proof.leaf ⟨0, 50, 0⟩ q31
               have q66 := @Cash.Proof.normNeg ℝ _ (50 * q3 * Nat.cast k) q32 q65 q63 q64
               have q67 := Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.castNatAdd ℝ q4 (f i + q40) q41) q53) q66 (@Cash.Proof.left1 ℝ _ q48 _ q65 _ _ (@Cash.Proof.ajs ℝ _ _ q65) (@Cash.Proof.aj ℝ _ q48 _))
               have q70 := @Cash.Proof.cLeaf ℝ q4 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
               have q71 := @Cash.Proof.cLeaf ℝ q4 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
               have q72 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q49) (Cash.Proof.leaf ⟨0, 1, 0⟩ q57) q50 (Cash.Proof.leaf ⟨1, 0, 0⟩ q57) Cash.Proof.z Cash.Proof.z Cash.Proof.z q70 q71 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
               let q73 := Cash.Proof.leaf ⟨50, 0, 0⟩ q14
               have q74 := Cash.Proof.right1 _ _ _ _ _ q72 (@Cash.Proof.azr ℝ q4 q73)
               have q75 := Cash.Proof.right1 _ _ _ _ _ q74 (@Cash.Proof.aj ℝ q4 q65 q73)
               have q76 := @Cash.Proof.cLeaf ℝ q4 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
               have q77 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
               have q78 := @Cash.Proof.right1 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q48 (Cash.Proof.leaf ⟨0, 1, 0⟩ q47) Cash.Proof.z (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q76 q77
               have q79 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q22) (Cash.Proof.node q65 q73)
               have q80 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q78 q26) q75 q79
               have q83 := fun (q1 : ¬Nat.cast (n i) ≤ 50 * q3 * Nat.cast k) => have q68 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q67 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q69 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q68 q17
                 (@Cash.Proof.both ℝ _ q48 _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q48 _) (@Cash.Proof.left1 ℝ _ q65 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ q65 _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                 have q81 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.certify _ _ _ _ q61 q62) q69 q80 :); have q82 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q39 q81 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                 (@Cash.Proof.both ℝ _ _ _ _ q22 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q21 _ _ rfl) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.both ℝ _ q32 _ q65 q73 _ _ _ q64
                 (@Cash.Proof.cLeaf ℝ _ q14 _ _ rfl) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q82 :)
               exact Classical.byContradiction q83)
    by_cases b : l = j
    · rw [b]; (set_option backward.isDefEq.respectTransparency false in
               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 48)
               let q3 := s.val j
               let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
               have q5 := Cash.Proof.mLeaf _ _ _ (⟨50, 0, 0⟩) (⟨1, 0, 49⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
               have q6 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 50) q5
               have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 49⟩) (⟨1, 0, 49⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
               have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q6 q7
               have q9 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 49⟩) (⟨0, 1, 49⟩) rfl
               have q10 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 1 50) q8) q9
               have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q10 (@Cash.Proof.ajs ℝ _ _ _)
               have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 hj
               have q13 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 49⟩) (⟨50, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
               let q14 := Cash.Proof.pre q3 1 Cash.Proof.eps
               have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (⟨50, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q14) rfl
               have q16 := Cash.Proof.mulL _ _ _ _ _ _ q13 q15 (@Cash.Proof.aj ℝ _ _ _)
               have q17 := Cash.Proof.hmul _ _ _ _ _ q12 (@Cash.Proof.hpos ℝ q4 (⟨50, 0, 0⟩) rfl) q16
               have q18 := @Cash.Proof.sendCmp ℝ q4 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 2 k hk
               have q19 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
               have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 2) q19
               let q21 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
               let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
               have q23 := @Cash.Proof.ajs ℝ q4 q22 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
               have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast k)) q20 q23
               have q25 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
               have q26 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q22
               have q27 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q24 q18) (Cash.Proof.right0 _ _ _ _ _ q25 q26)
               have q28 := Cash.Proof.mLeaf _ _ _ (⟨50, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 50, 0⟩) (@Cash.Proof.epsR ℝ q4 q14) rfl
               have q29 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q21)
               have q30 := Cash.Proof.mLeaf _ _ _ (⟨50, 0, 0⟩) (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) q29 rfl
               let q31 := Cash.Proof.pre q3 1 q21
               let q32 := Cash.Proof.leaf ⟨50, 0, 0⟩ q31
               have q33 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 50, 0⟩ q14) q32
               have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
               have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q21) rfl
               have q36 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q21)
               have q37 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q21)) (Cash.Proof.node q32 (Cash.Proof.leaf ⟨0, 50, 0⟩ q14))
               have q38 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q34 q35 q36) (Cash.Proof.mulR _ _ _ _ _ _ q28 q30 q33) q37
               have q39 := Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q17 q27 q38
               let q40 := if j = i then r else 0
               let q41 := if j = j then 1 else 0
               have q42 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
               let q43 := ⌊q3 * (Nat.cast k - 2)⌋
               let q44 : ℝ := max (Int.cast q43) 0
               have q45 := Eq.trans (@Cash.Rules.castIntToNat ℝ q4 q43) (@Cash.Proof.normAtom ℝ q4 q44)
               have q46 := Eq.trans (Cash.Rules.realNFloor (q3 * (Nat.cast k - 2))) q45
               let q47 := Cash.Proof.pre q44 1 Cash.Proof.eps
               let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ q47
               let q49 : ℝ := Cash.Proof.pre (Nat.cast q40) 1 Cash.Proof.eps
               let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
               have q51 := Cash.Proof.normAdd _ _ _ _ _ q46 (@Cash.Proof.normAtom ℝ q4 (Nat.cast q40)) (@Cash.Proof.aj ℝ q4 q48 q50)
               have q52 := Eq.trans (@Cash.Rules.castNatAdd ℝ q4 (f j) q40) q51
               have q53 := Cash.Proof.normAdd _ _ _ _ _ q52 (@Cash.Proof.normAtom ℝ q4 (Nat.cast q41)) (@Cash.Proof.left1 ℝ _ q48 q50 _ _ _ (@Cash.Proof.aj ℝ _ q50 _) (@Cash.Proof.aj ℝ _ q48 _))
               have q54 := Eq.trans (@Cash.Rules.castNatAdd ℝ q4 (f j + q40) q41) q53
               have q55 := @Cash.Proof.cLeaf ℝ q4 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q56 := @Cash.Proof.cLeaf ℝ q4 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               let q57 : ℝ := Cash.Proof.pre (Nat.cast q41) 1 Cash.Proof.eps
               have q58 := @Cash.Proof.cLeaf ℝ q4 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q59 := Cash.Proof.both _ _ _ _ _ _ _ q56 q58 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
               have q60 := Cash.Proof.both _ _ _ _ _ _ _ q55 q59 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
               have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast k)) (Cash.Proof.normNeg _ _ _ q54 q60) (@Cash.Proof.right0 ℝ _ _ _ q22 _ _ (@Cash.Proof.ajs ℝ _ q22 _) (@Cash.Proof.aj ℝ _ _ _))
               have q62 := @Cash.Proof.sendCmp ℝ q4 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge (n j) k (n0 j)
               have q63 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ q3 _ _ _ (@Cash.Proof.normNat ℝ q4 50) (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.mLeaf ℝ _ _ q14 q14 _ _ _ (@Cash.Proof.epsL ℝ _ q14) rfl))
                 (@Cash.Proof.normAtom ℝ q4 (Nat.cast k)) q30
               have q64 := @Cash.Proof.cLeaf ℝ q4 q31 (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) rfl
               let q65 := Cash.Proof.leaf ⟨0, 50, 0⟩ q31
               have q66 := @Cash.Proof.normNeg ℝ _ (50 * q3 * Nat.cast k) q32 q65 q63 q64
               have q67 := Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.castNatAdd ℝ q4 (f j + q40) q41) q53) q66 (@Cash.Proof.left1 ℝ _ q48 _ q65 _ _ (@Cash.Proof.ajs ℝ _ _ q65) (@Cash.Proof.aj ℝ _ q48 _))
               have q70 := @Cash.Proof.cLeaf ℝ q4 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
               have q71 := @Cash.Proof.cLeaf ℝ q4 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
               have q72 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q49) (Cash.Proof.leaf ⟨0, 1, 0⟩ q57) q50 (Cash.Proof.leaf ⟨1, 0, 0⟩ q57) Cash.Proof.z Cash.Proof.z Cash.Proof.z q70 q71 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
               let q73 := Cash.Proof.leaf ⟨50, 0, 0⟩ q14
               have q74 := Cash.Proof.right1 _ _ _ _ _ q72 (@Cash.Proof.azr ℝ q4 q73)
               have q75 := Cash.Proof.right1 _ _ _ _ _ q74 (@Cash.Proof.aj ℝ q4 q65 q73)
               have q76 := @Cash.Proof.cLeaf ℝ q4 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
               have q77 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
               have q78 := @Cash.Proof.right1 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q48 (Cash.Proof.leaf ⟨0, 1, 0⟩ q47) Cash.Proof.z (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q76 q77
               have q79 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q22) (Cash.Proof.node q65 q73)
               have q80 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q78 q26) q75 q79
               have q83 := fun (q1 : ¬Nat.cast (n j) ≤ 50 * q3 * Nat.cast k) => have q68 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q67 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q69 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q17 q68
                 (@Cash.Proof.both ℝ _ _ _ q48 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q48) (@Cash.Proof.right1 ℝ _ q65 _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ q65 _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                 have q81 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.certify _ _ _ _ q61 q62) q69 q80 :); have q82 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q39 q81 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                 (@Cash.Proof.both ℝ _ _ _ _ q22 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q21 _ _ rfl) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.both ℝ _ q32 _ q65 q73 _ _ _ q64
                 (@Cash.Proof.cLeaf ℝ _ q14 _ _ rfl) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q82 :)
               exact Classical.byContradiction q83)
    simp [n,a,b]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 48)
     let q3 := s.val l
     let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q6 := ⌊q3 * (Nat.cast k - 2)⌋
     let q7 : ℝ := Int.cast q6
     have q8 := And.left (And.right (@Cash.Rules.max_rule ℝ q4 q7 0))
     have q9 := @Cash.Proof.normNeg _ q4 _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     let q10 := max q7 0
     let q11 := Cash.Proof.pre q10 (nat_lit 1) Cash.Proof.eps
     let q12 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q11
     have q13 := @Cash.Proof.normSub _ q4 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q10) q9 (@Cash.Proof.azr ℝ q4 q12)
     have q14 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ q13 q8
     let q15 := Cash.Proof.pre q3 (nat_lit 1) Cash.Proof.eps
     have q16 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 48⟩) (⟨100, 0, 48⟩) (@Cash.Proof.epsR ℝ q4 q15) rfl
     have q17 := @Subtype.property (Trio ℝ) (fun v => Interior v) s
     have q18 := @Cash.Proof.normNeg _ q4 _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q19 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
     have q20 := @Cash.Proof.normSub _ q4 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q18 q19
     have q21 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ q20 (Interior.nonneg q17 l)
     have q22 := @Cash.Proof.hmul _ q4 _ _ _ _ _ q21 (@Cash.Proof.hpos ℝ q4 (⟨100, 0, 48⟩) rfl) q16
     have q23 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨50, 0, 0⟩) (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q15) rfl
     have q24 := @Cash.Proof.normMul _ q4 _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 50) (@Cash.Proof.normAtom ℝ q4 q3) q23
     have q25 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)
     have q26 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨50, 0, 0⟩) (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (@Cash.Proof.preL _ q4 q3 _ _ _ 1 q25) rfl
     have q27 := @Cash.Proof.normMul _ q4 _ _ _ _ _ q24 (@Cash.Proof.normAtom ℝ q4 (Nat.cast k)) q26
     let q28 := Cash.Proof.pre q3 (nat_lit 1) (Cash.Proof.pre (Nat.cast k) (nat_lit 1) Cash.Proof.eps)
     have q29 := @Cash.Proof.cLeaf ℝ q4 q28 (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) rfl
     have q30 := @Eq.trans ℝ (Nat.cast (Int.toNat q6)) q10 q12 (@Cash.Rules.castIntToNat ℝ q4 q6) (@Cash.Proof.normAtom ℝ q4 q10)
     have q31 := Eq.trans (Cash.Rules.realNFloor (q3 * (Nat.cast k - 2))) q30
     have q32 := @Cash.Proof.aj ℝ q4 q12 (Cash.Proof.leaf ⟨0, 50, 0⟩ q28)
     have q33 := @Cash.Proof.normSub _ q4 _ _ _ _ _ q31 (@Cash.Proof.normNeg _ q4 _ _ _ q27 q29) q32
     have q35 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 48⟩) (⟨1, 0, 48⟩) (@Cash.Proof.epsR ℝ q4 q11) (@Eq.refl Bool true)
     have q36 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 50, 0⟩) (⟨1, 0, 48⟩) (⟨0, 50, 48⟩) (@Cash.Proof.epsR ℝ q4 q28) (@Eq.refl Bool true)
     have q37 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 48⟩ q11) (Cash.Proof.leaf ⟨0, 50, 48⟩ q28)
     have q39 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q40 := @Cash.Proof.normNeg _ q4 _ _ _ (@Cash.Proof.normNat ℝ q4 2) q39
     have q41 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
     have q42 := @Cash.Proof.normSub _ q4 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast k)) q40 q41
     have q43 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q15) rfl
     have q44 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL _ q4 q3 _ _ _ 1 q25) rfl
     let q45 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q28
     have q46 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ q15) q45
     have q47 := @Cash.Proof.normMul _ q4 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q42 (@Cash.Proof.mulR _ q4 _ _ _ _ _ _ q43 q44 q46)
     have q48 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q49 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q11
     have q50 := @Cash.Proof.normNeg ℝ q4 (Nat.cast ⌊q3 * (Nat.cast k - 2)⌋₊) q12 q49 q31 q48
     have q51 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q45 (Cash.Proof.leaf ⟨0, 2, 0⟩ q15)) q49
     have q52 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ q4 _ _ _ _ _ q47 q50 q51) (And.left (hf l))
     have q53 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨50, 0, 48⟩) (⟨0, 50, 48⟩) (@Cash.Proof.epsR ℝ q4 q11) rfl
     have q54 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 48⟩) (⟨50, 0, 48⟩) (@Cash.Proof.epsR ℝ q4 q28) rfl
     have q55 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 2, 0⟩) (⟨50, 0, 48⟩) (⟨0, 100, 48⟩) (@Cash.Proof.epsR ℝ q4 q15) rfl
     let q56 := Cash.Proof.leaf { p := nat_lit 50, n := nat_lit 0, d := nat_lit 48 } q28
     let q57 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 100, d := nat_lit 48 } q15
     have q58 := @Cash.Proof.mulL _ q4 _ _ _ _ _ _ q54 q55 (@Cash.Proof.aj ℝ q4 q56 q57)
     have q59 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 50, 48⟩ q11) (Cash.Proof.node q56 q57)
     have q60 := @Cash.Proof.hmul _ q4 _ _ _ _ _ q52 (@Cash.Proof.hpos ℝ q4 (⟨50, 0, 48⟩) rfl) (@Cash.Proof.mulL _ q4 _ _ _ _ _ _ q53 q58 q59)
     have q61 := @Cash.Proof.aLeaf ℝ q4 q11 (⟨1, 0, 48⟩) (⟨0, 50, 48⟩) (⟨0, 1, 0⟩) rfl
     have q62 := @Cash.Proof.cLeaf ℝ q4 q28 (⟨0, 50, 48⟩) (⟨50, 0, 48⟩) rfl
     have q63 := @Cash.Proof.right0 ℝ q4 q56 q57 (Cash.Proof.leaf ⟨0, 50, 48⟩ q28) Cash.Proof.z q57 q62 (@Cash.Proof.azl ℝ q4 q57)
     have q64 := @Cash.Proof.both _ q4 _ _ _ _ _ _ _ q61 q63 (@Cash.Proof.aj ℝ q4 q49 q57)
     have q66 := @Cash.Proof.cLeaf ℝ q4 q15 (⟨100, 0, 48⟩) (⟨0, 100, 48⟩) rfl
     have q67 := @Cash.Proof.right1 ℝ q4 q49 q57 (Cash.Proof.leaf ⟨100, 0, 48⟩ q15) Cash.Proof.z q49 q66 (@Cash.Proof.azr ℝ q4 q49)
     have q70 := fun (q1 : ¬Nat.cast (f l) ≤ 50 * q3 * Nat.cast k) => have q34 := (@Cash.Proof.certify _ q4 Cash.Proof.Kind.gt _ _ _ q33 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q38 := (@Cash.Proof.hmul _ q4 _ _ _ _ _ q34
       (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 48⟩) rfl) (@Cash.Proof.mulL _ q4 _ _ _ _ _ _ q35 q36 q37) :); have q65 := (@Cash.Proof.hadd _ q4 Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q38 q60 q64 :);
       have q68 := (@Cash.Proof.hadd _ q4 Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q22 q65 q67 :); have q69 := (@Cash.Proof.hadd _ q4 _ Cash.Proof.Kind.gt _ _ _ q14 q68 q48 :); (@Cash.Proof.hfalse _ q4 q69 :)
     exact Classical.byContradiction q70)

/-- Precision for one node's patching step. -/
def precision (t : ℝ) (k : ℕ) := 100 * (t + log k)

/-- Log-frequency window radius. -/
def radius (t : ℝ) (k : ℕ) := exp (-5*t) / k

/-- Allowed log mass centers relative to unit frequency. -/
def Center (k : ℕ) (a : ℝ) := |a - log k| ≤ 2 + 10^5/k

lemma Center.root {k L : ℕ} (hk : 1 ≤ k) (hle : k ≤ L) (h : L ≤ 2*k) :
    Center k (log L) := by
  have : |log L - log k| ≤ 2 := by rw [abs_le]; constructor <;> (first
                                                                 | (set_option backward.isDefEq.respectTransparency false in
                                                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                    let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                    let q5 := Cash.Proof.pre (log (Nat.cast k)) 1 Cash.Proof.eps
                                                                    let q6 := Cash.Proof.pre (log (Nat.cast L)) 1 Cash.Proof.eps
                                                                    have q7 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    let q8 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
                                                                    have q9 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
                                                                    have q11 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have q12 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                                                                    have q13 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q14 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have q15 := Cash.Proof.both _ _ _ _ _ _ _ q13 q14 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                    have q16 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q17 := Cash.Proof.both _ _ _ _ _ _ _ q11 q16 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                    have q18 := @Cash.Proof.sendCmp ℝ q4 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 1 k hk
                                                                    have q19 := Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normNat ℝ _ 1) q13)
                                                                      (@Cash.Proof.ajs ℝ _ _ _)) q18
                                                                    have q20 := Cash.L.negD _ _ 6 q15 (Cash.L.negD _ _ 5 q17 (Cash.L.packD _ _ q19))
                                                                    have q22 := fun (q10 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                                                                      (@Cash.Proof.normAtom ℝ _ _)) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q11 q9) (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q10 q12 q20
                                                                      (@Cash.L.topD ℝ _ _) rfl
                                                                    have q23 := @Cash.L.topD ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps))
                                                                    have q24 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q25 := Cash.Proof.both _ _ _ _ _ _ _ q24 q14 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                    have q26 := @Cash.Proof.sendCmp ℝ q4 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge k L hle
                                                                    have q27 := Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q16)
                                                                      (@Cash.Proof.aj ℝ _ _ _)) q26
                                                                    have q29 := fun (q3 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                                      (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                                                                      (@Cash.Proof.normAtom ℝ _ _)) (Cash.Proof.left0 _ _ _ _ _ q7 q9) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q6 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) _ _ 6 _
                                                                      (Cash.L.refute _ _ q22) q23 (Cash.L.negD _ _ 5 q25 (Cash.L.packD _ _ q27)) q3 rfl
                                                                    have q30 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q31 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have q32 := Cash.Proof.both _ _ _ _ _ _ _ q30 q31 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                    have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                    have q34 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q33 (Cash.L.negD _ _ 1 q13 q12)
                                                                    have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
                                                                    have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                    have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                                    have q38 := Cash.Proof.mulL _ _ _ _ _ _ q36 q37 (@Cash.Proof.aj ℝ _ _ _)
                                                                    let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
                                                                    let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                                                    have q41 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q39) q40
                                                                    have q42 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                    have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 2) q42
                                                                    have q44 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (Nat.cast L))) (@Cash.Proof.normNeg ℝ _ _ _ q39 (@Cash.Proof.normAtom ℝ _ _) q30)
                                                                      (@Cash.Proof.ajs ℝ q4 q40 q39)
                                                                    have q45 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have q46 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q47 := Cash.Proof.both _ _ _ _ _ _ _ q45 q46 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                    have q48 := Cash.Proof.normSub _ _ _ _ _ q43 (Cash.Proof.normNeg _ _ _ q44 q47) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                    have q50 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                    have q51 := Cash.Proof.both _ _ _ _ _ _ _ q50 q30 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                    have q52 := Cash.Proof.both _ _ _ _ _ _ _ q51 q31 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                    have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
                                                                    have q54 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                    have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                                    have q56 := Cash.Proof.mulL _ _ _ _ _ _ q54 q55 (@Cash.Proof.aj ℝ _ _ _)
                                                                    have q57 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q5)) (Cash.Proof.leaf ⟨1, 0, 1⟩ q6)
                                                                    let q60 := Cash.Proof.node q39 q40
                                                                    have q61 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                    have q62 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q39 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) Cash.Proof.z q39 q42 (@Cash.Proof.azl ℝ q4 q39)
                                                                    have q63 := @Cash.Proof.left0 ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q39) q40 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q39 q60 q62
                                                                      (@Cash.Proof.aj ℝ q4 q39 q40)
                                                                    have q64 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q60) 1 Cash.Proof.eps)
                                                                    have q66 := Cash.Proof.left1 _ _ _ _ _ q64 (@Cash.Proof.azr ℝ q4 q65)
                                                                    have q67 := @Cash.L.topD ℝ q4 (Cash.Proof.node q65 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                                    have q69 := fun (q1 : ¬-2 ≤ log (Nat.cast L) - log (Nat.cast k)) => have q49 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q48 (Cash.Proof.negLE _ _ _ q1) :);
                                                                      have q58 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q56 q53 q57) (Cash.L.negD _ _ 1 q52 (Cash.L.packD _ _ q49)) :);
                                                                      have q59 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q38 q35 q41) q58 :);
                                                                      (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q60) (Cash.L.linkNeg _ _ _ q61 q42) q63 q66 5 _ _ _ (Cash.L.negD _ _ _ q32
                                                                         (Cash.L.refute _ _ q29)) q34 q59 q67 (@Eq.refl Bool true) :)
                                                                    exact Classical.byContradiction q69)
                                                                 | (set_option backward.isDefEq.respectTransparency false in
                                                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                    let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                    let q5 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
                                                                    let q6 := Cash.Proof.leaf ⟨2, 0, 0⟩ q5
                                                                    let q7 := Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps
                                                                    let q8 := Cash.Proof.pre (log (Nat.cast L)) 1 Cash.Proof.eps
                                                                    let q9 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                                                    let q10 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q9
                                                                    let q11 : ℝ := Cash.Proof.pre (Nat.cast L) 1 Cash.Proof.eps
                                                                    have q12 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have q13 := Cash.Proof.left0 _ _ _ _ _ q12 (@Cash.Proof.azl ℝ q4 q6)
                                                                    have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                                    let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                                                    have q16 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q14 (@Cash.L.topD ℝ q4 q15)
                                                                    have q18 := Cash.Proof.left0 _ _ _ _ _ q12 (@Cash.Proof.azl ℝ q4 q15)
                                                                    have q20 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have q21 := Cash.Proof.left0 _ _ _ _ _ q20 (@Cash.Proof.azl ℝ q4 q15)
                                                                    have q22 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                                                                    have q23 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q24 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have q25 := Cash.Proof.both _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                    have q26 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q27 := Cash.Proof.both _ _ _ _ _ _ _ q20 q26 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                    have q28 := @Cash.Proof.sendCmp ℝ q4 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 1 k hk
                                                                    have q29 := Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q15 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normNat ℝ _ 1) q23)
                                                                      (@Cash.Proof.ajs ℝ _ q15 _)) q28
                                                                    have q30 := Cash.L.negD _ _ 6 q25 (Cash.L.negD _ _ 5 q27 (Cash.L.packD _ _ q29))
                                                                    have q32 := fun (q19 : Cash.L.D q15 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ q15 _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _))
                                                                      (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q21 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q19 q22 q30 (@Cash.L.topD ℝ _ _) rfl
                                                                    have q33 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q34 := Cash.Proof.both _ _ _ _ _ _ _ q33 q24 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                    have q35 := @Cash.Proof.sendCmp ℝ q4 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge k L hle
                                                                    have q36 := Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ q15 _ (@Cash.Proof.normAtom ℝ _ _) q26)
                                                                      (@Cash.Proof.aj ℝ _ _ _)) q35
                                                                    have q37 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast k)) (@Cash.Proof.normAtom ℝ q4 (log (Nat.cast k)))
                                                                    have q38 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast L)) (@Cash.Proof.normAtom ℝ q4 (log (Nat.cast L)))
                                                                    have q39 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    let q40 := Cash.Proof.pre (log (Nat.cast k)) 1 Cash.Proof.eps
                                                                    let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
                                                                    have q42 := Cash.Proof.left1 _ _ _ _ _ q39 (@Cash.Proof.azr ℝ q4 q41)
                                                                    have q44 := fun (q17 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q37 q38 q18 q42 _ _ 6 _ (Cash.L.refute _ _ q32) q17
                                                                      (Cash.L.negD _ _ 5 q34 (Cash.L.packD _ _ q36)) (@Cash.L.topD ℝ q4 (Cash.Proof.node q41 q9)) (@Eq.refl Bool true)
                                                                    have q45 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                    have q46 := Cash.Proof.both _ _ _ _ _ _ _ q33 q45 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                    have q47 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                    have q48 := Cash.Proof.both _ _ _ _ _ _ _ q12 q47 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                    have q49 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q5) rfl
                                                                    have q50 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 (Nat.cast k)) q49
                                                                    have q51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast L)) q33
                                                                    have q52 := @Cash.Proof.ajs ℝ q4 q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
                                                                    have q53 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.castNatMul ℝ q4 2 k) q50) q51 q52
                                                                    have q54 := @Cash.Proof.sendCmp ℝ q4 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge L (2 * k) h
                                                                    have q55 := Cash.L.packD _ _ (Cash.Proof.certify _ _ _ _ q53 q54)
                                                                    have q56 := Cash.L.negD _ _ 6 q46 (Cash.L.negD _ _ 5 q48 q55)
                                                                    have q58 := fun (q3 : Cash.L.D q10 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) (@Cash.L.linkGiven ℝ _ _ _ _ _
                                                                      (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)) q13 (@Cash.Proof.left1 ℝ _ _ q9 _ _ _ (@Cash.Proof.cLeaf ℝ _ q8 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) _ _ 5 _ q16
                                                                      (Cash.L.refute _ _ q44) q56 q3 rfl
                                                                    have q59 := @Cash.L.unpackD ℝ q4 q10 Cash.Proof.Kind.ge (Cash.L.refute _ _ q58)
                                                                    have q60 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                                                    have q61 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                    have q62 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have q63 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                                    have q64 := Cash.L.log2Upper _ _ q61 (Cash.Proof.left1 _ _ _ _ _ q62 q63)
                                                                    have q65 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                    have q66 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                    have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q66 rfl
                                                                    have q68 := Cash.Proof.mulL _ _ _ _ _ _ q65 q67 (@Cash.Proof.aj ℝ _ _ _)
                                                                    have q69 := Cash.L.posScaleD _ _ _ 1 q60 q68 (Cash.L.packD _ _ q64)
                                                                    have q70 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                      (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q69
                                                                    have q71 := @Cash.Proof.hpos ℝ q4 (⟨4529206799632879, 0, 49999999⟩) rfl
                                                                    have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4529206799632879, 0, 49999999⟩) (⟨4529206799632879, 0, 49999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                    have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨4529206799632879, 0, 49999999⟩) (⟨0, 130685282, 0⟩) q66 rfl
                                                                    have q74 := Cash.Proof.mulL _ _ _ _ _ _ q72 q73 (@Cash.Proof.aj ℝ _ _ _)
                                                                    have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                                                                    have q76 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                    have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q40) rfl
                                                                    have q78 := Cash.Proof.mulL _ _ _ _ _ _ q76 q77 (@Cash.Proof.aj ℝ _ _ _)
                                                                    have q79 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q40)) (Cash.Proof.leaf ⟨0, 1, 1⟩ q8)
                                                                    have q80 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                    have q81 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 2) q80
                                                                    have q82 := @Cash.Proof.cLeaf ℝ q4 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q83 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (Nat.cast k))) q82
                                                                    let q84 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                                                    let q85 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
                                                                    have q86 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (Nat.cast L))) q83 (@Cash.Proof.ajs ℝ q4 q84 q85)
                                                                    have q87 := @Cash.Proof.ajs ℝ q4 q85 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                                                    let q88 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q85
                                                                    have q89 := Cash.Proof.left0 _ _ _ _ _ q87 (@Cash.Proof.aj ℝ q4 q88 q84)
                                                                    have q91 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                    have q92 := @Cash.Proof.cLeaf ℝ q4 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have q93 := Cash.Proof.both _ _ _ _ _ _ _ q91 q92 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                    have q94 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q95 := @Cash.Proof.both ℝ _ q88 q84 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q41) q9 Cash.Proof.z Cash.Proof.z Cash.Proof.z q93 q94
                                                                      (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                    have q97 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                    have q98 := @Cash.Proof.cLeaf ℝ q4 q40 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                    have q99 := Cash.Proof.both _ _ _ _ _ _ _ q23 q98 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                    have q100 := Cash.Proof.both _ _ _ _ _ _ _ q99 q97 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                    have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                                                                    have q103 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                    have q104 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q40) rfl
                                                                    have q105 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q85
                                                                    have q106 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q103 q104 q105) q102 (@Cash.Proof.aj ℝ q4 q88 q84)
                                                                    have q108 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨4529206799632879, 0, 49999999⟩) (⟨0, 2, 0⟩) (⟨4529206699632879, 0, 49999999⟩) rfl
                                                                    have q109 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨4529206699632879, 0, 49999999⟩ Cash.Proof.eps) q85
                                                                    let q110 := Cash.Proof.node (Cash.Proof.leaf ⟨4529206699632879, 0, 49999999⟩ Cash.Proof.eps) q85
                                                                    have q111 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q85 (Cash.Proof.leaf ⟨4529206799632879, 0, 49999999⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                      ⟨4529206699632879, 0, 49999999⟩ Cash.Proof.eps) q110 q108 q109
                                                                    have q112 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 130685282, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q84
                                                                    have q113 := @Cash.Proof.aj ℝ q4 q110 (Cash.Proof.node q84 (Cash.Proof.leaf ⟨0, 130685282, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                      ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                                    let q116 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                                                    let q117 := Cash.Proof.node q41 (Cash.Proof.node q116 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                                    have q118 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q61 q37 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) q49 (@Cash.Proof.ajs ℝ _ _ q41)
                                                                      (@Cash.Proof.both ℝ _ q85 _ q41 _ _ _ _ q92 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q62 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.azl ℝ _ _))
                                                                    have q119 := @Cash.L.weaken ℝ _ q15 1 3 rfl (Cash.L.refute _ _ q32)
                                                                    have q120 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q14 q119
                                                                    have q121 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have q122 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q123 := Cash.Proof.both _ _ _ _ _ _ _ q121 q122 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                    have q124 := Cash.Proof.both _ _ _ _ _ _ _ q82 q123 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                    have q126 := fun (q115 : Cash.L.D q117 3) => Cash.L.orClash _ _ _ _ q118 q120 (Cash.L.negD _ _ _ q124 q115)
                                                                    have q127 := @Cash.L.unpackD ℝ q4 q117 Cash.Proof.Kind.eq (Cash.L.refute _ _ q126)
                                                                    have q128 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                                                    have q129 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                                    have q130 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                    have q131 := Cash.L.log2Lower _ _ q61 (Cash.Proof.left0 _ _ _ _ _ q129 q130)
                                                                    have q132 := Cash.Proof.both _ _ _ _ _ _ _ q129 q122 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                    have q133 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                    have q134 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q66 rfl
                                                                    have q135 := Cash.Proof.mulL _ _ _ _ _ _ q133 q134 (@Cash.Proof.aj ℝ _ _ _)
                                                                    have q136 := Cash.L.posScaleD _ _ _ 2 q128 q135 (Cash.L.negD _ _ 1 q132 (Cash.L.packD _ _ q131))
                                                                    have q137 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
                                                                      (⟨50000000, 0, 34657358⟩) rfl
                                                                    have q138 := Cash.Proof.both _ _ _ _ _ _ _ q23 q137 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                    have q139 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                      (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q138 q136)
                                                                    have q140 := @Cash.Proof.hpos ℝ q4 (⟨4529206699632879, 0, 49999999⟩) rfl
                                                                    have q141 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4529206699632879, 0, 49999999⟩) (⟨0, 4529206699632879, 49999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                    have q142 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨4529206699632879, 0, 49999999⟩) (⟨130685281, 0, 0⟩) q66 rfl
                                                                    have q143 := Cash.Proof.mulL _ _ _ _ _ _ q141 q142 (@Cash.Proof.aj ℝ _ _ _)
                                                                    have q144 := @Cash.Proof.ajs ℝ q4 q41 (Cash.Proof.leaf ⟨0, 4529206699632879, 49999999⟩ Cash.Proof.eps)
                                                                    have q145 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨130685281, 0, 0⟩)
                                                                      (⟨130685282, 0, 0⟩) rfl
                                                                    have q146 := @Cash.Proof.aj ℝ q4 q116 (Cash.Proof.leaf ⟨130685282, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                    have q147 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4529206699632879, 49999999⟩ Cash.Proof.eps) q41) (Cash.Proof.node q116 (Cash.Proof.leaf
                                                                      ⟨130685282, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                                    have q148 := Cash.Proof.both _ _ _ _ _ _ _ q144 (Cash.Proof.left1 _ _ _ _ _ q145 q146) q147
                                                                    have q149 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q127 (Cash.Proof.hmul _ _ _ _ _ q139 q140 q143) q148
                                                                    have q150 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨4529206699632879, 0, 49999999⟩) (⟨0, 4529206699632879, 49999999⟩) rfl
                                                                    have q151 := Cash.Proof.both _ _ _ _ _ _ _ q150 q92 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                    have q152 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 130685282, 0⟩) (⟨130685282, 0, 0⟩) rfl
                                                                    have q153 := @Cash.Proof.left1 ℝ _ q84 (Cash.Proof.leaf ⟨0, 130685282, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                      (Cash.Proof.leaf ⟨130685282, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q84 q152
                                                                      (@Cash.Proof.azr ℝ q4 q84)
                                                                    have q154 := Cash.Proof.right1 _ _ _ _ _ q153 (@Cash.Proof.aj ℝ q4 q116 q84)
                                                                    have q155 := Cash.Proof.both _ _ _ _ _ _ _ q151 q154 (@Cash.Proof.azl ℝ q4 (Cash.Proof.node q116 q84))
                                                                    have q158 := fun (q1 : ¬log (Nat.cast L) - log (Nat.cast k) ≤ 2) => have q90 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q86 q81 q89)
                                                                      (Cash.Proof.negLE _ _ _ q1) :); have q96 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q78 q75 q79)
                                                                      (Cash.L.negD _ _ 1 q95 (Cash.L.packD _ _ q90)) :); have q101 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                      (Cash.Proof.leaf ⟨0, 1, 1⟩ q40)) (Cash.Proof.leaf ⟨1, 0, 1⟩ q8)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q100 q96) :); have q107 := (Cash.Proof.hmul _ _ _ _ _ q101
                                                                      (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q106 :); have q114 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q70 q71 q74) q107
                                                                      (Cash.Proof.both _ _ _ _ _ _ _ q111 q112 q113) :); have q156 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q114 q149 q155 :);
                                                                      have q157 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q59 q156 (@Cash.Proof.both ℝ _ _ q9 q116 q84 _ _ _ (@Cash.Proof.cLeaf ℝ _ q7 _ _ (@Eq.refl Bool true)) q39
                                                                      (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q157 :)
                                                                    exact Classical.byContradiction q158))
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q3 := @Cash.Proof.normAtom ℝ q2 (|log (Nat.cast L) - log (Nat.cast k)|)
   let q4 := Cash.Proof.pre |log (Nat.cast L) - log (Nat.cast k)| 1 Cash.Proof.eps
   have q5 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q6 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 2) (Cash.Proof.normNeg _ _ _ q3 q5) q6
   have q8 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q7 this
   have q11 := fun (q9 : @LE.le ℝ _ 0 ((Nat.cast k)⁻¹)) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q9
   let q13 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
   have q14 := @Cash.Proof.cLeaf ℝ q2 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q14
   have q16 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
   have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q15 q16
   have q19 := fun (q12 : @LT.lt ℝ _ (Nat.cast k) 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q17 q12
   have q20 := And.left (@Cash.Rules.inv_rule ℝ q2 (Nat.cast k))
   have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q23 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13)
   have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q22 q23
   have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 (@Cash.Rules.natNonneg ℝ q2 k)
   have q26 := @Cash.Proof.cLeaf ℝ q2 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q28 := fun (q21 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q21 q25 q26)
   let q29 : ℝ := Cash.Proof.pre (Nat.cast k)⁻¹ 1 Cash.Proof.eps
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q29) rfl
   have q31 := Cash.Proof.hmul _ _ _ _ _ (Or.resolve_right (Or.imp q11 q19 q20) q28) (@Cash.Proof.hpos ℝ q2 (⟨100000, 0, 0⟩) rfl) q30
   have q32 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q33 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q2 10)
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
   have q36 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q33 q34) q35
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
   have q38 := Cash.Proof.powSucc _ _ _ _ _ q36 (@Cash.Proof.normNat ℝ q2 10) q37
   have q39 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q29) rfl
   have q40 := Cash.Proof.normMul _ _ _ _ _ q38 (@Cash.Proof.normAtom ℝ q2 ((Nat.cast k)⁻¹)) q39
   have q41 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (10 ^ 5) (Nat.cast k)) q40
   have q42 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 2) q41 (@Cash.Proof.aj ℝ _ _ _)
   have q43 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q44 := @Cash.Proof.cLeaf ℝ q2 q29 (⟨100000, 0, 0⟩) (⟨0, 100000, 0⟩) rfl
   have q45 := Cash.Proof.both _ _ _ _ _ _ _ q43 q44 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q46 := Cash.Proof.normSub _ _ _ _ _ q3 (Cash.Proof.normNeg _ _ _ q42 q45) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q50 := fun (q1 : ¬Center k (log (Nat.cast L))) => have q47 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q46 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q48 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q31 q47
     (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q44 (@Cash.Proof.azr ℝ _ _)) :); have q49 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q48 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q43 (@Cash.Proof.cLeaf ℝ _ q4 _ _ rfl)
     (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q49 :)
   exact Classical.byContradiction q50)

lemma radius_pos (t) {k} (hk : 0 < k) : 0 < radius t k := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q4 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
   let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
   have q6 := Cash.Proof.left0 _ _ _ _ _ q3 (@Cash.Proof.azl ℝ q2 q5)
   have q8 := And.right (@Cash.Rules.inv_rule ℝ q2 (Nat.cast k))
   let q12 : ℝ := Cash.Proof.pre (Nat.cast k)⁻¹ 1 Cash.Proof.eps
   let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
   have q15 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left
     (Cash.L.Rules.exp (-5 * t)))
   let q16 := rexp (-5 * t)
   have q17 := Cash.Proof.preL q16 _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q12)
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
   have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q16) (@Cash.Proof.normAtom ℝ q2 ((Nat.cast k)⁻¹)) q18
   have q20 := Eq.trans (@Cash.Rules.div_rule ℝ q2 q16 (Nat.cast k)) q19
   let q21 := Cash.Proof.pre q16 1 q12
   have q22 := @Cash.Proof.cLeaf ℝ q2 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q20 q22) (@Cash.Proof.azl ℝ _ _)
   have q25 := @Cash.Proof.cLeaf ℝ q2 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q29 := And.left (@Cash.Rules.inv_rule ℝ q2 (Nat.cast k))
   have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ((Nat.cast k)⁻¹)) q31 (@Cash.Proof.azr ℝ q2 q13)
   have q37 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q37
   have q39 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
   have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q38 q39
   have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q31 (@Cash.Proof.azr ℝ q2 q5)
   have q43 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q42 (@Cash.Rules.natNonneg ℝ q2 k)
   have q45 := fun (q36 : @LT.lt ℝ _ (Nat.cast k) 0) => have q41 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q40 q36 :); have q44 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q41) (Cash.L.negD _ _ 5 q37 (Cash.L.packD _ _ q43)) :);
     (Cash.L.botD _ q44 :)
   have q46 := fun (q28 : Cash.L.D q13 2) => have q35 := (fun (q30 : @LE.le ℝ _ 0 ((Nat.cast k)⁻¹)) => have q33 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 q30 :); have q34 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ q33) q28 :);
     (Cash.L.botD _ q34 :) :); (Or.elim q29 q35 q45 :)
   have q56 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl)
   have q57 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q58 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q59 := Cash.Proof.both _ _ _ _ _ _ _ q57 q58 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q60 := Cash.Proof.both _ _ _ _ _ _ _ q3 q37 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q61 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q62 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q2) (@Cash.Proof.normOne ℝ q2) q61
   have q63 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q62 q57
   have q64 := @Cash.Proof.ajs ℝ q2 q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q63 q64
   have q66 := @Cash.Proof.sendGap ℝ q2 ℕ (Cash.embeddingNat ℝ) 0 k rfl hk
   have q67 := Cash.L.packD _ _ (Cash.Proof.certify _ _ _ _ q65 q66)
   have q68 := Cash.L.negD _ _ 6 q59 (Cash.L.negD _ _ 5 q60 q67)
   have q70 := fun (q1 : ¬0 < radius t k) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 (Cash.Proof.negLT _ _ _ q1) :); have q27 := (fun (q11 : Cash.L.D q13 1) => Cash.L.Product.conflict _ _ _
     (@Cash.Proof.mLeaf ℝ _ _ q12 _ _ _ _ (@Cash.Proof.preL ℝ _ _ _ q12 q12 1 (@Cash.Proof.epsL ℝ _ q12)) rfl) 1 _ 6 (Cash.L.packD _ _ q15) q11 (Cash.L.negD _ _ 5 q25 (Cash.L.packD _ _ q24)) rfl :); have q47 := (Cash.L.intersect _ _ _
     (Cash.L.refute _ _ q27) (Cash.L.refute _ _ q46) :); have q49 := (fun (q9 : @LT.lt ℝ _ 0 ((Nat.cast k)⁻¹)) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
     (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q9 :); have q48 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q10) (@Cash.L.weaken ℝ _ q13 4 6 rfl q47) :);
     (Cash.L.botD _ q48 :) :); have q54 := (fun (q7 : Cash.L.D q5 1) => have q53 := (fun (q50 : @LE.le ℝ _ (Nat.cast k) 0) => have q51 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q40 q50 :); have q52 := (Cash.L.intersect _ 5 2
     (Cash.L.packD _ _ q51) (Cash.L.negD _ _ _ q37 q7) :); (Cash.L.botD _ q52 :) :); (Or.elim (And.left (And.right q8)) q49 q53 :) :); have q55 := (Cash.L.intersect _ _ 5 (Cash.L.refute _ _ q54) (Cash.L.packD _ _ q43) :);
     (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.L.linkOne ℝ q2 Cash.L.Rules.realLaw) q6 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q55 q56 q68
        (@Cash.L.topD ℝ _ _) rfl :)
   exact Classical.byContradiction q70)

lemma precision_big {t} (ht : 32 ≤ t) {k} (hk : 0 < k) : 32 ≤ precision t k := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q5 := Cash.Proof.pre (log (Nat.cast k)) 1 Cash.Proof.eps
   have q6 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q7 : ℝ := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)
   have q8 := Cash.Proof.left0 _ _ _ _ _ q6 (@Cash.Proof.azl ℝ q4 q7)
   have q9 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
   have q10 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q12 := Cash.Proof.both _ _ _ _ _ _ _ q10 q11 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q13 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q14 := Cash.Proof.both _ _ _ _ _ _ _ q6 q13 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q15 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q16 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q4) (@Cash.Proof.normOne ℝ q4) q15
   have q17 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q16 q10
   have q18 := @Cash.Proof.ajs ℝ q4 q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast k)) q17 q18
   have q20 := @Cash.Proof.sendGap ℝ q4 ℕ (Cash.embeddingNat ℝ) 0 k rfl hk
   have q21 := Cash.L.packD _ _ (Cash.Proof.certify _ _ _ _ q19 q20)
   have q22 := Cash.L.negD _ _ 6 q12 (Cash.L.negD _ _ 5 q14 q21)
   have q24 := fun (q3 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _))
     (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q8 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ (@Cash.L.topD ℝ q4 q7) q9 q22 q3 rfl
   have q25 := @Cash.L.unpackD ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) Cash.Proof.Kind.ge (Cash.L.refute _ _ q24)
   have q26 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
   have q27 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q28 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q29 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q30 := Cash.L.log2Upper _ _ q27 (Cash.Proof.left1 _ _ _ _ _ q28 q29)
   have q31 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q32 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q32 rfl
   have q34 := Cash.Proof.mulL _ _ _ _ _ _ q31 q33 (@Cash.Proof.aj ℝ _ _ _)
   have q35 := Cash.L.posScaleD _ _ _ 1 q26 q34 (Cash.L.packD _ _ q30)
   have q36 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q35
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨54897257448, 0, 24⟩) (⟨54897257448, 0, 24⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨54897257448, 0, 24⟩) (⟨0, 3168000000, 0⟩) q32 rfl
   have q39 := Cash.Proof.mulL _ _ _ _ _ _ q37 q38 (@Cash.Proof.aj ℝ _ _ _)
   have q40 := Cash.Proof.hmul _ _ _ _ _ q36 (@Cash.Proof.hpos ℝ q4 (⟨54897257448, 0, 24⟩) rfl) q39
   let q41 := Cash.Proof.pre t 1 Cash.Proof.eps
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 100, 0⟩) (⟨1, 0, 31⟩) (⟨0, 25, 7⟩) (@Cash.Proof.epsR ℝ q4 q41) rfl
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 100, 0⟩) (⟨1, 0, 31⟩) (⟨0, 25, 7⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
   have q45 := Cash.Proof.mulL _ _ _ _ _ _ q43 q44 (@Cash.Proof.aj ℝ _ _ _)
   have q46 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 25, 7⟩ q5)) (Cash.Proof.leaf ⟨0, 25, 7⟩ q41)
   have q47 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 t) (@Cash.Proof.normAtom ℝ q4 (log (Nat.cast k))) (@Cash.Proof.ajs ℝ _ _ _)
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q5) rfl
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q41) rfl
   have q50 := Cash.Proof.mulR _ _ _ _ _ _ q48 q49 (@Cash.Proof.aj ℝ _ _ _)
   have q51 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 100) q47 q50
   have q52 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
   have q53 := @Cash.Proof.cLeaf ℝ q4 q41 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
   have q54 := Cash.Proof.both _ _ _ _ _ _ _ q52 q53 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q55 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 32) (Cash.Proof.normNeg _ _ _ q51 q54) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 25, 7⟩) (⟨8, 0, 24⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q41) rfl
   have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 24⟩) (⟨8, 0, 24⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 25, 7⟩) (⟨8, 0, 24⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
   have q62 := Cash.Proof.mulL _ _ _ _ _ _ q60 q61 (@Cash.Proof.aj ℝ _ _ _)
   have q63 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 24⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q41)
   have q65 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨54897257448, 0, 24⟩) (⟨8, 0, 24⟩) (⟨54897257456, 0, 24⟩) rfl
   have q66 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨54897257456, 0, 24⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
   have q67 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 3168000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q41)
   have q68 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨54897257456, 0, 24⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q41) (Cash.Proof.leaf ⟨0, 3168000000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q69 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q65 q66) q67 q68
   have q71 := @Cash.Proof.cLeaf ℝ q4 q41 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
   have q72 := Cash.Proof.both _ _ _ _ _ _ _ q10 q71 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q73 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q74 := @Cash.Proof.cLeaf ℝ q4 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q75 := Cash.Proof.both _ _ _ _ _ _ _ q73 q74 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q76 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   have q77 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 32) q76
   have q78 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q41) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
   have q79 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 t) q77 q78
   have q80 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q79 ht
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q4 q41) rfl
   have q82 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 31⟩ q41)
   have q83 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q43 q81 q82) (Cash.L.negD _ _ 5 q75 (Cash.L.packD _ _ q80))
   have q84 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q41)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q72 q83)
   have q85 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨32, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q41) rfl
   have q87 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q41)
   have q88 := Cash.Proof.hmul _ _ _ _ _ q84 (@Cash.Proof.hpos ℝ q4 (⟨32, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q85 q86 q87)
   have q89 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
   have q90 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q91 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q92 := Cash.L.log2Lower _ _ q27 (Cash.Proof.left0 _ _ _ _ _ q90 q91)
   have q93 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q94 := Cash.Proof.both _ _ _ _ _ _ _ q90 q93 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q32 rfl
   have q97 := Cash.Proof.mulL _ _ _ _ _ _ q95 q96 (@Cash.Proof.aj ℝ _ _ _)
   have q98 := Cash.L.posScaleD _ _ _ 2 q89 q97 (Cash.L.negD _ _ 1 q94 (Cash.L.packD _ _ q92))
   have q99 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q100 := Cash.Proof.both _ _ _ _ _ _ _ q10 q99 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q101 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q100 q98)
   have q102 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨54897256656, 0, 24⟩) (⟨0, 54897256656, 24⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q103 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨54897256656, 0, 24⟩) (⟨3168000000, 0, 0⟩) q32 rfl
   have q104 := Cash.Proof.mulL _ _ _ _ _ _ q102 q103 (@Cash.Proof.aj ℝ _ _ _)
   have q105 := Cash.Proof.hmul _ _ _ _ _ q101 (@Cash.Proof.hpos ℝ q4 (⟨54897256656, 0, 24⟩) rfl) q104
   have q106 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨0, 54897256656, 24⟩) (⟨0, 54897257456, 24⟩) rfl
   have q107 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q41) (Cash.Proof.leaf ⟨3168000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q108 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 54897257456, 24⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q41) (Cash.Proof.leaf ⟨3168000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q109 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q88 q105 (Cash.Proof.both _ _ _ _ _ _ _ q106 q107 q108)
   have q111 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q113 := fun (q1 : ¬32 ≤ precision t k) => have q56 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q55 (Cash.Proof.negLE _ _ _ q1) :); have q57 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 31⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q45 q42 q46) (Cash.L.packD _ _ q56) :); have q58 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 25, 7⟩ q5)) (Cash.Proof.leaf
     ⟨0, 25, 7⟩ q41)) Cash.Proof.Kind.gt q57 :); have q64 := (Cash.Proof.hmul _ _ _ _ _ q58 (@Cash.Proof.hpos ℝ q4 (⟨8, 0, 24⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q62 q59 q63) :);
     have q70 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q40 q64 q69 :); have q110 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q70 q109 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q41 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) :); have q112 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 q110 q111 :); (Cash.Proof.hfalse q112 :)
   exact Classical.byContradiction q113)

private lemma log_bound {x y d : ℝ} (hx : 0 < x) (hy : 0 < y)
    (a : x - y ≤ d*y) (b : y - x ≤ d*x) :
    |log x - log y| ≤ d := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  have g := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hx.ne' hy.ne'] at h
  rw [log_div hy.ne' hx.ne'] at g
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := log x - log y
   let q3 := |q2|
   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q6 := Cash.Proof.pre y 1 Cash.Proof.eps
   have q7 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 y) q7
   let q9 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q8 (@Cash.Proof.azl ℝ q5 q9)
   have q12 := fun (q4 : y = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q10 q4
   let q14 := Cash.Proof.pre y⁻¹ 1 Cash.Proof.eps
   have q15 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q14)
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
   have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 y) (@Cash.Proof.normAtom ℝ q5 (y⁻¹)) q16
   let q18 := Cash.Proof.pre y 1 q14
   have q19 := @Cash.Proof.cLeaf ℝ q5 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q17 q19) (@Cash.Proof.aj ℝ _ _ _)
   have q22 := fun (q13 : y * y⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q20 q13
   have q23 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 y))
   have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q26 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
   have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 y) q25 q26
   have q28 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 hy
   have q29 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q31 := fun (q24 : Cash.Proof.Holds Cash.Proof.Kind.eq q9) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q24 q28 q29)
   have q32 := Or.resolve_left (Or.imp q12 q22 (And.right (And.right q23))) q31
   let q33 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q33) (@Eq.refl Bool true)
   have q35 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q18)
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q35 rfl
   let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
   let q38 := Cash.Proof.pre q3 1 q18
   let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
   have q40 := Cash.Proof.mulL _ _ _ _ _ _ q34 q36 (@Cash.Proof.ajs ℝ q5 q37 q39)
   have q41 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q14)
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
   have q43 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 x) (@Cash.Proof.normAtom ℝ q5 (y⁻¹)) q42
   have q44 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q45 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q44
   have q46 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 x y) q43) q45 (@Cash.Proof.ajs ℝ _ _ _)
   let q47 := Cash.Proof.pre (log y) 1 Cash.Proof.eps
   have q48 := @Cash.Proof.cLeaf ℝ q5 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q49 := Cash.Proof.pre (log x) 1 Cash.Proof.eps
   have q50 := @Cash.Proof.cLeaf ℝ q5 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q51 := Cash.Proof.both _ _ _ _ _ _ _ q48 q50 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q52 := @Cash.Proof.cLeaf ℝ q5 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q53 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log y)) q52
   let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
   let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q47
   have q56 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (log x)) q53 (@Cash.Proof.ajs ℝ q5 q54 q55)
   have q57 := Cash.Proof.normSub _ _ _ _ _ q46 (Cash.Proof.normNeg _ _ _ q56 q51) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q58 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q57 h
   have q59 := Cash.Proof.hadd _ _ _ _ _ q58 q32 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.azl ℝ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   let q60 := Cash.Proof.pre d 1 Cash.Proof.eps
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q60) rfl
   have q62 := Cash.Proof.preR d _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q18)
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q62 rfl
   let q64 := Cash.Proof.leaf ⟨0, 1, 0⟩ q60
   let q65 := Cash.Proof.pre d 1 q18
   let q66 := Cash.Proof.leaf ⟨1, 0, 0⟩ q65
   have q67 := Cash.Proof.mulL _ _ _ _ _ _ q61 q63 (@Cash.Proof.ajs ℝ q5 q64 q66)
   have q68 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q39 q37) (Cash.Proof.node q66 q64)
   have q69 := Cash.Proof.heqMul _ _ _ q32 (Cash.Proof.mulR _ _ _ _ _ _ q40 q67 q68)
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q38) (@Eq.refl Bool true)
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q33) (@Eq.refl Bool true)
   let q72 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
   let q73 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
   have q74 := Cash.Proof.mulL _ _ _ _ _ _ q70 q71 (@Cash.Proof.aj ℝ q5 q72 q73)
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q65) (@Eq.refl Bool true)
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q60) rfl
   let q77 := Cash.Proof.leaf ⟨0, 1, 0⟩ q65
   let q78 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
   have q79 := Cash.Proof.mulL _ _ _ _ _ _ q75 q76 (@Cash.Proof.aj ℝ q5 q77 q78)
   let q80 := Cash.Proof.node q72 q73
   have q81 := @Cash.Proof.aj ℝ q5 q80 (Cash.Proof.node q77 q78)
   have q82 := Cash.Proof.heqMul _ _ _ q69 (Cash.Proof.mulL _ _ _ _ _ _ q74 q79 q81)
   have q83 := @Cash.Proof.cLeaf ℝ q5 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q84 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 d) q83
   have q85 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q84 (@Cash.Proof.aj ℝ q5 q37 q64)
   have q88 := @Cash.Proof.cLeaf ℝ q5 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q89 := @Cash.Proof.normNeg ℝ _ q3 q37 q73 (@Cash.Proof.normAtom ℝ q5 q3) q88
   have q90 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q55 q73) q54
   have q91 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q55 q73) q90
   have q93 := fun (q87 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q56 q89 q91) q87
   have q96 := fun (q94 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q3 _ q73 _ (Cash.Proof.normNeg _ _ _ q56 q51) q89 (@Cash.Proof.left0 ℝ _ _ _ q73 _ _ (@Cash.Proof.aj ℝ _ _ q73)
     (@Cash.Proof.aj ℝ _ _ _))) q94
   have q97 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 q2))
   let q100 := Cash.Proof.pre x 1 Cash.Proof.eps
   have q101 := @Cash.Proof.cLeaf ℝ q5 q100 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q102 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 x) q101
   let q103 := Cash.Proof.leaf ⟨0, 1, 0⟩ q100
   have q104 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q102 (@Cash.Proof.azl ℝ q5 q103)
   have q106 := fun (q99 : x = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q104 q99
   let q108 := Cash.Proof.pre x⁻¹ 1 Cash.Proof.eps
   have q109 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q108)
   have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q109 rfl
   have q111 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 x) (@Cash.Proof.normAtom ℝ q5 (x⁻¹)) q110
   let q112 := Cash.Proof.pre x 1 q108
   have q113 := @Cash.Proof.cLeaf ℝ q5 q112 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q114 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q111 q113) (@Cash.Proof.aj ℝ _ _ _)
   have q116 := fun (q107 : x * x⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q114 q107
   have q117 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 x))
   have q119 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q100)
   have q120 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 x) q25 q119
   have q121 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q120 hx
   have q122 := @Cash.Proof.cLeaf ℝ q5 q100 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q124 := fun (q118 : Cash.Proof.Holds Cash.Proof.Kind.eq q103) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q118 q121 q122)
   have q125 := Or.resolve_left (Or.imp q106 q116 (And.right (And.right q117))) q124
   have q126 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q112)
   have q127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q126 rfl
   let q128 := Cash.Proof.pre q3 1 q112
   let q129 := Cash.Proof.leaf ⟨0, 1, 0⟩ q128
   have q130 := Cash.Proof.mulL _ _ _ _ _ _ q34 q127 (@Cash.Proof.aj ℝ q5 q37 q129)
   have q131 := Cash.Proof.preL d _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q100)
   have q132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q131 rfl
   have q133 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 d) (@Cash.Proof.normAtom ℝ q5 x) q132
   have q134 := Cash.Proof.normSub _ _ _ _ _ q133 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normSub ℝ _ y x _ q103 _ (@Cash.Proof.normAtom ℝ q5 y) q102 (@Cash.Proof.ajs ℝ _ _ q103)) (@Cash.Proof.both ℝ _ q103 _ _ q9 _ _ _ q122 q7
     (@Cash.Proof.azl ℝ q5 Cash.Proof.z))) (@Cash.Proof.right1 ℝ _ _ q9 _ _ _ (@Cash.Proof.aj ℝ _ _ q9) (@Cash.Proof.aj ℝ _ _ _))
   have q135 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q134 b
   have q137 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q138 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q108)
   have q139 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (x⁻¹)) q137 q138
   have q141 := fun (q136 : 0 < x⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q139 q136
   have q144 := fun (q142 : x ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q104 q142
   have q147 := fun (q145 : Cash.Proof.Holds Cash.Proof.Kind.ge q103) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q145 q121 q122)
   have q148 := Or.resolve_right (Or.imp q141 q144 (And.left q117)) q147
   have q149 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q108)
   have q150 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q149 rfl
   have q151 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d _ _ _ 1 q109) rfl
   let q152 := Cash.Proof.pre d 1 q112
   let q153 := Cash.Proof.leaf ⟨1, 0, 0⟩ q152
   let q154 := Cash.Proof.pre y 1 q108
   let q155 := Cash.Proof.leaf ⟨0, 1, 0⟩ q154
   have q156 := Cash.Proof.mulL _ _ _ _ _ _ q151 q150 (@Cash.Proof.aj ℝ q5 q153 q155)
   let q157 := Cash.Proof.leaf ⟨1, 0, 0⟩ q112
   have q158 := @Cash.Proof.ajs ℝ q5 q157 (Cash.Proof.node q153 q155)
   have q159 := Cash.Proof.hmul _ _ _ _ _ q135 q148 (Cash.Proof.mulL _ _ _ _ _ _ q110 q156 q158)
   have q161 := @Cash.Proof.aLeaf ℝ q5 q33 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q162 := Cash.Proof.leaf ⟨2, 0, 0⟩ q33
   have q163 := Cash.Proof.right1 _ _ _ _ _ q161 (@Cash.Proof.aj ℝ q5 q155 q162)
   let q164 := Cash.Proof.node q155 q162
   have q165 := Cash.Proof.right1 _ _ _ _ _ q163 (@Cash.Proof.aj ℝ q5 q153 q164)
   let q166 := Cash.Proof.node q129 q64
   have q167 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q129 q64) (@Cash.Proof.aj ℝ q5 q157 q166)
   have q168 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q153 q164) (Cash.Proof.node q157 q166)
   have q170 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q149 rfl
   have q171 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 y) (@Cash.Proof.normAtom ℝ q5 (x⁻¹)) q170
   let q172 := Cash.Proof.leaf ⟨1, 0, 0⟩ q154
   have q173 := @Cash.Proof.ajs ℝ q5 q172 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q174 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 y x) q171) q45 q173
   have q175 := @Cash.Proof.cLeaf ℝ q5 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q176 := Cash.Proof.both _ _ _ _ _ _ _ q52 q175 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q177 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (log y)) (@Cash.Proof.normNeg ℝ _ _ q54 _ (@Cash.Proof.normAtom ℝ q5 (log x)) q50) (@Cash.Proof.aj ℝ _ _ _)) q176
   have q178 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q55
   let q179 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q55
   have q180 := Cash.Proof.left0 _ _ _ _ _ q178 (@Cash.Proof.aj ℝ q5 q179 q172)
   have q181 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q179 q172) q54
   have q182 := Cash.Proof.normSub _ _ _ _ _ q174 q177 (Cash.Proof.right0 _ _ _ _ _ q180 q181)
   have q183 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q182 g
   have q184 := Cash.Proof.mulR _ _ _ _ _ _ q34 q61 (@Cash.Proof.aj ℝ q5 q37 q64)
   have q185 := Cash.Proof.preR d _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q112)
   have q186 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q185 rfl
   let q187 := Cash.Proof.leaf ⟨0, 1, 0⟩ q112
   have q188 := @Cash.Proof.mulR ℝ _ q37 q64 q187 q129 q153 (Cash.Proof.node q153 q129) q127 q186 (@Cash.Proof.ajs ℝ q5 q129 q153)
   have q189 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q153 q37) q166
   have q190 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q37 q153) (@Cash.Proof.ajs ℝ q5 q64 q129) q189
   have q191 := Cash.Proof.heqMul _ _ _ q125 (Cash.Proof.mulL _ _ _ _ _ _ q184 q188 q190)
   have q192 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q152) (@Eq.refl Bool true)
   let q193 := Cash.Proof.leaf ⟨0, 1, 0⟩ q152
   have q194 := Cash.Proof.mulL _ _ _ _ _ _ q192 q71 (@Cash.Proof.aj ℝ q5 q193 q73)
   have q195 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q128) (@Eq.refl Bool true)
   let q196 := Cash.Proof.leaf ⟨1, 0, 0⟩ q128
   have q197 := Cash.Proof.mulL _ _ _ _ _ _ q195 q76 (@Cash.Proof.aj ℝ q5 q196 q78)
   have q198 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q193 q73) (Cash.Proof.node q196 q78)
   have q199 := Cash.Proof.heqMul _ _ _ q191 (Cash.Proof.mulL _ _ _ _ _ _ q194 q197 q198)
   let q200 := Cash.Proof.node q193 q55
   have q201 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q200
   have q202 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q55 q193) q201
   let q203 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q200
   let q204 := Cash.Proof.node q172 q73
   have q205 := Cash.Proof.both _ _ _ _ _ _ _ q202 (@Cash.Proof.aj ℝ q5 q172 q73) (@Cash.Proof.aj ℝ q5 q203 q204)
   let q206 := Cash.Proof.node q78 q54
   have q207 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q54 q78) (@Cash.Proof.aj ℝ q5 q196 q206)
   let q208 := Cash.Proof.node q196 q206
   have q209 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q203 q204) q208
   have q210 := Cash.Proof.hadd _ _ _ _ _ q183 q199 (Cash.Proof.both _ _ _ _ _ _ _ q205 q207 q209)
   have q211 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q200 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q200 q44 (@Cash.Proof.azl ℝ q5 q200)
   let q212 := Cash.Proof.node q200 q204
   have q213 := @Cash.Proof.right0 ℝ _ q203 q204 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q200 q212 q211 (@Cash.Proof.aj ℝ q5 q200 q204)
   have q214 := @Cash.Proof.aj ℝ q5 q212 (Cash.Proof.node q187 q208)
   have q215 := Cash.Proof.both _ _ _ _ _ _ _ q213 (@Cash.Proof.aj ℝ q5 q187 q208) q214
   have q216 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q125 q210 q215
   have q217 := @Cash.Proof.cLeaf ℝ q5 q128 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q218 := @Cash.Proof.cLeaf ℝ q5 q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q219 := Cash.Proof.right0 _ _ _ _ _ q218 (@Cash.Proof.azl ℝ q5 q54)
   have q220 := @Cash.Proof.both ℝ _ q129 q64 q196 q206 Cash.Proof.z q54 q54 q217 q219 (@Cash.Proof.azl ℝ q5 q54)
   have q221 := @Cash.Proof.both ℝ _ q157 q166 q187 q208 Cash.Proof.z q54 q54 q113 q220 (@Cash.Proof.azl ℝ q5 q54)
   have q222 := @Cash.Proof.cLeaf ℝ q5 q152 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q223 := @Cash.Proof.right0 ℝ _ q193 q55 q153 Cash.Proof.z q55 q222 (@Cash.Proof.azl ℝ q5 q55)
   have q224 := @Cash.Proof.cLeaf ℝ q5 q154 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q225 := @Cash.Proof.aLeaf ℝ q5 q33 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q226 := @Cash.Proof.both ℝ _ q155 q162 q172 q73 Cash.Proof.z q37 q37 q224 q225 (@Cash.Proof.azl ℝ q5 q37)
   let q227 := Cash.Proof.node q55 q37
   have q228 := @Cash.Proof.both ℝ _ q153 q164 q200 q204 q55 q37 q227 q223 q226 (@Cash.Proof.aj ℝ q5 q55 q37)
   have q229 := Cash.Proof.both _ _ _ _ _ _ _ q228 q221 (@Cash.Proof.aj ℝ q5 q227 q54)
   let q236 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
   have q237 := Cash.Proof.left1 _ _ _ _ _ q52 (@Cash.Proof.azr ℝ q5 q236)
   have q238 := Cash.Proof.right0 _ _ _ _ _ q237 (@Cash.Proof.aj ℝ q5 q236 q80)
   let q239 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 q14)
   have q240 := Cash.Proof.left0 _ _ _ _ _ q175 (@Cash.Proof.azl ℝ q5 q239)
   have q241 := Cash.Proof.right1 _ _ _ _ _ q240 (@Cash.Proof.aj ℝ q5 q77 q239)
   have q242 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q236 q80) (Cash.Proof.node q77 q239)
   have q244 := Cash.Proof.preL d _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q6)
   have q245 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q244 rfl
   have q246 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 d) (@Cash.Proof.normAtom ℝ q5 y) q245
   have q247 := Cash.Proof.normSub _ _ _ _ _ q246 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normSub ℝ _ x y _ q9 _ (@Cash.Proof.normAtom ℝ q5 x) q8 (@Cash.Proof.aj ℝ _ _ q9)) (@Cash.Proof.both ℝ _ _ q9 q103 _ _ _ _ q101 q29
     (@Cash.Proof.azl ℝ q5 Cash.Proof.z))) (@Cash.Proof.right0 ℝ _ q103 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ q103) (@Cash.Proof.aj ℝ _ _ _))
   have q248 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q247 a
   have q250 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q14)
   have q251 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (y⁻¹)) q137 q250
   have q253 := fun (q249 : 0 < y⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q251 q249
   have q256 := fun (q254 : y ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 q254
   have q259 := fun (q257 : Cash.Proof.Holds Cash.Proof.Kind.ge q9) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q257 q28 q29)
   have q260 := Or.resolve_right (Or.imp q253 q256 (And.left q23)) q259
   have q261 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q41 rfl
   have q262 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d _ _ _ 1 q15) rfl
   let q263 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 q14)
   have q264 := Cash.Proof.mulL _ _ _ _ _ _ q261 q262 (@Cash.Proof.ajs ℝ q5 q263 q66)
   have q265 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.node q66 q263) (Cash.Proof.leaf ⟨1, 0, 0⟩ q18)
   have q266 := Cash.Proof.hmul _ _ _ _ _ q248 q260 (Cash.Proof.mulL _ _ _ _ _ _ q264 q16 q265)
   have q268 := @Cash.Proof.cLeaf ℝ q5 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q269 := Cash.Proof.both _ _ _ _ _ _ _ q268 q88 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q271 := fun (q1 : ¬q3 ≤ d) => have q86 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q85 (Cash.Proof.negLE _ _ _ q1) :); have q160 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q159 q86 (@Cash.Proof.both ℝ _ _ q157 q37 q64 _ _ _
     (@Cash.Proof.left1 ℝ _ q153 q155 q37 _ _ (@Cash.Proof.aj ℝ _ q155 q37) (@Cash.Proof.aj ℝ _ q153 _)) (@Cash.Proof.aj ℝ _ q157 q64) (@Cash.Proof.aj ℝ _ _ _)) :); have q169 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
     (Cash.Proof.heqMul _ _ _ q125 q130) q160 (Cash.Proof.both _ _ _ _ _ _ _ q165 q167 q168) :); have q230 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q169 q216 q229 :); have q232 := (fun
     (q98 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q47) q73) (Cash.Proof.leaf ⟨0, 1, 0⟩ q49))) => have q231 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q98 q230
     (@Cash.Proof.both ℝ _ _ _ q227 q54 _ _ _ (@Cash.Proof.both ℝ _ _ q73 q55 q37 _ _ _ q52 (@Cash.Proof.cLeaf ℝ _ q33 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q175 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q231 :) :); have q233 := (Or.resolve_right (Or.imp q93 q96 (And.right q97)) q232 :); have q234 := (Cash.Proof.hadd _ _ _ _ _ q86 q233 (@Cash.Proof.both ℝ _ q37 q64 _ q54 q55 _ _
     (@Cash.Proof.right1 ℝ _ q55 q73 q37 _ q55 q88 (@Cash.Proof.azr ℝ _ q55)) (@Cash.Proof.aj ℝ _ q64 q54) (@Cash.Proof.aj ℝ _ q55 _)) :); have q235 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q82 q234
     (@Cash.Proof.both ℝ _ q80 _ q55 _ _ _ _ (@Cash.Proof.ajs ℝ _ q80 q55) (@Cash.Proof.left1 ℝ _ q77 q78 _ q54 _ (@Cash.Proof.right0 ℝ _ q64 q54 q78 _ q54 q83 (@Cash.Proof.azl ℝ q5 q54)) (@Cash.Proof.aj ℝ _ q77 q54))
     (@Cash.Proof.aj ℝ _ _ _)) :); have q243 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q59 q235 (Cash.Proof.both _ _ _ _ _ _ _ q238 q241 q242) :);
     have q267 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q243 q266 (@Cash.Proof.both ℝ _ _ _ _ _ q80 _ q80 (@Cash.Proof.left0 ℝ _ q236 q80 _ _ q80 (@Cash.Proof.cLeaf ℝ _ q18 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ _ q80)) (@Cash.Proof.both ℝ _ q77 q239 q66 q263 _ _ _ (@Cash.Proof.cLeaf ℝ _ q65 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ q80)) :); have q270 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q32 q40) q267 q269 :); (Cash.Proof.hfalse q270 :)
   exact Classical.byContradiction q271)

namespace Allocation

variable {k : ℕ} {s : Share} {j : Fin 3} (m : Allocation k s) {t : ℝ}

lemma lt (hk : 0 < k) (j) : m.n j < k := by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                             have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                             have q4 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q2 10)
                                             have q5 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                             have q6 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                             have q7 := Cash.Proof.invConst _ _ _ (Cash.Proof.powDouble _ _ _ _ q4 q5) q6
                                             have q8 := Cash.Proof.mLeaf _ _ _ (⟨99, 0, 0⟩) (⟨1, 0, 99⟩) (⟨99, 0, 99⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                             have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 99) q7 q8
                                             have q10 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (Nat.cast 99) (10 ^ 2)) q9
                                             let q11 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
                                             have q12 := Cash.Proof.mLeaf _ _ _ (⟨99, 0, 99⟩) (⟨1, 0, 0⟩) (⟨99, 0, 99⟩) (@Cash.Proof.epsL ℝ q2 q11) rfl
                                             have q13 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q2 99 2) q10) (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q12
                                             let q14 : ℝ := Cash.Proof.pre (Nat.cast (m.n j)) 1 Cash.Proof.eps
                                             have q15 := @Cash.Proof.cLeaf ℝ q2 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast (m.n j))) q15
                                             have q17 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨99, 0, 99⟩ q11) (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
                                             have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q13 q16 q17) (@shrinks k s m j)
                                             have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                             have q20 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 99⟩) rfl) q19
                                             have q22 := @Cash.Proof.cLeaf ℝ q2 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q22
                                             have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast (m.n j))) q23 (@Cash.Proof.aj ℝ _ _ _)
                                             have q26 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                             have q27 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q2) (@Cash.Proof.normOne ℝ q2) q26
                                             have q28 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q29 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q27 q28
                                             have q30 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                             have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q29 q30
                                             have q32 := @Cash.Proof.sendGap ℝ q2 ℕ (Cash.embeddingNat ℝ) 0 k rfl hk
                                             have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 99⟩) (⟨0, 1, 99⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                             have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) (@Cash.Proof.epsR ℝ q2 q11) rfl
                                             have q35 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 99⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 99⟩ q11)
                                             have q36 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.certify _ _ _ _ q31 q32) (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 99⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q33 q34 q35)
                                             have q37 := @Cash.Proof.aLeaf ℝ q2 q11 (⟨0, 1, 0⟩) (⟨1, 0, 99⟩) (⟨0, 99, 99⟩) rfl
                                             have q38 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 99⟩) (⟨0, 1, 99⟩) rfl
                                             let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                                             have q40 := Cash.Proof.left0 _ _ _ _ _ q38 (@Cash.Proof.azl ℝ q2 q39)
                                             have q41 := @Cash.Proof.aj ℝ q2 q39 (Cash.Proof.leaf ⟨0, 99, 99⟩ q11)
                                             have q44 := fun (q1 : ¬m.n j < k) => have q21 := (@Cash.Proof.sendCmp ℝ q2 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge k (m.n j) (Cash.Proof.negLT _ _ _ q1) :);
                                               have q25 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q20 (Cash.Proof.certify _ _ _ _ q24 q21) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :);
                                               have q42 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q25 q36 (Cash.Proof.both _ _ _ _ _ _ _ q40 q37 q41) :); have q43 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q18 q42
                                               (@Cash.Proof.both ℝ _ _ _ q39 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q14 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q11 _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q43 :)
                                             exact Classical.byContradiction q44)

lemma positive (hj : 0 < m.n j) : 0 < k := by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                               let q3 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
                                               have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q4
                                               have q6 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                               have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNatZero ℝ q2) q5 q6
                                               have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 98⟩) (⟨100, 0, 98⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                               have q10 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨100, 0, 98⟩) rfl) q9
                                               have q11 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                               have q12 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q2) (@Cash.Proof.normOne ℝ q2) q11
                                               have q13 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q14 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q12 q13
                                               have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast (m.n j))) q14 (@Cash.Proof.ajs ℝ _ _ _)
                                               have q16 := @Cash.Proof.sendGap ℝ q2 ℕ (Cash.embeddingNat ℝ) 0 (m.n j) rfl hj
                                               have q17 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 98⟩) (⟨0, 100, 98⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                               let q18 : ℝ := Cash.Proof.pre (Nat.cast (m.n j)) 1 Cash.Proof.eps
                                               have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 98⟩) (⟨100, 0, 98⟩) (@Cash.Proof.epsR ℝ q2 q18) rfl
                                               have q20 := Cash.Proof.mulL _ _ _ _ _ _ q17 q19 (@Cash.Proof.aj ℝ _ _ _)
                                               have q21 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.certify _ _ _ _ q15 q16) (@Cash.Proof.hpos ℝ q2 (⟨100, 0, 98⟩) rfl) q20
                                               have q22 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q10 q21 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                                               have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                               have q24 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q2 10)
                                               have q25 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                               have q26 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                               have q27 := Cash.Proof.invConst _ _ _ (Cash.Proof.powDouble _ _ _ _ q24 q25) q26
                                               have q28 := Cash.Proof.mLeaf _ _ _ (⟨99, 0, 0⟩) (⟨1, 0, 99⟩) (⟨99, 0, 99⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                               have q29 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 99) q27 q28
                                               have q30 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (Nat.cast 99) (10 ^ 2)) q29
                                               have q31 := Cash.Proof.mLeaf _ _ _ (⟨99, 0, 99⟩) (⟨1, 0, 0⟩) (⟨99, 0, 99⟩) (@Cash.Proof.epsL ℝ q2 q3) rfl
                                               have q32 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q2 99 2) q30) (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q31
                                               have q33 := @Cash.Proof.cLeaf ℝ q2 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast (m.n j))) q33
                                               have q35 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨99, 0, 99⟩ q3) (Cash.Proof.leaf ⟨0, 1, 0⟩ q18)
                                               have q36 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q32 q34 q35) (@shrinks k s m j)
                                               have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 98⟩) (⟨0, 100, 98⟩) (@Cash.Proof.epsR ℝ q2 q18) rfl
                                               have q38 := Cash.Proof.mLeaf _ _ _ (⟨99, 0, 99⟩) (⟨100, 0, 98⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q3) rfl
                                               have q39 := Cash.Proof.mulL _ _ _ _ _ _ q37 q38 (@Cash.Proof.aj ℝ _ _ _)
                                               have q40 := Cash.Proof.hmul _ _ _ _ _ q36 (@Cash.Proof.hpos ℝ q2 (⟨100, 0, 98⟩) rfl) q39
                                               have q41 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q22 q40 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q18 _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                                               have q42 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q44 := fun (q1 : ¬0 < k) => have q8 := (@Cash.Proof.sendCmp ℝ q2 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge k 0 (Cash.Proof.negLT _ _ _ q1) :);
                                                 have q43 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.certify _ _ _ _ q7 q8) q41 q42 :); (Cash.Proof.hfalse q43 :)
                                               exact Classical.byContradiction q44)

lemma share_pos (hj : 0 < m.n j) : 0 < s.val j := by (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                      let q3 := Cash.Proof.pre (s.val j) 1 Cash.Proof.eps
                                                      have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (s.val j)) q4
                                                      have q6 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                                      have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q5 q6
                                                      have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                      have q10 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps))
                                                      have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q9 q10
                                                      have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 (@Cash.Rules.natNonneg ℝ q2 k)
                                                      have q13 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)
                                                      have q14 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (s.val j) _ _ _ 1 q13) rfl
                                                      have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 49⟩) (⟨1, 0, 49⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                      have q16 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 49⟩) rfl) q15
                                                      have q17 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                      have q18 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q2) (@Cash.Proof.normOne ℝ q2) q17
                                                      have q19 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q20 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q18 q19
                                                      have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast (m.n j))) q20 (@Cash.Proof.ajs ℝ _ _ _)
                                                      have q22 := @Cash.Proof.sendGap ℝ q2 ℕ (Cash.embeddingNat ℝ) 0 (m.n j) rfl hj
                                                      have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 49⟩) (⟨0, 1, 49⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                      let q24 : ℝ := Cash.Proof.pre (Nat.cast (m.n j)) 1 Cash.Proof.eps
                                                      have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 49⟩) (⟨1, 0, 49⟩) (@Cash.Proof.epsR ℝ q2 q24) rfl
                                                      have q26 := Cash.Proof.mulL _ _ _ _ _ _ q23 q25 (@Cash.Proof.aj ℝ _ _ _)
                                                      have q27 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.certify _ _ _ _ q21 q22) (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 49⟩) rfl) q26
                                                      have q28 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q16 q27 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                                                      have q29 := Cash.Proof.mLeaf _ _ _ (⟨50, 0, 0⟩) (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q3) rfl
                                                      have q30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 50) (@Cash.Proof.normAtom ℝ q2 (s.val j)) q29
                                                      have q31 := Cash.Proof.mLeaf _ _ _ (⟨50, 0, 0⟩) (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (Cash.Proof.preL (s.val j) _ _ _ 1 q13) rfl
                                                      have q32 := Cash.Proof.normMul _ _ _ _ _ q30 (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q31
                                                      have q33 := @Cash.Proof.cLeaf ℝ q2 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast (m.n j))) q33
                                                      let q35 := Cash.Proof.pre (s.val j) 1 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)
                                                      have q36 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨50, 0, 0⟩ q35) (Cash.Proof.leaf ⟨0, 1, 0⟩ q24)
                                                      have q37 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q32 q34 q36) (@le k s m j)
                                                      have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 49⟩) (⟨0, 1, 49⟩) (@Cash.Proof.epsR ℝ q2 q24) rfl
                                                      have q39 := Cash.Proof.mLeaf _ _ _ (⟨50, 0, 0⟩) (⟨1, 0, 49⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q35) (@Eq.refl Bool true)
                                                      have q40 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 49⟩ q24) (Cash.Proof.leaf ⟨1, 0, 0⟩ q35)
                                                      have q41 := Cash.Proof.hmul _ _ _ _ _ q37 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 49⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q38 q39 q40)
                                                      have q42 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q28 q41 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q24 _ _ (@Eq.refl Bool true))
                                                        (@Cash.Proof.azl ℝ _ _))
                                                      have q43 := @Cash.Proof.cLeaf ℝ q2 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q45 := fun (q1 : ¬0 < s.val j) => have q8 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :);
                                                        have q44 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q8 q12 q14) q42 q43 :); (Cash.Proof.hfalse q44 :)
                                                      exact Classical.byContradiction q45)

set_option maxHeartbeats 4000000 in
lemma zero (ht : 32 ≤ t) (h : s.val j ≤ exp (-precision t k)) :
    m.n j = 0 := by
  by_contra! ne
  have : 0 < m.n j := by omega
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q3 := @Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)
   have q4 := @Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q5 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q6 := Cash.Proof.mLeaf _ _ _ (⟨50000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨50000, 0, 0⟩) q5 rfl
   have q7 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q8 := Cash.Proof.mLeaf _ _ _ (⟨232193, 0, 0⟩) (⟨1, 0, 0⟩) (⟨232193, 0, 0⟩) q7 rfl
   have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000, 0⟩) (⟨50000, 0, 0⟩) rfl
   have q10 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨232193, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q11 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q3 q4 (@Cash.Proof.hpos ℝ q2 (⟨25, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q6 q8 (Cash.Proof.left1 _ _ _ _ _ q9 q10) (@Eq.refl Bool true)
   have q12 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨232193, 0, 0⟩) (⟨1, 0, 232192⟩) (⟨1, 0, 0⟩) q12 rfl
   have q14 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨0, 50000, 0⟩) (⟨1, 0, 232192⟩) (⟨0, 50000, 232192⟩) q14 rfl
   have q16 := Cash.Proof.mulL _ _ _ _ _ _ q13 q15 (@Cash.Proof.aj ℝ _ _ _)
   have q17 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 232192⟩) rfl) q16 (Cash.L.packD _ _ q11)
   have q18 := @Cash.L.unpackD ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 50000, 232192⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q17
   have q19 := @Cash.Proof.hpos ℝ q2 (⟨100000000, 0, 69314718⟩) rfl
   have q20 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q21 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q22 := Cash.L.log2Upper _ _ q4 (Cash.Proof.left1 _ _ _ _ _ q20 q21)
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
   have q24 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q12 rfl
   have q25 := Cash.Proof.mulL _ _ _ _ _ _ q23 q24 (@Cash.Proof.aj ℝ _ _ _)
   have q26 := Cash.L.posScaleD _ _ _ 1 q19 q25 (Cash.L.packD _ _ q22)
   have q27 := @Cash.L.unpackD ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q26
   have q28 := @Cash.Proof.hpos ℝ q2 (⟨42603065354194777001819, 0, 893049999999⟩) rfl
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨42603065354194777001819, 0, 893049999999⟩) (⟨42603065354194777001819, 0, 893049999999⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨42603065354194777001819, 0, 893049999999⟩) (⟨0, 1229264605521802, 17860⟩) q12 rfl
   have q31 := Cash.Proof.mulL _ _ _ _ _ _ q29 q30 (@Cash.Proof.aj ℝ _ _ _)
   let q33 : ℝ := Cash.Proof.pre (Nat.cast (m.n j)) 1 Cash.Proof.eps
   let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
   let q35 := Cash.Proof.pre (Cash.L.Lg q34) 1 Cash.Proof.eps
   let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
   let q37 := Cash.Proof.pre (s.val j) 1 Cash.Proof.eps
   let q38 := Cash.Proof.pre (Nat.cast k) 1 q37
   let q39 := Cash.Proof.leaf ⟨50, 0, 0⟩ q38
   let q40 := Cash.Proof.pre (Cash.L.Lg q39) 1 Cash.Proof.eps
   let q41 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
   have q43 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q44 := Cash.Proof.left0 _ _ _ _ _ q43 (@Cash.Proof.azl ℝ q2 q34)
   have q45 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl)
   have q46 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q47 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q2) (@Cash.Proof.normOne ℝ q2) q46
   have q48 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q49 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q47 q48
   have q50 := @Cash.Proof.ajs ℝ q2 q34 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q51 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast (m.n j))) q49 q50
   have q52 := @Cash.Proof.sendGap ℝ q2 ℕ (Cash.embeddingNat ℝ) 0 (m.n j) rfl this
   have q53 := Cash.L.packD _ _ (Cash.Proof.certify _ _ _ _ q51 q52)
   have q54 := @Cash.Proof.cLeaf ℝ q2 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q55 := Cash.Proof.both _ _ _ _ _ _ _ q43 q54 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q56 := @Cash.Proof.cLeaf ℝ q2 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q57 := Cash.Proof.both _ _ _ _ _ _ _ q48 q56 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q58 := Cash.L.negD _ _ 6 q57 (Cash.L.negD _ _ 5 q55 q53)
   have q60 := fun (q42 : Cash.L.D q34 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q34) (@Cash.L.linkOne ℝ q2 Cash.L.Rules.realLaw) q44 (@Cash.Proof.azr ℝ q2 q36) _ 1 5 _ q42 q45 q58
     (@Cash.L.topD ℝ q2 q36) rfl
   have q61 := Cash.Proof.preR (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q37)
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨50, 0, 0⟩) (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) q61 rfl
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨50, 0, 0⟩) (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q37) rfl
   have q64 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 50) (@Cash.Proof.normAtom ℝ q2 (s.val j)) q63
   have q65 := Cash.Proof.normMul _ _ _ _ _ q64 (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q62
   have q66 := Cash.Proof.normSub _ _ _ _ _ q65 (@Cash.Proof.normNeg ℝ _ _ q34 _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast (m.n j))) q54) (@Cash.Proof.ajs ℝ _ q39 _)
   have q67 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q66 (@le k s m j)
   have q68 := @Cash.Proof.cLeaf ℝ q2 q38 (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) rfl
   let q69 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
   let q70 := Cash.Proof.leaf ⟨0, 50, 0⟩ q38
   have q71 := @Cash.Proof.both ℝ _ q69 q39 q34 q70 Cash.Proof.z Cash.Proof.z Cash.Proof.z q56 q68 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q72 := @Cash.Proof.cLeaf ℝ q2 q38 (⟨0, 50, 0⟩) (⟨50, 0, 0⟩) rfl
   have q73 := @Cash.Proof.both ℝ _ q34 q70 q69 q39 Cash.Proof.z Cash.Proof.z Cash.Proof.z q54 q72 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q74 := Cash.L.negD _ _ 6 q73 (Cash.L.negD _ _ 5 q71 (Cash.L.packD _ _ q67))
   have q75 := @Cash.Proof.left0 ℝ _ q69 q39 q34 Cash.Proof.z q39 q56 (@Cash.Proof.azl ℝ q2 q39)
   have q76 := @Cash.Proof.cLeaf ℝ q2 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q77 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
   have q78 := Cash.Proof.left0 _ _ _ _ _ q76 (@Cash.Proof.azl ℝ q2 q77)
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (⟨50, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q38) (@Eq.refl Bool true)
   let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
   have q81 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨50, 0, 0⟩) rfl) q79 (@Cash.L.topD ℝ q2 q80)
   have q82 := @Cash.Proof.cLeaf ℝ q2 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q83 := @Cash.Proof.cLeaf ℝ q2 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q84 := Cash.Proof.both _ _ _ _ _ _ _ q82 q83 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q86 := fun (q32 : Cash.L.D (Cash.Proof.node q36 q41) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q39) (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q34) q75 q78 _ _ 5 2 q81
     (Cash.L.refute _ _ q60) q74 (Cash.L.negD _ _ _ q84 q32) (@Eq.refl Bool true)
   have q87 := @Cash.L.unpackD ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q35) q77) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q84 (Cash.L.refute _ _ q86))
   have q88 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000, 0, 232192⟩) (⟨0, 50000, 232192⟩) (@Cash.Proof.epsR ℝ q2 q35) rfl
   have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50000, 0, 232192⟩) (⟨50000, 0, 232192⟩) (@Cash.Proof.epsR ℝ q2 q40) rfl
   have q90 := Cash.Proof.mulL _ _ _ _ _ _ q88 q89 (@Cash.Proof.aj ℝ _ _ _)
   have q91 := Cash.Proof.hmul _ _ _ _ _ q87 (@Cash.Proof.hpos ℝ q2 (⟨50000, 0, 232192⟩) rfl) q90
   have q92 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) (@Cash.Proof.normAtom ℝ q2 (log (Nat.cast k))) (@Cash.Proof.ajs ℝ _ _ _)
   let q93 := Cash.Proof.pre (log (Nat.cast k)) 1 Cash.Proof.eps
   have q94 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q93) rfl
   let q95 := Cash.Proof.pre t 1 Cash.Proof.eps
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q95) rfl
   have q97 := Cash.Proof.mulR _ _ _ _ _ _ q94 q96 (@Cash.Proof.aj ℝ _ _ _)
   have q98 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 100) q92 q97
   have q99 := @Cash.Proof.cLeaf ℝ q2 q93 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
   have q100 := @Cash.Proof.cLeaf ℝ q2 q95 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
   have q101 := Cash.Proof.both _ _ _ _ _ _ _ q99 q100 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   let q102 := rexp (-precision t k)
   let q103 := Cash.Proof.pre (log q102) 1 Cash.Proof.eps
   have q104 := @Cash.Proof.cLeaf ℝ q2 q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q105 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (log q102)) q104
   let q106 := Cash.Proof.leaf ⟨0, 1, 0⟩ q103
   have q107 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 100, 0⟩ q93) (Cash.Proof.leaf ⟨0, 100, 0⟩ q95)) q106
   have q108 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q98 q101) q105 q107
   have q109 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q108 (And.right (Cash.L.Rules.exp (-precision t k)))
   have q110 := @Cash.Proof.cLeaf ℝ q2 q103 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q111 := @Cash.Proof.cLeaf ℝ q2 q93 (⟨0, 100, 0⟩) (⟨100, 0, 0⟩) rfl
   have q112 := @Cash.Proof.cLeaf ℝ q2 q95 (⟨0, 100, 0⟩) (⟨100, 0, 0⟩) rfl
   have q113 := Cash.Proof.both _ _ _ _ _ _ _ q111 q112 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q114 := Cash.Proof.both _ _ _ _ _ _ _ q110 q113 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   let q115 := Cash.Proof.leaf ⟨1, 0, 0⟩ q103
   have q116 := @Cash.L.unpackD ℝ q2 (Cash.Proof.node q115 (Cash.Proof.node (Cash.Proof.leaf ⟨100, 0, 0⟩ q93) (Cash.Proof.leaf ⟨100, 0, 0⟩ q95))) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q114 (Cash.L.packD _ _ q109))
   have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 50000, 232192⟩) (⟨0, 50000, 232192⟩) (@Cash.Proof.epsR ℝ q2 q103) (@Eq.refl Bool true)
   have q118 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨0, 50000, 232192⟩) (⟨0, 5000000, 232192⟩) (@Cash.Proof.epsR ℝ q2 q93) rfl
   have q119 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨0, 50000, 232192⟩) (⟨0, 5000000, 232192⟩) (@Cash.Proof.epsR ℝ q2 q95) rfl
   have q120 := Cash.Proof.mulL _ _ _ _ _ _ q118 q119 (@Cash.Proof.aj ℝ _ _ _)
   let q121 := Cash.Proof.leaf ⟨0, 50000, 232192⟩ q103
   let q122 := Cash.Proof.leaf ⟨0, 5000000, 232192⟩ q93
   have q123 := @Cash.Proof.aj ℝ q2 q121 (Cash.Proof.node q122 (Cash.Proof.leaf ⟨0, 5000000, 232192⟩ q95))
   have q124 := Cash.Proof.heqMul _ _ _ q116 (Cash.Proof.mulL _ _ _ _ _ _ q117 q120 q123)
   have q125 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q91 q124 (@Cash.Proof.both ℝ _ _ _ q121 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q121) (@Cash.Proof.right1 ℝ _ q122 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ q122 _))
     (@Cash.Proof.aj ℝ _ _ _))
   let q127 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨50, 0, 0⟩ q37)) 1 Cash.Proof.eps
   let q128 := Cash.Proof.leaf ⟨1, 0, 0⟩ q127
   let q129 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
   let q130 := Cash.Proof.pre (Cash.L.Lg q129) 1 Cash.Proof.eps
   let q131 := Cash.Proof.leaf ⟨0, 1, 0⟩ q130
   let q132 := Cash.Proof.node q128 (Cash.Proof.node q131 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
   have q133 := @Cash.Proof.cLeaf ℝ q2 q130 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q134 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q135 := Cash.Proof.both _ _ _ _ _ _ _ q20 q134 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q136 := Cash.Proof.both _ _ _ _ _ _ _ q133 q135 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q137 := Cash.Proof.left1 _ _ _ _ _ q136 (@Cash.Proof.azr ℝ q2 q128)
   have q138 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨25, 0, 0⟩) (⟨50, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
   have q139 := Cash.L.assemble _ _ _ _ _ _ q4 q3 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨25, 0, 0⟩) rfl) q138 (@Cash.Proof.aj ℝ _ _ _)
   have q140 := @Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨50, 0, 0⟩ q37)
   let q141 := Cash.Proof.leaf ⟨1, 0, 0⟩ q130
   have q142 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q141
   have q143 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q139 (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q129) q140 q63 q142 q137
   have q144 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (⟨50, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q37) rfl
   have q146 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
   let q148 : ℝ := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)
   have q149 := Cash.Proof.left0 _ _ _ _ _ q43 (@Cash.Proof.azl ℝ q2 q148)
   have q150 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q151 := Cash.Proof.both _ _ _ _ _ _ _ q48 q150 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q152 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q153 := Cash.Proof.both _ _ _ _ _ _ _ q43 q152 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q154 := Cash.L.packD _ _ (@Cash.Proof.certify ℝ _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q148 _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q49 (@Cash.Proof.ajs ℝ _ q148 _)) (@Cash.Proof.sendGap ℝ _ ℕ _ _ k (@Eq.refl Bool true)
     (@positive k s j m this)))
   have q155 := Cash.L.negD _ _ 6 q151 (Cash.L.negD _ _ 5 q153 q154)
   have q157 := fun (q147 : Cash.L.D q148 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ q148 _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) (@Cash.Proof.normAtom ℝ q2 (log (Nat.cast k))))
     (@Cash.L.linkOne ℝ q2 Cash.L.Rules.realLaw) q149 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q147 q45 q155 (@Cash.L.topD ℝ _ _) rfl
   have q161 := fun (q158 : Cash.L.D q80 6) => have q159 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨50, 0, 0⟩) rfl) q79 q158 :);
     (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q39) (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q34) q75 q78 _ _ 5 7 q159 (Cash.L.refute _ _ q60) q74 (@Cash.L.negD ℝ _ _ _ 7 q84
        (@Cash.L.topD ℝ _ _)) rfl :)
   have q163 := fun (q145 : Cash.L.D q129 6) => Cash.L.Product.conflict _ _ _ q146 _ _ _ q145 (Cash.L.refute _ _ q157) (Cash.L.refute _ _ q161) (@Eq.refl Bool true)
   have q164 := @Cash.L.weaken ℝ _ q129 1 3 rfl (Cash.L.refute _ _ q163)
   have q165 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨50, 0, 0⟩) rfl) q144 q164
   have q166 := fun (q126 : Cash.L.D q132 3) => Cash.L.orClash _ _ _ _ q143 q165 q126
   have q167 := @Cash.L.unpackD ℝ q2 q132 Cash.Proof.Kind.eq (Cash.L.refute _ _ q166)
   have q168 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 50000, 232192⟩) (⟨0, 50000, 232192⟩) (@Cash.Proof.epsR ℝ q2 q127) (@Eq.refl Bool true)
   have q169 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 50000, 232192⟩) (⟨50000, 0, 232192⟩) (@Cash.Proof.epsR ℝ q2 q130) (@Eq.refl Bool true)
   have q170 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 50000, 232192⟩) (⟨50000, 0, 232192⟩) q12 rfl
   have q171 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 50000, 232192⟩) (⟨50000, 0, 232192⟩) q14 rfl
   have q172 := Cash.Proof.mulL _ _ _ _ _ _ q170 q171 (@Cash.Proof.aj ℝ _ _ _)
   let q173 := Cash.Proof.leaf ⟨50000, 0, 232192⟩ q130
   have q174 := @Cash.Proof.aj ℝ q2 q173 (Cash.Proof.node (Cash.Proof.leaf ⟨50000, 0, 232192⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨50000, 0, 232192⟩ (Cash.Proof.pre
     (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   let q175 := Cash.Proof.leaf ⟨0, 50000, 232192⟩ q127
   have q176 := @Cash.Proof.aj ℝ q2 q175 (Cash.Proof.node q173 (Cash.Proof.node (Cash.Proof.leaf ⟨50000, 0, 232192⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨50000, 0, 232192⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
   have q177 := Cash.Proof.mulL _ _ _ _ _ _ q168 (Cash.Proof.mulL _ _ _ _ _ _ q169 q172 q174) q176
   have q178 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q125 (Cash.Proof.heqMul _ _ _ q167 q177) (@Cash.Proof.both ℝ _ _ _ q175 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q175) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q179 := @Cash.Proof.aLeaf ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1229264605521802, 17860⟩) (⟨50000, 0, 232192⟩) (⟨0, 15980439871733426, 232192⟩) rfl
   have q180 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 15980439871733426, 232192⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨50000, 0, 232192⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q181 := @Cash.Proof.aj ℝ q2 q173 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 15980439871733426, 232192⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨50000, 0, 232192⟩
     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q182 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q179 q180) q181
   let q183 := Cash.Proof.node q173 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 15980439871733426, 232192⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨50000, 0, 232192⟩
     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   let q184 := Cash.Proof.node q122 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 5000000, 232192⟩ q95) (Cash.Proof.leaf ⟨50000, 0, 232192⟩ q40))
   have q185 := Cash.Proof.right0 _ _ _ _ _ q182 (@Cash.Proof.aj ℝ q2 q183 q184)
   let q186 := Cash.Proof.leaf ⟨0, 50000, 232192⟩ q35
   let q187 := Cash.Proof.node (Cash.Proof.node q186 q121) q175
   have q188 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨42603065354194777001819, 0, 893049999999⟩ Cash.Proof.eps) q187
   have q189 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨42603065354194777001819, 0, 893049999999⟩ Cash.Proof.eps) q187) (Cash.Proof.node q183 q184)
   have q190 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q27 q28 q31) q178 (Cash.Proof.both _ _ _ _ _ _ _ q188 q185 q189)
   let q192 := Cash.Proof.node q115 q131
   have q193 := @Cash.Proof.left0 ℝ _ q106 q141 q115 Cash.Proof.z q141 q110 (@Cash.Proof.azl ℝ q2 q141)
   have q194 := @Cash.Proof.cLeaf ℝ q2 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q195 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (s.val j)) q194
   let q196 := Cash.Proof.pre q102 1 Cash.Proof.eps
   let q197 := Cash.Proof.leaf ⟨1, 0, 0⟩ q196
   have q198 := @Cash.Proof.ajs ℝ q2 q197 (Cash.Proof.leaf ⟨0, 1, 0⟩ q37)
   have q199 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q102) q195 q198
   have q200 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q199 h
   have q201 := @Cash.Proof.cLeaf ℝ q2 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q202 := @Cash.Proof.cLeaf ℝ q2 q196 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q203 := Cash.Proof.leaf ⟨0, 1, 0⟩ q196
   have q204 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q37) q197 q129 q203 Cash.Proof.z Cash.Proof.z Cash.Proof.z q201 q202 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q205 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q2 q102) (@Cash.Proof.normAtom ℝ q2 (log q102))
   have q206 := @Cash.Proof.cLeaf ℝ q2 q196 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q207 := @Cash.Proof.left1 ℝ _ q129 q203 q197 Cash.Proof.z q129 q206 (@Cash.Proof.azr ℝ q2 q129)
   have q208 := Cash.Proof.both _ _ _ _ _ _ _ q104 q133 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q210 := fun (q191 : Cash.L.D q192 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q129) q205 q207 q193 _ _ 6 1 (Cash.L.refute _ _ q163) (@Cash.L.topD ℝ q2 q197) (Cash.L.negD _ _ 5 q204
     (Cash.L.packD _ _ q200)) (Cash.L.negD _ _ _ q208 q191) (@Eq.refl Bool true)
   have q211 := @Cash.L.unpackD ℝ q2 q192 Cash.Proof.Kind.ge (Cash.L.refute _ _ q210)
   have q212 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50000, 0, 232192⟩) (⟨50000, 0, 232192⟩) (@Cash.Proof.epsR ℝ q2 q103) rfl
   have q213 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000, 0, 232192⟩) (⟨0, 50000, 232192⟩) (@Cash.Proof.epsR ℝ q2 q130) rfl
   let q214 := Cash.Proof.leaf ⟨50000, 0, 232192⟩ q103
   let q215 := Cash.Proof.leaf ⟨0, 50000, 232192⟩ q130
   have q216 := Cash.Proof.mulL _ _ _ _ _ _ q212 q213 (@Cash.Proof.aj ℝ q2 q214 q215)
   have q217 := Cash.Proof.hmul _ _ _ _ _ q211 (@Cash.Proof.hpos ℝ q2 (⟨50000, 0, 232192⟩) rfl) q216
   have q218 := @Cash.Proof.hpos ℝ q2 (⟨50000000, 0, 34657358⟩) rfl
   have q219 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q220 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q221 := Cash.L.log2Lower _ _ q4 (Cash.Proof.left0 _ _ _ _ _ q219 q220)
   have q222 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q223 := Cash.Proof.both _ _ _ _ _ _ _ q219 q222 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q224 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
   have q225 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q12 rfl
   have q226 := Cash.Proof.mulL _ _ _ _ _ _ q224 q225 (@Cash.Proof.aj ℝ _ _ _)
   have q227 := Cash.L.posScaleD _ _ _ 2 q218 q226 (Cash.L.negD _ _ 1 q223 (Cash.L.packD _ _ q221))
   have q228 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q229 := Cash.Proof.both _ _ _ _ _ _ _ q48 q228 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q230 := @Cash.L.unpackD ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q229 q227)
   have q231 := @Cash.Proof.hpos ℝ q2 (⟨553839841604532101023647, 0, 11609649999999⟩) rfl
   have q232 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨553839841604532101023647, 0, 11609649999999⟩) (⟨0, 553839841604532101023647, 11609649999999⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
   have q233 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨553839841604532101023647, 0, 11609649999999⟩) (⟨15980439871501233, 0, 232192⟩) q12 rfl
   have q234 := Cash.Proof.mulL _ _ _ _ _ _ q232 q233 (@Cash.Proof.aj ℝ _ _ _)
   have q237 := fun (q235 : Cash.L.D q36 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q34) (@Cash.L.linkOne ℝ q2 Cash.L.Rules.realLaw) q44 (@Cash.Proof.azr ℝ q2 q36) _ 1 5 _
     (@Cash.L.topD ℝ q2 q34) q45 q58 q235 rfl
   have q238 := @Cash.L.unpackD ℝ q2 q36 Cash.Proof.Kind.ge (Cash.L.refute _ _ q237)
   have q239 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50000, 0, 232192⟩) (⟨50000, 0, 232192⟩) (@Cash.Proof.epsR ℝ q2 q35) rfl
   have q240 := Cash.Proof.hmul _ _ _ _ _ q238 (@Cash.Proof.hpos ℝ q2 (⟨50000, 0, 232192⟩) rfl) q239
   have q241 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q230 q231 q234) q240 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q242 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q217 q241 (@Cash.Proof.both ℝ _ q214 q215 _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q214 _ _ (@Cash.Proof.ajs ℝ _ q214 _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ q215 _) (@Cash.Proof.aj ℝ _ _ _))
   let q244 := Cash.Proof.leaf ⟨1, 0, 0⟩ q93
   let q245 := Cash.Proof.node q128 (Cash.Proof.node q244 q41)
   have q246 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) (@Cash.Proof.normAtom ℝ q2 (log (Nat.cast k)))
   have q247 := @Cash.Proof.cLeaf ℝ q2 q127 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q248 := @Cash.Proof.cLeaf ℝ q2 q93 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q249 := Cash.Proof.left0 _ _ _ _ _ q248 (@Cash.Proof.azl ℝ q2 q77)
   have q250 := Cash.Proof.both _ _ _ _ _ _ _ q247 q249 (@Cash.Proof.azl ℝ q2 q77)
   have q251 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q140 q246 (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q39) q62 (@Cash.Proof.aj ℝ q2 q128 q244) q250
   have q252 := @Cash.L.weaken ℝ _ q80 1 3 rfl (Cash.L.refute _ _ q161)
   have q253 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨50, 0, 0⟩) rfl) q79 q252
   have q254 := @Cash.Proof.cLeaf ℝ q2 q127 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q255 := @Cash.Proof.cLeaf ℝ q2 q93 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q256 := Cash.Proof.both _ _ _ _ _ _ _ q255 q83 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q257 := Cash.Proof.both _ _ _ _ _ _ _ q254 q256 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q259 := fun (q243 : Cash.L.D q245 3) => Cash.L.orClash _ _ _ _ q251 q253 (Cash.L.negD _ _ _ q257 q243)
   have q260 := @Cash.L.unpackD ℝ q2 q245 Cash.Proof.Kind.eq (Cash.L.refute _ _ q259)
   have q261 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50000, 0, 232192⟩) (⟨50000, 0, 232192⟩) (@Cash.Proof.epsR ℝ q2 q127) rfl
   have q262 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50000, 0, 232192⟩) (⟨50000, 0, 232192⟩) (@Cash.Proof.epsR ℝ q2 q93) rfl
   have q263 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000, 0, 232192⟩) (⟨0, 50000, 232192⟩) (@Cash.Proof.epsR ℝ q2 q40) rfl
   have q264 := Cash.Proof.mulL _ _ _ _ _ _ q262 q263 (@Cash.Proof.aj ℝ _ _ _)
   let q265 := Cash.Proof.leaf ⟨50000, 0, 232192⟩ q127
   let q266 := Cash.Proof.leaf ⟨0, 50000, 232192⟩ q40
   have q267 := @Cash.Proof.aj ℝ q2 q265 (Cash.Proof.node (Cash.Proof.leaf ⟨50000, 0, 232192⟩ q93) q266)
   have q268 := Cash.Proof.heqMul _ _ _ q260 (Cash.Proof.mulL _ _ _ _ _ _ q261 q264 q267)
   have q269 := @Cash.Proof.cLeaf ℝ q2 q95 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
   have q270 := Cash.Proof.both _ _ _ _ _ _ _ q48 q269 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q271 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q272 := @Cash.Proof.cLeaf ℝ q2 q95 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q273 := Cash.Proof.both _ _ _ _ _ _ _ q271 q272 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q274 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   have q275 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 32) q274
   have q276 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q95) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
   have q277 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q275 q276
   have q278 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q277 ht
   have q279 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
   have q280 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q2 q95) rfl
   have q281 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 31⟩ q95)
   have q282 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q279 q280 q281) (Cash.L.negD _ _ 5 q273 (Cash.L.packD _ _ q278))
   have q283 := @Cash.L.unpackD ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q95)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q270 q282)
   have q284 := @Cash.Proof.hpos ℝ q2 (⟨160000000, 0, 232192⟩) rfl
   have q285 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨160000000, 0, 232192⟩) (⟨0, 160000000, 232192⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
   have q286 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨160000000, 0, 232192⟩) (⟨5000000, 0, 232192⟩) (@Cash.Proof.epsR ℝ q2 q95) rfl
   let q287 := Cash.Proof.leaf ⟨5000000, 0, 232192⟩ q95
   have q288 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 160000000, 232192⟩ Cash.Proof.eps) q287
   have q289 := Cash.Proof.hmul _ _ _ _ _ q283 q284 (Cash.Proof.mulL _ _ _ _ _ _ q285 q286 q288)
   have q292 := fun (q290 : Cash.L.D q244 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q246 (@Cash.L.linkOne ℝ q2 Cash.L.Rules.realLaw) q149 (@Cash.Proof.azr ℝ q2 q244) _ 1 5 _ (@Cash.L.topD ℝ q2 q148) q45 q155 q290 rfl
   have q293 := @Cash.L.unpackD ℝ q2 q244 Cash.Proof.Kind.ge (Cash.L.refute _ _ q292)
   have q294 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4950000, 0, 232192⟩) (⟨4950000, 0, 232192⟩) (@Cash.Proof.epsR ℝ q2 q93) rfl
   have q295 := Cash.Proof.hmul _ _ _ _ _ q293 (@Cash.Proof.hpos ℝ q2 (⟨4950000, 0, 232192⟩) rfl) q294
   have q296 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q289 q295 (@Cash.Proof.left1 ℝ _ _ q287 _ _ _ (@Cash.Proof.ajs ℝ _ q287 _) (@Cash.Proof.aj ℝ _ _ _))
   have q297 := @Cash.Proof.ajs ℝ q2 q265 (Cash.Proof.leaf ⟨0, 160000000, 232192⟩ Cash.Proof.eps)
   have q298 := @Cash.Proof.aLeaf ℝ q2 q93 (⟨50000, 0, 232192⟩) (⟨4950000, 0, 232192⟩) (⟨5000000, 0, 232192⟩) rfl
   let q299 := Cash.Proof.leaf ⟨5000000, 0, 232192⟩ q93
   let q300 := Cash.Proof.node q287 q266
   have q301 := Cash.Proof.both _ _ _ _ _ _ _ q298 (@Cash.Proof.ajs ℝ q2 q266 q287) (@Cash.Proof.aj ℝ q2 q299 q300)
   let q302 := Cash.Proof.node q299 q300
   have q303 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 160000000, 232192⟩ Cash.Proof.eps) q265) q302
   have q304 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q268 q296 (Cash.Proof.both _ _ _ _ _ _ _ q297 q301 q303)
   have q305 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨0, 553839841604532101023647, 11609649999999⟩) (⟨0, 160000000, 232192⟩) (⟨0, 42603065354194777001819, 893049999999⟩) rfl
   let q306 := Cash.Proof.leaf ⟨50000, 0, 232192⟩ q35
   let q307 := Cash.Proof.node q306 q214
   let q308 := Cash.Proof.node q307 q265
   have q309 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 42603065354194777001819, 893049999999⟩ Cash.Proof.eps) q308
   have q310 := Cash.Proof.both _ _ _ _ _ _ _ q305 (@Cash.Proof.aj ℝ q2 q307 q265) q309
   let q311 := Cash.Proof.node q215 (Cash.Proof.leaf ⟨15980439871501233, 0, 232192⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q312 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 42603065354194777001819, 893049999999⟩ Cash.Proof.eps) q308) (Cash.Proof.node q311 q302)
   have q313 := Cash.Proof.both _ _ _ _ _ _ _ q310 (@Cash.Proof.aj ℝ q2 q311 q302) q312
   have q314 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q242 q304 q313
   have q315 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨42603065354194777001819, 0, 893049999999⟩) (⟨0, 42603065354194777001819, 893049999999⟩) rfl
   have q316 := @Cash.Proof.cLeaf ℝ q2 q35 (⟨0, 50000, 232192⟩) (⟨50000, 0, 232192⟩) rfl
   have q317 := @Cash.Proof.cLeaf ℝ q2 q103 (⟨0, 50000, 232192⟩) (⟨50000, 0, 232192⟩) rfl
   have q318 := @Cash.Proof.both ℝ _ q186 q121 q306 q214 Cash.Proof.z Cash.Proof.z Cash.Proof.z q316 q317 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q319 := @Cash.Proof.cLeaf ℝ q2 q127 (⟨0, 50000, 232192⟩) (⟨50000, 0, 232192⟩) rfl
   have q320 := @Cash.Proof.both ℝ _ (Cash.Proof.node q186 q121) q175 q307 q265 Cash.Proof.z Cash.Proof.z Cash.Proof.z q318 q319 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q321 := Cash.Proof.both _ _ _ _ _ _ _ q315 q320 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q322 := @Cash.Proof.cLeaf ℝ q2 q130 (⟨50000, 0, 232192⟩) (⟨0, 50000, 232192⟩) rfl
   have q323 := @Cash.Proof.aLeaf ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 15980439871733426, 232192⟩) (⟨15980439871501233, 0, 232192⟩) (⟨0, 1, 0⟩) rfl
   have q324 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨50000, 0, 232192⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q325 := @Cash.Proof.azl ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨50000, 0, 232192⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q326 := Cash.Proof.both _ _ _ _ _ _ _ q322 (Cash.Proof.left0 _ _ _ _ _ q323 q324) q325
   have q327 := @Cash.Proof.cLeaf ℝ q2 q93 (⟨0, 5000000, 232192⟩) (⟨5000000, 0, 232192⟩) rfl
   have q328 := @Cash.Proof.cLeaf ℝ q2 q95 (⟨0, 5000000, 232192⟩) (⟨5000000, 0, 232192⟩) rfl
   have q329 := @Cash.Proof.cLeaf ℝ q2 q40 (⟨50000, 0, 232192⟩) (⟨0, 50000, 232192⟩) rfl
   have q330 := Cash.Proof.both _ _ _ _ _ _ _ q328 q329 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q331 := Cash.Proof.both _ _ _ _ _ _ _ q327 q330 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q332 := @Cash.Proof.azr ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨50000, 0, 232192⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q333 := Cash.Proof.both _ _ _ _ _ _ _ q321 (Cash.Proof.both _ _ _ _ _ _ _ q326 q331 q332) q325
   have q334 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q190 q314 q333
   have q335 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q18 q334 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q222 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z))
   exact Classical.byContradiction (fun (q1 : ¬False) => Cash.Proof.hfalse q335))

set_option maxHeartbeats 4000000 in
lemma center (hj : 0 < m.n j) {a} (ha : Center k a) :
    Center (m.n j) (a + log (s.val j)) := by
  have hk := m.positive hj
  have hs := m.share_pos hj
  have h : |log (s.val j * k) - log (m.n j)| ≤ 200 / (m.n j) :=
    log_bound (by (set_option backward.isDefEq.respectTransparency false in
                   let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                   have q3 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)
                   have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (s.val j) _ _ _ 1 q3) rfl
                   have q5 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (s.val j)) (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q4
                   have q6 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (s.val j) 1 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q5 q6) (@Cash.Proof.azl ℝ _ _)
                   have q9 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (s.val j)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ _ _))
                     (@Cash.Proof.azr ℝ _ _)) hs
                   have q10 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                   have q11 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q2) (@Cash.Proof.normOne ℝ q2) q10
                   have q12 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q13 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q11 q12
                   have q14 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                   have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q13 q14
                   have q16 := @Cash.Proof.sendGap ℝ q2 ℕ (Cash.embeddingNat ℝ) 0 k rfl hk
                   have q17 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps))
                   have q18 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q15 q16) (Cash.Proof.right0 _ _ _ _ _ q12 q17)
                   have q19 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q9 q18 q4
                   have q21 := fun (q1 : ¬0 < s.val j * Nat.cast k) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :); have q20 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q19
                     (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) :); (Cash.Proof.hfalse q20 :)
                   exact Classical.byContradiction q21)) (by (set_option backward.isDefEq.respectTransparency false in
                                                              let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                              have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast (m.n j)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast (m.n j))) q3
                                                              have q5 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (m.n j)) 1 Cash.Proof.eps))
                                                              have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q4 q5
                                                              have q8 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                              have q9 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q2) (@Cash.Proof.normOne ℝ q2) q8
                                                              have q10 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q11 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q9 q10
                                                              have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast (m.n j))) q11 (@Cash.Proof.ajs ℝ _ _ _)
                                                              have q13 := @Cash.Proof.sendGap ℝ q2 ℕ (Cash.embeddingNat ℝ) 0 (m.n j) rfl hj
                                                              have q14 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q12 q13) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q10 (@Cash.Proof.azl ℝ _ _))
                                                              have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast (m.n j)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q17 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast (m.n j)))) => have q7 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 (Cash.Proof.negLT _ _ _ q1) :);
                                                                have q16 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q14 q15 :); (Cash.Proof.hfalse q16 :)
                                                              exact Classical.byContradiction q17)) (by 
                                      (set_option backward.isDefEq.respectTransparency false in
                                       let q2 : ℝ := Nat.cast (m.n j)
                                       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 198)
                                       let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                       have q5 := @Cash.Proof.normAtom ℝ q4 (|q2 - s.val j * Nat.cast k|)
                                       have q6 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre |q2 - s.val j * Nat.cast k| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q7 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |q2 - s.val j * Nat.cast k| 1 Cash.Proof.eps))
                                       have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 4) (Cash.Proof.normNeg _ _ _ q5 q6) q7
                                       have q9 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ q8 (@close k s m j)
                                       have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨196, 0, 0⟩) (⟨196, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                       have q11 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨196, 0, 0⟩) rfl) q10
                                       have q12 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)
                                       have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (s.val j) _ _ _ 1 q12) rfl
                                       have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (s.val j)) (@Cash.Proof.normAtom ℝ q4 (Nat.cast k)) q13
                                       have q15 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q15
                                       have q17 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (s.val j) 1 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                       have q18 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)
                                       have q19 := Cash.Proof.mLeaf _ _ _ (⟨200, 0, 0⟩) (⟨1, 0, 0⟩) (⟨200, 0, 0⟩) q18 rfl
                                       have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 200) (@Cash.Proof.normAtom ℝ q4 (q2⁻¹)) q19
                                       have q21 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)
                                       have q22 := Cash.Proof.mLeaf _ _ _ (⟨200, 0, 0⟩) (⟨1, 0, 0⟩) (⟨200, 0, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q21) rfl
                                       have q23 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 200 q2) q20) (@Cash.Proof.normAtom ℝ q4 q2) q22
                                       have q24 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)) (⟨200, 0, 0⟩) (⟨0, 200, 0⟩) rfl
                                       have q25 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q14 q16 q17) (Cash.Proof.normNeg _ _ _ q23 q24) (@Cash.Proof.ajs ℝ _ _ _)
                                       have q29 := fun (q27 : q2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q2 _ _ _ (@Cash.Proof.normZero ℝ _) q16 (@Cash.Proof.azl ℝ _ _)) q27
                                       have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q18) rfl
                                       have q32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 (q2⁻¹)) q31
                                       have q33 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (Cash.Proof.normNeg _ _ _ q32 q33) (@Cash.Proof.aj ℝ _ _ _)
                                       have q36 := fun (q30 : q2 * q2⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q34 q30
                                       have q37 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 q2))
                                       have q39 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                       have q40 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q4) (@Cash.Proof.normOne ℝ q4) q39
                                       have q41 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q42 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q40 q41
                                       have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q42 (@Cash.Proof.ajs ℝ _ _ _)
                                       have q44 := @Cash.Proof.sendGap ℝ q4 ℕ (Cash.embeddingNat ℝ) 0 (m.n j) rfl hj
                                       have q45 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q43 q44) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q41 (@Cash.Proof.azl ℝ _ _))
                                       have q46 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q48 := fun (q38 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))) => have q47 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q38 q45 q46 :);
                                         (Cash.Proof.hfalse q47 :)
                                       have q49 := Or.resolve_left (Or.imp q29 q36 (And.right (And.right q37))) q48
                                       have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 200, 0⟩) (⟨0, 200, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                       have q51 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre q2 1 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps))
                                       have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 200, 0⟩) (⟨200, 0, 0⟩) q51 (@Eq.refl Bool true)
                                       have q53 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 200, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨200, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)))
                                       have q54 := Cash.Proof.heqMul _ _ _ q49 (Cash.Proof.mulL _ _ _ _ _ _ q50 q52 q53)
                                       have q55 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (s.val j) 1 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q56 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (s.val j) 1 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)))
                                       have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (Cash.Proof.normNeg _ _ _ q14 q55) q56
                                       have q58 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (s.val j) 1 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q59 := Cash.Proof.both _ _ _ _ _ _ _ q58 q15 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                       have q60 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q57 q59) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q55 q46 (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
                                       have q61 := Cash.Proof.normSub _ _ _ _ _ q5 q60 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                       have q62 := @Cash.Rules.abs_rule ℝ q4 (q2 - s.val j * Nat.cast k)
                                       have q63 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q61 (And.left (And.right (And.right q62)))
                                       have q64 := Cash.Proof.hadd _ _ _ _ _ q54 q63 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                       have q65 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)) (⟨0, 200, 0⟩) (⟨200, 0, 0⟩) rfl
                                       have q66 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |q2 - s.val j * Nat.cast k| 1 Cash.Proof.eps))
                                       have q67 := Cash.Proof.both _ _ _ _ _ _ _ q55 (Cash.Proof.right0 _ _ _ _ _ q46 q66) q66
                                       have q68 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 200, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |q2 - s.val j * Nat.cast k| 1 Cash.Proof.eps))
                                       have q69 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q65 q67 q66) q68
                                       have q71 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨196, 0, 0⟩) (⟨0, 200, 0⟩) (⟨0, 4, 0⟩) rfl
                                       have q72 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 4, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |q2 - s.val j * Nat.cast k| 1 Cash.Proof.eps))
                                       have q75 := fun (q1 : ¬s.val j * Nat.cast k - q2 ≤ 200 / q2 * q2) => have q26 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                         have q70 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q26 q64 q69 :); have q73 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q11 q70 (Cash.Proof.right0 _ _ _ _ _ q71 q72) :);
                                         have q74 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q73 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _
                                         (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q74 :)
                                       exact Classical.byContradiction q75))
      (by (set_option backward.isDefEq.respectTransparency false in
           let q2 : ℝ := Nat.cast (m.n j)
           let q3 := s.val j
           let q4 := q2 - q3 * Nat.cast k
           have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 198)
           let q6 := 200 / q2 * (q3 * Nat.cast k)
           let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
           let q8 := |q4|
           let q9 := Cash.Proof.pre q8 1 Cash.Proof.eps
           have q10 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q8) q10
           have q12 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
           have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 4) q11 q12
           have q14 := @Cash.Proof.certify _ q7 Cash.Proof.Kind.ge _ _ _ q13 (@close k s m j)
           have q15 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre q3 1 Cash.Proof.eps)
           have q16 := Cash.Proof.mLeaf _ _ _ (⟨50, 0, 0⟩) (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) q15 rfl
           have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 50) (@Cash.Proof.normAtom ℝ q7 q3) q16
           have q18 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)
           have q19 := Cash.Proof.mLeaf _ _ _ (⟨50, 0, 0⟩) (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q18) rfl
           have q20 := Cash.Proof.normMul _ _ _ _ _ q17 (@Cash.Proof.normAtom ℝ q7 (Nat.cast k)) q19
           let q21 := Cash.Proof.pre q2 1 Cash.Proof.eps
           have q22 := @Cash.Proof.cLeaf ℝ q7 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q22
           let q24 := Cash.Proof.pre q3 1 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)
           let q25 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
           have q26 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨50, 0, 0⟩ q24) q25
           have q27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q20 q23 q26) (@le k s m j)
           have q28 := Cash.Proof.mLeaf _ _ _ (⟨50, 0, 0⟩) (⟨1, 0, 49⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q24) (@Eq.refl Bool true)
           have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 49⟩) (⟨0, 1, 49⟩) (@Cash.Proof.epsR ℝ q7 q21) rfl
           let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
           have q31 := @Cash.Proof.aj ℝ q7 q30 (Cash.Proof.leaf ⟨0, 1, 49⟩ q21)
           have q32 := Cash.Proof.hmul _ _ _ _ _ q27 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 49⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q28 q29 q31)
           let q34 := q2⁻¹
           have q36 := fun (q33 : 0 < q34) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q34 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q34) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
             (@Cash.Proof.azr ℝ _ _)) q33
           have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q23 (@Cash.Proof.azl ℝ q7 q25)
           have q40 := fun (q37 : q2 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q38 q37
           have q41 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 q2))
           have q43 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
           have q44 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q7) (@Cash.Proof.normOne ℝ q7) q43
           have q45 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q46 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q44 q45
           have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q46 (@Cash.Proof.ajs ℝ _ _ _)
           have q48 := @Cash.Proof.sendGap ℝ q7 ℕ (Cash.embeddingNat ℝ) 0 (m.n j) rfl hj
           have q49 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q47 q48) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q45 (@Cash.Proof.azl ℝ _ _))
           have q50 := @Cash.Proof.cLeaf ℝ q7 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q52 := fun (q42 : Cash.Proof.Holds Cash.Proof.Kind.ge q25) => have q51 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q42 q49 q50 :); (Cash.Proof.hfalse q51 :)
           have q53 := Or.resolve_right (Or.imp q36 q40 (And.left q41)) q52
           have q54 := Cash.Proof.preR q34 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q24)
           have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
           let q56 := Cash.Proof.pre q34 1 Cash.Proof.eps
           have q57 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q56)
           have q58 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 49⟩) (⟨1, 0, 0⟩) (⟨0, 1, 49⟩) q57 rfl
           let q59 := Cash.Proof.pre q34 1 q24
           let q60 := Cash.Proof.pre q2 1 q56
           have q61 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q59) (Cash.Proof.leaf ⟨0, 1, 49⟩ q60)
           have q62 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q32 q53 (Cash.Proof.mulL _ _ _ _ _ _ q55 q58 q61)
           have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨200, 0, 0⟩) (⟨200, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q59) (@Eq.refl Bool true)
           have q64 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 49⟩) (⟨200, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q7 q60) (@Eq.refl Bool true)
           let q65 := Cash.Proof.leaf ⟨200, 0, 0⟩ q59
           let q66 := Cash.Proof.leaf ⟨0, 4, 0⟩ q60
           have q67 := Cash.Proof.mulL _ _ _ _ _ _ q63 q64 (@Cash.Proof.aj ℝ q7 q65 q66)
           have q68 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q62 (@Cash.Proof.hpos ℝ q7 (⟨200, 0, 0⟩) rfl) q67
           have q69 := @Cash.Proof.cLeaf ℝ q7 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q18) rfl
           have q71 := @Cash.Proof.normMul ℝ _ q3 (Nat.cast k) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)) q30 (@Cash.Proof.normAtom ℝ q7 q3)
             (@Cash.Proof.normAtom ℝ q7 (Nat.cast k)) q70
           let q72 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
           let q73 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
           have q74 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) (Cash.Proof.normNeg _ _ _ q71 q69) (@Cash.Proof.ajs ℝ q7 q72 q73)
           have q75 := @Cash.Proof.preL ℝ _ q34 Cash.Proof.eps q24 q24 1 (@Cash.Proof.epsL ℝ q7 q24)
           have q76 := Cash.Proof.mLeaf _ _ _ (⟨200, 0, 0⟩) (⟨1, 0, 0⟩) (⟨200, 0, 0⟩) q75 (@Eq.refl Bool true)
           have q77 := Cash.Proof.mLeaf _ _ _ (⟨200, 0, 0⟩) (⟨1, 0, 0⟩) (⟨200, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q56) rfl
           have q78 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 200) (@Cash.Proof.normAtom ℝ q7 q34) q77
           have q79 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 200 q2) q78) q71 q76
           have q80 := @Cash.Proof.cLeaf ℝ q7 q59 (⟨200, 0, 0⟩) (⟨0, 200, 0⟩) rfl
           let q81 := Cash.Proof.leaf ⟨0, 200, 0⟩ q59
           have q82 := Cash.Proof.normSub _ _ _ _ _ q74 (@Cash.Proof.normNeg ℝ _ q6 q65 q81 q79 q80) (@Cash.Proof.ajs ℝ _ _ q81)
           have q86 := fun (q84 : q2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q38 q84
           have q88 := @Cash.Proof.cLeaf ℝ q7 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
           have q90 := @Cash.Proof.normMul ℝ _ q2 q34 q72 (Cash.Proof.leaf ⟨1, 0, 0⟩ q56) (Cash.Proof.leaf ⟨1, 0, 0⟩ q60) (@Cash.Proof.normAtom ℝ q7 q2) (@Cash.Proof.normAtom ℝ q7 q34) q89
           have q91 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q60)
           have q92 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) (Cash.Proof.normNeg _ _ _ q90 q88) q91
           have q94 := fun (q87 : q2 * q34 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q92 q87
           have q97 := fun (q95 : Cash.Proof.Holds Cash.Proof.Kind.eq q25) => have q96 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q95 q49 q50 :); (Cash.Proof.hfalse q96 :)
           have q98 := Or.resolve_left (Or.imp q86 q94 (And.right (And.right q41))) q97
           have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
           have q100 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q60) rfl
           let q101 := Cash.Proof.leaf ⟨4, 0, 0⟩ q60
           have q102 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 4, 0⟩ Cash.Proof.eps) q101
           have q103 := Cash.Proof.heqMul _ _ _ q98 (Cash.Proof.mulL _ _ _ _ _ _ q99 q100 q102)
           have q105 := @Cash.Proof.cLeaf ℝ q7 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q106 := @Cash.Proof.both ℝ _ q73 q72 q30 q25 Cash.Proof.z Cash.Proof.z Cash.Proof.z q105 q22 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
           have q107 := @Cash.Proof.normNeg ℝ _ q4 (Cash.Proof.node q73 q72) (Cash.Proof.node q30 q25) q74 q106
           let q108 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
           have q109 := @Cash.Proof.aj ℝ q7 q30 (Cash.Proof.node q25 q108)
           have q110 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q108 q25) q109
           have q111 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q8) q107 q110
           let q112 := |q4|
           let q113 := -q4
           have q114 := @And.right (0 ≤ q112) (q4 ≤ q112 ∧ q113 ≤ q112 ∧ (q112 = q4 ∨ q112 = q113)) (@Cash.Rules.abs_rule ℝ q7 q4)
           have q115 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q111 (And.left q114)
           have q116 := @Cash.Proof.right0 ℝ _ q25 q108 q72 Cash.Proof.z q108 q22 (@Cash.Proof.azl ℝ q7 q108)
           have q117 := @Cash.Proof.both ℝ _ q73 q72 q30 (Cash.Proof.node q25 q108) Cash.Proof.z q108 q108 q105 q116 (@Cash.Proof.azl ℝ q7 q108)
           let q118 := Cash.Proof.node q81 q101
           have q119 := Cash.Proof.left1 _ _ _ _ _ q117 (@Cash.Proof.aj ℝ q7 q118 q108)
           have q120 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 4, 0⟩ Cash.Proof.eps) (Cash.Proof.node q118 q108)
           have q122 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 4, 0⟩ Cash.Proof.eps) q108
           have q123 := @Cash.Proof.cLeaf ℝ q7 q60 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
           have q124 := @Cash.Proof.both ℝ _ q65 q66 q81 q101 Cash.Proof.z Cash.Proof.z Cash.Proof.z q80 q123 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
           have q125 := @Cash.Proof.right0 ℝ _ q118 q108 (Cash.Proof.node q65 q66) Cash.Proof.z q108 q124 (@Cash.Proof.azl ℝ q7 q108)
           have q128 := fun (q1 : ¬q4 ≤ q6) => have q83 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q82 (Cash.Proof.negLE _ _ _ q1) :); have q104 := (Cash.Proof.hadd _ _ _ _ _ q83 q103 (@Cash.Proof.right1 ℝ _ _ q101 _ _ _
             (@Cash.Proof.left0 ℝ _ q81 _ q101 _ _ (@Cash.Proof.aj ℝ _ q81 q101) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q121 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q104 q115
             (Cash.Proof.left1 _ _ _ _ _ q119 q120) :); have q126 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q68 q121 (Cash.Proof.right1 _ _ _ _ _ q125 q122) :);
             have q127 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q14 q126 (@Cash.Proof.both ℝ _ _ _ _ q108 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q9 _ _ (@Eq.refl Bool true))
             (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q127 :)
           exact Classical.byContradiction q128))
  rw [log_mul hs.ne' (by (set_option backward.isDefEq.respectTransparency false in
                          let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                          let q3 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
                          have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q4
                          have q6 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                          have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q5 q6
                          have q9 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                          have q10 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q2) (@Cash.Proof.normOne ℝ q2) q9
                          have q11 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q12 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q10 q11
                          have q13 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                          have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q12 q13
                          have q15 := @Cash.Proof.sendGap ℝ q2 ℕ (Cash.embeddingNat ℝ) 0 k rfl hk
                          have q16 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                          have q17 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q14 q15) (Cash.Proof.right0 _ _ _ _ _ q11 q16)
                          have q18 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q20 := fun (q1 : @Not (@Ne ℝ (Nat.cast k) 0)) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q7 (Classical.byContradiction q1) :);
                            have q19 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q17 q18 :); (Cash.Proof.hfalse q19 :)
                          exact Classical.byContradiction q20))] at h
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := log (s.val j)
   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q5 : ℝ := Nat.cast (m.n j)
   let q6 := log q5
   let q7 := a + q2 - q6
   let q8 := |q7|
   have q9 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 a) (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.ajs ℝ _ _ _)
   let q10 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q11 := @Cash.Proof.cLeaf ℝ q4 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q6) q11
   let q13 := Cash.Proof.pre a 1 Cash.Proof.eps
   let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   let q16 := Cash.Proof.pre q2 1 Cash.Proof.eps
   let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
   let q18 := Cash.Proof.node q15 q14
   have q19 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q14 q15) (@Cash.Proof.aj ℝ q4 q17 q18)
   let q20 := |q7|
   let q21 := Cash.Proof.pre q20 1 Cash.Proof.eps
   have q22 := @Cash.Proof.cLeaf ℝ q4 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q20) q22
   let q24 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
   let q25 := Cash.Proof.node q24 q17
   have q26 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q17 q24) (@Cash.Proof.aj ℝ q4 q25 q18)
   have q27 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q9 q12 q19) q23 q26
   have q29 := fun (q3 : q8 = q7) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q27 q3
   have q31 := @Cash.Proof.cLeaf ℝ q4 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q32 := @Cash.Proof.cLeaf ℝ q4 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q33 := @Cash.Proof.cLeaf ℝ q4 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q34 := Cash.Proof.both _ _ _ _ _ _ _ q32 q33 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q35 := Cash.Proof.both _ _ _ _ _ _ _ q31 q34 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q36 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normSub _ _ _ _ _ q9 q12 q19) q35
   have q37 := Cash.Proof.normSub _ _ _ _ _ q36 q23 (@Cash.Proof.left0 ℝ _ _ _ q24 _ _ (@Cash.Proof.ajs ℝ _ _ q24) (@Cash.Proof.aj ℝ _ _ _))
   have q39 := fun (q30 : q8 = -q7) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q37 q30
   have q40 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 q7))
   have q42 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 198)
   let q43 := q5⁻¹
   let q44 := Cash.Proof.pre q43 1 Cash.Proof.eps
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨200, 0, 0⟩) (⟨1, 0, 0⟩) (⟨200, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q44) rfl
   have q46 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 200) (@Cash.Proof.normAtom ℝ q4 q43) q45
   let q47 := log (Nat.cast k)
   let q48 := q2 + q47 - q6
   let q49 := |q48|
   let q50 := Cash.Proof.pre q49 1 Cash.Proof.eps
   have q51 := @Cash.Proof.cLeaf ℝ q4 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q49) q51
   let q53 := Cash.Proof.leaf ⟨0, 1, 0⟩ q50
   have q54 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨200, 0, 0⟩ q44) q53
   have q55 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 200 q5) q46) q52 q54
   have q56 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q55 h
   let q57 := Cash.Proof.pre q47 1 Cash.Proof.eps
   have q58 := @Cash.Proof.cLeaf ℝ q4 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q59 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q47) q58
   let q60 := Cash.Proof.leaf ⟨0, 1, 0⟩ q57
   have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q59 (@Cash.Proof.ajs ℝ q4 q14 q60)
   have q62 := @Cash.Proof.cLeaf ℝ q4 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q63 := Cash.Proof.both _ _ _ _ _ _ _ q62 q33 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q64 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|a - q47|)) (Cash.Proof.normNeg _ _ _ q61 q63) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q65 := And.left (And.right (@Cash.Rules.abs_rule ℝ q4 (a - q47)))
   have q66 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q64 q65
   have q67 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q68 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q4) (@Cash.Proof.normOne ℝ q4) q67
   have q69 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q70 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q68 q69
   have q71 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q5) q70 (@Cash.Proof.ajs ℝ _ _ _)
   have q72 := @Cash.Proof.sendGap ℝ q4 ℕ (Cash.embeddingNat ℝ) 0 (m.n j) rfl hj
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q57) rfl
   have q74 := Cash.Proof.preR q5 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q57)
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
   let q76 := Cash.Proof.pre q5 1 q57
   have q77 := @Cash.Proof.aj ℝ q4 q60 (Cash.Proof.leaf ⟨1, 0, 0⟩ q76)
   have q78 := Cash.Proof.preR q5 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q13)
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q78 rfl
   let q80 := Cash.Proof.pre |a - q47| 1 Cash.Proof.eps
   have q81 := Cash.Proof.preR q5 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q80)
   have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 (@Eq.refl Bool true)
   let q83 := Cash.Proof.pre q5 1 q13
   let q84 := Cash.Proof.leaf ⟨0, 1, 0⟩ q83
   let q85 := Cash.Proof.pre q5 1 q80
   let q86 := Cash.Proof.leaf ⟨1, 0, 0⟩ q85
   have q87 := Cash.Proof.mulL _ _ _ _ _ _ q79 q82 (@Cash.Proof.aj ℝ q4 q84 q86)
   have q88 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q13) rfl
   have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q80) rfl
   let q90 := Cash.Proof.leaf ⟨0, 1, 0⟩ q80
   have q91 := Cash.Proof.mulL _ _ _ _ _ _ q88 q89 (@Cash.Proof.aj ℝ q4 q14 q90)
   have q92 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q14 q90) (Cash.Proof.node q84 q86)
   have q93 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q73 q75 q77) (Cash.Proof.mulR _ _ _ _ _ _ q91 q87 q92) (@Cash.Proof.both ℝ _ q60 _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q84 q86 q60 _ _ (@Cash.Proof.ajs ℝ _ q60 q86)
     (@Cash.Proof.aj ℝ _ q84 _)) (@Cash.Proof.right0 ℝ _ q14 q90 _ _ _ (@Cash.Proof.aj ℝ _ _ q14) (@Cash.Proof.aj ℝ _ _ q90)) (@Cash.Proof.aj ℝ _ _ _))
   have q94 := Cash.Proof.hmul _ _ _ _ _ q66 (Cash.Proof.certify _ _ _ _ q71 q72) q93
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨125, 0, 125⟩) (⟨0, 125, 125⟩) (@Cash.Proof.epsR ℝ q4 q83) (@Eq.refl Bool true)
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125, 0, 125⟩) (⟨125, 0, 125⟩) (@Cash.Proof.epsR ℝ q4 q85) (@Eq.refl Bool true)
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨125, 0, 125⟩) (⟨0, 125, 125⟩) (@Cash.Proof.epsR ℝ q4 q57) rfl
   let q98 := Cash.Proof.leaf ⟨125, 0, 125⟩ q85
   let q99 := Cash.Proof.leaf ⟨0, 125, 125⟩ q57
   have q100 := Cash.Proof.mulL _ _ _ _ _ _ q96 q97 (@Cash.Proof.aj ℝ q4 q98 q99)
   let q101 := Cash.Proof.leaf ⟨0, 125, 125⟩ q83
   have q102 := @Cash.Proof.aj ℝ q4 q101 (Cash.Proof.node q98 q99)
   have q103 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨125, 0, 125⟩) (⟨0, 125, 125⟩) (@Cash.Proof.epsR ℝ q4 q80) rfl
   have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125, 0, 125⟩) (⟨125, 0, 125⟩) (@Cash.Proof.epsR ℝ q4 q76) (@Eq.refl Bool true)
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125, 0, 125⟩) (⟨125, 0, 125⟩) (@Cash.Proof.epsR ℝ q4 q13) rfl
   let q106 := Cash.Proof.leaf ⟨125, 0, 125⟩ q76
   have q107 := @Cash.Proof.aj ℝ q4 q106 (Cash.Proof.leaf ⟨125, 0, 125⟩ q13)
   let q108 := Cash.Proof.leaf ⟨0, 125, 125⟩ q80
   have q109 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q106 (Cash.Proof.leaf ⟨125, 0, 125⟩ q13)) q108
   have q110 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q104 q105 q107) q103 q109
   have q111 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q95 q100 q102) q110 (@Cash.Proof.aj ℝ _ _ _)
   have q112 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q94 (@Cash.Proof.hpos ℝ q4 (⟨125, 0, 125⟩) rfl) q111
   have q113 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨499, 0, 503⟩) (⟨0, 499, 503⟩) (@Cash.Proof.epsR ℝ q4 q21) (@Eq.refl Bool true)
   have q114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨499, 0, 503⟩) (⟨499, 0, 503⟩) (@Cash.Proof.epsR ℝ q4 q16) rfl
   let q115 := Cash.Proof.leaf ⟨0, 499, 503⟩ q21
   let q116 := Cash.Proof.leaf ⟨499, 0, 503⟩ q16
   have q117 := Cash.Proof.mulL _ _ _ _ _ _ q113 q114 (@Cash.Proof.aj ℝ q4 q115 q116)
   have q118 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨499, 0, 503⟩) (⟨0, 499, 503⟩) (@Cash.Proof.epsR ℝ q4 q10) rfl
   have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨499, 0, 503⟩) (⟨499, 0, 503⟩) (@Cash.Proof.epsR ℝ q4 q13) rfl
   have q120 := Cash.Proof.mulL _ _ _ _ _ _ q118 q119 (@Cash.Proof.aj ℝ _ _ _)
   let q121 := Cash.Proof.leaf ⟨0, 499, 503⟩ q10
   have q122 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q115 q116) (Cash.Proof.node q121 (Cash.Proof.leaf ⟨499, 0, 503⟩ q13))
   have q124 := @Cash.Proof.aLeaf ℝ q4 q13 (⟨125, 0, 125⟩) (⟨499, 0, 503⟩) (⟨111, 0, 55⟩) rfl
   let q125 := Cash.Proof.leaf ⟨111, 0, 55⟩ q13
   let q126 := Cash.Proof.node q106 q125
   have q127 := @Cash.Proof.left1 ℝ _ q106 (Cash.Proof.leaf ⟨125, 0, 125⟩ q13) (Cash.Proof.leaf ⟨499, 0, 503⟩ q13) q125 q126 q124 (@Cash.Proof.aj ℝ q4 q106 q125)
   have q128 := Cash.Proof.right1 _ _ _ _ _ q127 (@Cash.Proof.aj ℝ q4 q121 q126)
   let q129 := Cash.Proof.node q121 q126
   have q130 := Cash.Proof.left0 _ _ _ _ _ q128 (@Cash.Proof.aj ℝ q4 q129 q108)
   let q131 := Cash.Proof.node q116 q98
   have q132 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q98 q116) (@Cash.Proof.aj ℝ q4 q131 q99)
   let q133 := Cash.Proof.node q101 q115
   let q134 := Cash.Proof.node q131 q99
   have q135 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q101 q115) q132 (@Cash.Proof.aj ℝ q4 q133 q134)
   have q136 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q133 q134) (Cash.Proof.node q129 q108)
   let q139 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
   have q140 := @Cash.Proof.cLeaf ℝ q4 q139 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q141 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast k)) q140
   let q142 := Cash.Proof.leaf ⟨0, 1, 0⟩ q139
   have q143 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q141 (@Cash.Proof.azl ℝ q4 q142)
   have q145 := fun (q138 : @Eq ℝ (Nat.cast k) 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q143 q138
   let q147 : ℝ := Cash.Proof.pre (Nat.cast k)⁻¹ 1 Cash.Proof.eps
   have q148 := Cash.Proof.preL (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q147)
   have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q148 rfl
   have q150 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast k)) (@Cash.Proof.normAtom ℝ q4 ((Nat.cast k)⁻¹)) q149
   let q151 := Cash.Proof.pre (Nat.cast k) 1 q147
   have q152 := @Cash.Proof.cLeaf ℝ q4 q151 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q153 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (Cash.Proof.normNeg _ _ _ q150 q152) (@Cash.Proof.aj ℝ _ _ _)
   have q155 := fun (q146 : HMul.hMul (α := ℝ) (Nat.cast k) (Nat.cast k)⁻¹ = OfNat.ofNat (nat_lit 1)) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q153 q146
   have q156 := And.right (@Cash.Rules.inv_rule ℝ q4 (Nat.cast k))
   have q157 := Or.imp q145 q155 (And.right (And.right (And.right q156)))
   have q159 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 98⟩) (⟨100, 0, 98⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q160 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨100, 0, 98⟩) rfl) q159
   have q161 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 98⟩) (⟨0, 100, 98⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   let q162 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 98⟩) (⟨100, 0, 98⟩) (@Cash.Proof.epsR ℝ q4 q162) rfl
   have q164 := Cash.Proof.mulL _ _ _ _ _ _ q161 q163 (@Cash.Proof.aj ℝ _ _ _)
   have q165 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.certify _ _ _ _ q71 q72) (@Cash.Proof.hpos ℝ q4 (⟨100, 0, 98⟩) rfl) q164
   have q166 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q167 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q4 10)
   have q168 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q169 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q170 := Cash.Proof.invConst _ _ _ (Cash.Proof.powDouble _ _ _ _ q167 q168) q169
   have q171 := Cash.Proof.mLeaf _ _ _ (⟨99, 0, 0⟩) (⟨1, 0, 99⟩) (⟨99, 0, 99⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q172 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 99) q170 q171
   have q173 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (Nat.cast 99) (10 ^ 2)) q172
   have q174 := Cash.Proof.mLeaf _ _ _ (⟨99, 0, 99⟩) (⟨1, 0, 0⟩) (⟨99, 0, 99⟩) (@Cash.Proof.epsL ℝ q4 q139) rfl
   have q175 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q4 99 2) q173) (@Cash.Proof.normAtom ℝ q4 (Nat.cast k)) q174
   have q176 := @Cash.Proof.cLeaf ℝ q4 q162 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q177 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q5) q176
   let q178 := Cash.Proof.leaf ⟨0, 1, 0⟩ q162
   have q179 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨99, 0, 99⟩ q139) q178
   have q180 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q175 q177 q179) (@shrinks k s m j)
   have q181 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 98⟩) (⟨0, 100, 98⟩) (@Cash.Proof.epsR ℝ q4 q162) rfl
   have q182 := Cash.Proof.mLeaf _ _ _ (⟨99, 0, 99⟩) (⟨100, 0, 98⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q139) rfl
   have q183 := Cash.Proof.mulL _ _ _ _ _ _ q181 q182 (@Cash.Proof.aj ℝ _ _ _)
   have q184 := Cash.Proof.hmul _ _ _ _ _ q180 (@Cash.Proof.hpos ℝ q4 (⟨100, 0, 98⟩) rfl) q183
   have q185 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q165 q184 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q162 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   have q186 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨100, 0, 98⟩) (⟨0, 100, 98⟩) rfl
   have q187 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q139)
   have q188 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q160 q185 (Cash.Proof.right0 _ _ _ _ _ q186 q187)
   have q189 := @Cash.Proof.cLeaf ℝ q4 q139 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q191 := fun (q158 : Cash.Proof.Holds Cash.Proof.Kind.eq q142) => have q190 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q158 q188 q189 :); (Cash.Proof.hfalse q190 :)
   have q192 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6237500, 0, 62⟩) (⟨6237500, 0, 62⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q193 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6237500, 0, 62⟩) (⟨0, 6237500, 62⟩) (@Cash.Proof.epsR ℝ q4 q151) (@Eq.refl Bool true)
   have q194 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨6237500, 0, 62⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 6237500, 62⟩ q151)
   have q195 := Cash.Proof.heqMul _ _ _ (Or.resolve_left q157 q191) (Cash.Proof.mulL _ _ _ _ _ _ q192 q193 q194)
   have q198 := fun (q196 : @LT.lt ℝ _ 0 ((Nat.cast k)⁻¹)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ((Nat.cast k)⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _
     (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q196
   have q201 := fun (q199 : @LE.le ℝ _ (Nat.cast k) 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q143 q199
   have q204 := fun (q202 : Cash.Proof.Holds Cash.Proof.Kind.ge q142) => have q203 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q202 q188 q189 :); (Cash.Proof.hfalse q203 :)
   have q205 := Or.resolve_right (Or.imp q198 q201 (And.left (And.right q156))) q204
   have q206 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 98⟩) (⟨1, 0, 98⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q207 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 98⟩) rfl) q206
   have q208 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 98⟩) (⟨0, 100, 98⟩) (⟨0, 1, 0⟩) rfl
   have q209 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q139)
   have q210 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q207 q185 (Cash.Proof.right0 _ _ _ _ _ q208 q209)
   have q211 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q147) rfl
   have q212 := Cash.Proof.mulL _ _ _ _ _ _ q211 q149 (@Cash.Proof.ajs ℝ _ _ _)
   have q213 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q210 q205 q212
   have q214 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50000, 0, 62⟩) (⟨50000, 0, 62⟩) (@Cash.Proof.epsR ℝ q4 q151) rfl
   have q215 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000, 0, 62⟩) (⟨0, 50000, 62⟩) (@Cash.Proof.epsR ℝ q4 q147) rfl
   let q216 := Cash.Proof.leaf ⟨0, 50000, 62⟩ q147
   have q217 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨50000, 0, 62⟩ q151) q216
   have q218 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q213 (@Cash.Proof.hpos ℝ q4 (⟨50000, 0, 62⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q214 q215 q217)
   have q219 := @Cash.Proof.aLeaf ℝ q4 q151 (⟨0, 6237500, 62⟩) (⟨50000, 0, 62⟩) (⟨0, 687500, 6⟩) rfl
   let q220 := Cash.Proof.leaf ⟨0, 687500, 6⟩ q151
   have q221 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨6237500, 0, 62⟩ Cash.Proof.eps) q220
   have q222 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨6237500, 0, 62⟩ Cash.Proof.eps) q220) q216
   have q223 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q219 q221) q222
   have q224 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q195 q218 q223
   let q225 := Cash.Proof.node q220 q115
   have q226 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q115 q220) (@Cash.Proof.aj ℝ q4 q101 q225)
   let q227 := Cash.Proof.node q101 q225
   have q228 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨6237500, 0, 62⟩ Cash.Proof.eps) q227
   have q229 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨6237500, 0, 62⟩ Cash.Proof.eps) q227) q134
   have q230 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q226 q228) q229
   let q231 := Cash.Proof.node q106 q216
   have q232 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q106 q216) (@Cash.Proof.aj ℝ q4 q231 q125)
   let q233 := Cash.Proof.node q231 q125
   have q234 := Cash.Proof.left1 _ _ _ _ _ q232 (@Cash.Proof.aj ℝ q4 q121 q233)
   have q235 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q121 q233) q108
   have q236 := Cash.Proof.both _ _ _ _ _ _ _ q230 (Cash.Proof.left0 _ _ _ _ _ q234 q235) (@Cash.Proof.aj ℝ _ _ _)
   have q238 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ q6 _ q15 _ (@Cash.Proof.normAdd ℝ _ q2 q47 q17 _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 q47) (@Cash.Proof.aj ℝ _ q17 _)) q12
     (@Cash.Proof.aj ℝ _ _ q15)) (@Cash.Proof.both ℝ _ _ q15 _ _ _ _ _ (@Cash.Proof.both ℝ _ q17 _ _ q60 _ _ _ q31 q58 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) q32 (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
   have q239 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q49) q238 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q240 := @And.right (0 ≤ |q48|) (q48 ≤ |q48| ∧ -q48 ≤ |q48| ∧ (|q48| = q48 ∨ |q48| = -q48)) (@Cash.Rules.abs_rule ℝ q4 q48)
   have q241 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q239 (And.left q240)
   have q242 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q4 10)
   have q243 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q244 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q242 q168) q243
   have q245 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q246 := Cash.Proof.powSucc _ _ _ _ _ q244 (@Cash.Proof.normNat ℝ q4 10) q245
   have q247 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q44) rfl
   have q248 := Cash.Proof.normMul _ _ _ _ _ q246 (@Cash.Proof.normAtom ℝ q4 q43) q247
   have q249 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (10 ^ 5) q5) q248
   have q250 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) q249 (@Cash.Proof.aj ℝ _ _ _)
   have q251 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q252 := @Cash.Proof.cLeaf ℝ q4 q44 (⟨100000, 0, 0⟩) (⟨0, 100000, 0⟩) rfl
   have q253 := Cash.Proof.both _ _ _ _ _ _ _ q251 q252 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q254 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q20) (Cash.Proof.normNeg _ _ _ q250 q253) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q256 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000, 0⟩) (⟨1, 0, 1⟩) (⟨0, 50000, 0⟩) (@Cash.Proof.epsR ℝ q4 q44) rfl
   have q257 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q258 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q21) rfl
   let q259 := Cash.Proof.leaf ⟨1, 0, 1⟩ q21
   have q260 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q259
   have q261 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q259) (Cash.Proof.leaf ⟨0, 50000, 0⟩ q44)
   have q262 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q257 q258 q260) q256 q261
   have q264 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q162) rfl
   have q265 := @Cash.Proof.preL ℝ _ q5 Cash.Proof.eps q21 q21 1 (@Cash.Proof.epsL ℝ q4 q21)
   have q266 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q265 (@Eq.refl Bool true)
   let q267 := Cash.Proof.pre q5 1 q21
   let q268 := Cash.Proof.leaf ⟨1, 0, 1⟩ q267
   have q269 := Cash.Proof.mulR _ _ _ _ _ _ q264 q266 (@Cash.Proof.ajs ℝ q4 q178 q268)
   have q270 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q44)
   have q271 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 50000, 0⟩) (⟨0, 50000, 0⟩) q270 rfl
   let q272 := Cash.Proof.pre q5 1 q44
   have q273 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q268 q178) (Cash.Proof.leaf ⟨0, 50000, 0⟩ q272)
   have q275 := Cash.Proof.mLeaf _ _ _ (⟨0, 50000, 0⟩) (⟨125, 0, 62⟩) (⟨0, 6250000, 62⟩) (@Cash.Proof.epsR ℝ q4 q272) (@Eq.refl Bool true)
   have q276 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨125, 0, 62⟩) (⟨125, 0, 125⟩) (@Cash.Proof.epsR ℝ q4 q267) (@Eq.refl Bool true)
   have q277 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨125, 0, 62⟩) (⟨0, 125, 62⟩) (@Cash.Proof.epsR ℝ q4 q162) rfl
   let q278 := Cash.Proof.leaf ⟨125, 0, 125⟩ q267
   let q279 := Cash.Proof.leaf ⟨0, 125, 62⟩ q162
   have q280 := Cash.Proof.mulL _ _ _ _ _ _ q276 q277 (@Cash.Proof.aj ℝ q4 q278 q279)
   let q281 := Cash.Proof.leaf ⟨0, 6250000, 62⟩ q272
   have q282 := @Cash.Proof.aj ℝ q4 q281 (Cash.Proof.node q278 q279)
   let q284 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   let q285 := Cash.Proof.leaf ⟨1, 0, 0⟩ q50
   let q286 := Cash.Proof.node q279 q285
   have q287 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q285 q279) (@Cash.Proof.aj ℝ q4 q278 q286)
   let q288 := Cash.Proof.node q284 q281
   let q289 := Cash.Proof.node q278 q286
   have q290 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q284 q281) q287 (@Cash.Proof.aj ℝ q4 q288 q289)
   let q291 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
   have q292 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q291 q60) (Cash.Proof.node q288 q289)
   have q296 := fun (q294 : 0 < q43) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q43 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q43) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4)
     (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q294
   have q298 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q177 (@Cash.Proof.azl ℝ q4 q178)
   have q300 := fun (q297 : q5 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q298 q297
   have q301 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 q5))
   have q303 := @Cash.Proof.cLeaf ℝ q4 q162 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q305 := fun (q302 : Cash.Proof.Holds Cash.Proof.Kind.ge q178) => have q304 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q302 (@Cash.Proof.hadd ℝ _ _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
     (Cash.Proof.certify _ _ _ _ q71 q72) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q69 (@Cash.Proof.azl ℝ _ _))) q303 :); (Cash.Proof.hfalse q304 :)
   have q306 := Or.resolve_right (Or.imp q296 q300 (And.left q301)) q305
   have q307 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q270 rfl
   have q308 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q71 q72) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q69 (@Cash.Proof.azl ℝ _ _))
   have q309 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q308 q306 q307
   have q310 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q272) rfl
   have q311 := Cash.Proof.preL q43 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q21)
   have q312 := @Cash.Proof.preL ℝ _ q5 q44 q21 (Cash.Proof.pre q43 1 q21) 1 q311
   have q313 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q312 (@Eq.refl Bool true)
   let q314 := Cash.Proof.leaf ⟨0, 1, 0⟩ q272
   let q315 := Cash.Proof.pre q5 1 (Cash.Proof.pre q43 1 q21)
   let q316 := Cash.Proof.leaf ⟨1, 0, 1⟩ q315
   have q317 := Cash.Proof.mulR _ _ _ _ _ _ q310 q313 (@Cash.Proof.ajs ℝ q4 q314 q316)
   have q318 := Cash.Proof.preB q43 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
   have q319 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 50000, 0⟩) (⟨0, 50000, 0⟩) (Cash.Proof.preL q5 _ _ _ 1 q318) rfl
   let q320 := Cash.Proof.node q316 q314
   let q321 := Cash.Proof.pre q5 1 (Cash.Proof.pre q43 2 Cash.Proof.eps)
   let q322 := Cash.Proof.leaf ⟨0, 50000, 0⟩ q321
   have q323 := Cash.Proof.mulR _ _ _ _ _ _ q317 q319 (@Cash.Proof.aj ℝ q4 q320 q322)
   have q325 := Cash.Proof.mLeaf _ _ _ (⟨0, 50000, 0⟩) (⟨1, 0, 62⟩) (⟨0, 50000, 62⟩) (@Cash.Proof.epsR ℝ q4 q321) (@Eq.refl Bool true)
   have q326 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 62⟩) (⟨1, 0, 125⟩) (@Cash.Proof.epsR ℝ q4 q315) (@Eq.refl Bool true)
   have q327 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 62⟩) (⟨0, 1, 62⟩) (@Cash.Proof.epsR ℝ q4 q272) rfl
   let q328 := Cash.Proof.leaf ⟨1, 0, 125⟩ q315
   let q329 := Cash.Proof.leaf ⟨0, 1, 62⟩ q272
   have q330 := Cash.Proof.mulL _ _ _ _ _ _ q326 q327 (@Cash.Proof.aj ℝ q4 q328 q329)
   let q331 := Cash.Proof.leaf ⟨0, 50000, 62⟩ q321
   have q332 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q328 q329) q331
   have q334 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q147) rfl
   have q335 := Cash.Proof.normMul _ _ _ _ _ q246 (@Cash.Proof.normAtom ℝ q4 ((Nat.cast k)⁻¹)) q334
   have q336 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (10 ^ 5) (Nat.cast k)) q335
   let q337 := Cash.Proof.leaf ⟨100000, 0, 0⟩ q147
   have q338 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q337
   have q339 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) q336 q338
   have q340 := @Cash.Proof.cLeaf ℝ q4 q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q341 := Cash.Proof.leaf ⟨1, 0, 0⟩ q80
   have q342 := @Cash.Proof.normNeg ℝ _ (|a - q47|) q341 q90 (@Cash.Proof.normAtom ℝ q4 (|a - q47|)) q340
   have q343 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q337 q90)
   have q344 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q337 q90) q343
   have q345 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q339 q342 q344) ha
   have q346 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q347 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨1, 0, 1⟩) (⟨50000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q147) rfl
   have q348 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q80) rfl
   let q349 := Cash.Proof.leaf ⟨0, 1, 1⟩ q80
   have q350 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨50000, 0, 0⟩ q147) q349
   have q351 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨50000, 0, 0⟩ q147) q349)
   have q352 := Cash.Proof.mulL _ _ _ _ _ _ q346 (Cash.Proof.mulL _ _ _ _ _ _ q347 q348 q350) q351
   have q353 := Cash.Proof.hmul _ _ _ _ _ q345 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q352
   have q354 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q355 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000, 0, 0⟩) (⟨0, 50000, 0⟩) (@Cash.Proof.epsL ℝ q4 q147) rfl
   have q356 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q4 q80) (@Eq.refl Bool true)
   let q357 := Cash.Proof.leaf ⟨1, 0, 1⟩ q80
   have q358 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 50000, 0⟩ q147) q357
   have q359 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 50000, 0⟩ q147) q357)
   have q360 := Cash.Proof.mulR _ _ _ _ _ _ q354 (Cash.Proof.mulR _ _ _ _ _ _ q355 q356 q358) q359
   have q361 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q162) rfl
   have q362 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q80)
   have q363 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q362 (@Eq.refl Bool true)
   have q364 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q147)
   have q365 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50000, 0, 0⟩) (⟨50000, 0, 0⟩) q364 rfl
   let q366 := Cash.Proof.pre q5 1 q147
   let q367 := Cash.Proof.leaf ⟨50000, 0, 0⟩ q366
   let q368 := Cash.Proof.leaf ⟨0, 1, 1⟩ q85
   have q369 := Cash.Proof.mulR _ _ _ _ _ _ q365 q363 (@Cash.Proof.aj ℝ q4 q367 q368)
   have q370 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q162) (Cash.Proof.node q367 q368)
   have q371 := Cash.Proof.mulL _ _ _ _ _ _ q360 (Cash.Proof.mulR _ _ _ _ _ _ q361 q369 q370) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q367 q368 _ _ _ (@Cash.Proof.aj ℝ _ _ q367) (@Cash.Proof.aj ℝ _ _ q368))
     (@Cash.Proof.left1 ℝ _ _ q357 _ _ _ (@Cash.Proof.aj ℝ _ q357 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q372 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.certify _ _ _ _ q71 q72) q353 q371
   have q373 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨125, 0, 62⟩) (⟨0, 125, 125⟩) (@Cash.Proof.epsR ℝ q4 q85) rfl
   have q374 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨125, 0, 62⟩) (⟨0, 125, 62⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q375 := Cash.Proof.mLeaf _ _ _ (⟨50000, 0, 0⟩) (⟨125, 0, 62⟩) (⟨6250000, 0, 62⟩) (@Cash.Proof.epsR ℝ q4 q366) (@Eq.refl Bool true)
   let q376 := Cash.Proof.leaf ⟨6250000, 0, 62⟩ q366
   have q377 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 125, 62⟩ Cash.Proof.eps) q376
   let q378 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 125, 62⟩ Cash.Proof.eps) q376
   let q379 := Cash.Proof.leaf ⟨0, 125, 125⟩ q85
   have q380 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q374 q375 q377) q373 (@Cash.Proof.aj ℝ q4 q378 q379)
   have q381 := Cash.Proof.mLeaf _ _ _ (⟨0, 50000, 0⟩) (⟨125, 0, 62⟩) (⟨0, 6250000, 62⟩) (@Cash.Proof.epsR ℝ q4 q147) rfl
   have q382 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨125, 0, 62⟩) (⟨125, 0, 125⟩) (@Cash.Proof.epsR ℝ q4 q80) rfl
   have q383 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125, 0, 62⟩) (⟨125, 0, 62⟩) (@Cash.Proof.epsR ℝ q4 q162) rfl
   let q384 := Cash.Proof.leaf ⟨125, 0, 125⟩ q80
   let q385 := Cash.Proof.leaf ⟨125, 0, 62⟩ q162
   have q386 := Cash.Proof.mulL _ _ _ _ _ _ q382 q383 (@Cash.Proof.aj ℝ q4 q384 q385)
   let q387 := Cash.Proof.leaf ⟨0, 6250000, 62⟩ q147
   let q388 := Cash.Proof.node q384 q385
   have q389 := Cash.Proof.mulL _ _ _ _ _ _ q381 q386 (@Cash.Proof.aj ℝ q4 q387 q388)
   let q390 := Cash.Proof.node q378 q379
   have q391 := @Cash.Proof.aj ℝ q4 q390 (Cash.Proof.node q387 q388)
   have q392 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q372 (@Cash.Proof.hpos ℝ q4 (⟨125, 0, 62⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q380 q389 q391)
   let q393 := Cash.Proof.node q387 q329
   have q394 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q329 q387) (@Cash.Proof.aj ℝ q4 q328 q393)
   let q395 := Cash.Proof.node q331 q384
   have q396 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q331 q384) (@Cash.Proof.aj ℝ q4 q395 q385)
   let q397 := Cash.Proof.node q328 q393
   let q398 := Cash.Proof.node q395 q385
   have q399 := Cash.Proof.both _ _ _ _ _ _ _ q394 q396 (@Cash.Proof.aj ℝ q4 q397 q398)
   have q400 := @Cash.Proof.aj ℝ q4 q390 (Cash.Proof.node q397 q398)
   have q402 := @Cash.Proof.aLeaf ℝ q4 q272 (⟨0, 6250000, 62⟩) (⟨0, 1, 62⟩) (⟨0, 6250001, 62⟩) rfl
   let q403 := Cash.Proof.leaf ⟨0, 6250001, 62⟩ q272
   have q404 := Cash.Proof.right1 _ _ _ _ _ q402 (@Cash.Proof.aj ℝ q4 q387 q403)
   let q405 := Cash.Proof.node q284 q328
   let q406 := Cash.Proof.node q387 q403
   have q407 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q284 q328) q404 (@Cash.Proof.aj ℝ q4 q405 q406)
   have q408 := @Cash.Proof.cLeaf ℝ q4 q162 (⟨0, 125, 62⟩) (⟨125, 0, 62⟩) rfl
   have q409 := @Cash.Proof.left0 ℝ _ q279 q285 q385 Cash.Proof.z q285 q408 (@Cash.Proof.azl ℝ q4 q285)
   let q410 := Cash.Proof.node q278 q395
   have q411 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q278 q395) q409 (@Cash.Proof.aj ℝ q4 q410 q285)
   let q412 := Cash.Proof.node q405 q406
   let q413 := Cash.Proof.node q410 q285
   have q414 := Cash.Proof.both _ _ _ _ _ _ _ q407 q411 (@Cash.Proof.aj ℝ q4 q412 q413)
   let q415 := Cash.Proof.node q291 q379
   have q416 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q291 q379) (@Cash.Proof.aj ℝ q4 q415 q60)
   let q417 := Cash.Proof.node q415 q60
   have q418 := Cash.Proof.right1 _ _ _ _ _ q416 (@Cash.Proof.aj ℝ q4 q378 q417)
   have q419 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q378 q417) (Cash.Proof.node q412 q413)
   have q421 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨6237500, 0, 62⟩) (⟨0, 125, 62⟩) (⟨2079125, 0, 20⟩) rfl
   let q422 := Cash.Proof.node q225 q376
   have q423 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q225 q376) (@Cash.Proof.aj ℝ q4 q101 q422)
   let q424 := Cash.Proof.node q101 q422
   have q425 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2079125, 0, 20⟩ Cash.Proof.eps) q424
   have q426 := @Cash.Proof.aLeaf ℝ q4 q57 (⟨0, 125, 125⟩) (⟨0, 1, 0⟩) (⟨0, 251, 125⟩) rfl
   have q427 := @Cash.Proof.aLeaf ℝ q4 q16 (⟨499, 0, 503⟩) (⟨0, 1, 0⟩) (⟨0, 5, 503⟩) rfl
   have q428 := @Cash.Proof.cLeaf ℝ q4 q85 (⟨125, 0, 125⟩) (⟨0, 125, 125⟩) rfl
   let q429 := Cash.Proof.leaf ⟨0, 5, 503⟩ q16
   have q430 := Cash.Proof.both _ _ _ _ _ _ _ q427 q428 (@Cash.Proof.azr ℝ q4 q429)
   let q431 := Cash.Proof.leaf ⟨0, 251, 125⟩ q57
   have q432 := Cash.Proof.both _ _ _ _ _ _ _ q430 q426 (@Cash.Proof.aj ℝ q4 q429 q431)
   have q433 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨2079125, 0, 20⟩ Cash.Proof.eps) q424) (Cash.Proof.node q429 q431)
   have q434 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q421 q423 q425) q432 q433
   have q435 := @Cash.Proof.aLeaf ℝ q4 q10 (⟨0, 499, 503⟩) (⟨1, 0, 0⟩) (⟨5, 0, 503⟩) rfl
   let q436 := Cash.Proof.leaf ⟨5, 0, 503⟩ q10
   have q437 := Cash.Proof.right0 _ _ _ _ _ q435 (@Cash.Proof.aj ℝ q4 q436 q328)
   have q438 := @Cash.Proof.aLeaf ℝ q4 q147 (⟨0, 50000, 62⟩) (⟨0, 6250000, 62⟩) (⟨0, 100000, 0⟩) rfl
   let q439 := Cash.Proof.leaf ⟨0, 100000, 0⟩ q147
   have q440 := Cash.Proof.left1 _ _ _ _ _ q438 (@Cash.Proof.aj ℝ q4 q106 q439)
   let q441 := Cash.Proof.node q106 q439
   let q442 := Cash.Proof.node q403 q125
   have q443 := Cash.Proof.both _ _ _ _ _ _ _ q440 (@Cash.Proof.ajs ℝ q4 q125 q403) (@Cash.Proof.aj ℝ q4 q441 q442)
   have q444 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q436 q328) (Cash.Proof.node q441 q442)
   have q445 := @Cash.Proof.cLeaf ℝ q4 q80 (⟨0, 125, 125⟩) (⟨125, 0, 125⟩) rfl
   have q446 := @Cash.Proof.right1 ℝ _ q331 q384 q108 Cash.Proof.z q331 q445 (@Cash.Proof.azr ℝ q4 q331)
   have q447 := @Cash.Proof.right1 ℝ _ q278 q395 q108 q331 (Cash.Proof.node q278 q331) q446 (@Cash.Proof.aj ℝ q4 q278 q331)
   have q448 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q278 q331) q285
   have q449 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q437 q443 q444) (Cash.Proof.right0 _ _ _ _ _ q447 q448) (@Cash.Proof.aj ℝ _ _ _)
   have q450 := Cash.Proof.both _ _ _ _ _ _ _ q434 q449 (@Cash.Proof.aj ℝ _ _ _)
   have q452 := And.left (And.right (@Cash.Rules.abs_rule ℝ q4 q7))
   have q453 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q20 q7 _ _ _ (@Cash.Proof.normAtom ℝ q4 q20) q36 (@Cash.Proof.right0 ℝ _ q291 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q291) (@Cash.Proof.aj ℝ _ _ _))) q452
   have q454 := Cash.Proof.preR q5 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q21)
   have q455 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q454 (@Eq.refl Bool true)
   have q456 := Cash.Proof.preL q20 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q139)
   have q457 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99, 0, 99⟩) (⟨99, 0, 99⟩) q456 (@Eq.refl Bool true)
   let q458 := Cash.Proof.leaf ⟨0, 1, 0⟩ q267
   let q459 := Cash.Proof.pre q20 1 q139
   let q460 := Cash.Proof.leaf ⟨99, 0, 99⟩ q459
   have q461 := Cash.Proof.mulR _ _ _ _ _ _ q455 q457 (@Cash.Proof.ajs ℝ q4 q458 q460)
   have q462 := Cash.Proof.preR q5 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q16)
   have q463 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q462 rfl
   have q464 := Cash.Proof.preR (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q16)
   have q465 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨99, 0, 99⟩) (⟨0, 99, 99⟩) q464 rfl
   let q466 := Cash.Proof.pre q5 1 q16
   let q467 := Cash.Proof.leaf ⟨1, 0, 0⟩ q466
   let q468 := Cash.Proof.pre (Nat.cast k) 1 q16
   let q469 := Cash.Proof.leaf ⟨0, 99, 99⟩ q468
   have q470 := Cash.Proof.mulR _ _ _ _ _ _ q463 q465 (@Cash.Proof.ajs ℝ q4 q467 q469)
   have q471 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q460 q458) (Cash.Proof.node q469 q467)
   have q472 := Cash.Proof.preR q5 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q10)
   have q473 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q472 rfl
   have q474 := Cash.Proof.preR (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q10)
   have q475 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99, 0, 99⟩) (⟨99, 0, 99⟩) q474 rfl
   let q476 := Cash.Proof.pre q5 1 q10
   let q477 := Cash.Proof.leaf ⟨0, 1, 0⟩ q476
   let q478 := Cash.Proof.pre (Nat.cast k) 1 q10
   let q479 := Cash.Proof.leaf ⟨99, 0, 99⟩ q478
   have q480 := Cash.Proof.mulR _ _ _ _ _ _ q473 q475 (@Cash.Proof.aj ℝ q4 q477 q479)
   have q481 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q78 rfl
   have q482 := Cash.Proof.preR (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q13)
   have q483 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨99, 0, 99⟩) (⟨0, 99, 99⟩) q482 rfl
   let q484 := Cash.Proof.leaf ⟨1, 0, 0⟩ q83
   let q485 := Cash.Proof.pre (Nat.cast k) 1 q13
   let q486 := Cash.Proof.leaf ⟨0, 99, 99⟩ q485
   have q487 := Cash.Proof.mulR _ _ _ _ _ _ q481 q483 (@Cash.Proof.aj ℝ q4 q484 q486)
   have q488 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q477 q479) (Cash.Proof.node q484 q486)
   have q489 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q461 q470 q471) (Cash.Proof.mulL _ _ _ _ _ _ q480 q487 q488) (@Cash.Proof.ajs ℝ _ _ _)
   have q490 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨125, 0, 125⟩) (⟨0, 125, 125⟩) (@Cash.Proof.epsR ℝ q4 q476) (@Eq.refl Bool true)
   have q491 := Cash.Proof.mLeaf _ _ _ (⟨99, 0, 99⟩) (⟨125, 0, 125⟩) (⟨55, 0, 55⟩) (@Cash.Proof.epsR ℝ q4 q478) (@Eq.refl Bool true)
   let q492 := Cash.Proof.leaf ⟨0, 125, 125⟩ q476
   let q493 := Cash.Proof.leaf ⟨55, 0, 55⟩ q478
   have q494 := Cash.Proof.mulL _ _ _ _ _ _ q490 q491 (@Cash.Proof.aj ℝ q4 q492 q493)
   have q495 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125, 0, 125⟩) (⟨125, 0, 125⟩) (@Cash.Proof.epsR ℝ q4 q83) rfl
   have q496 := Cash.Proof.mLeaf _ _ _ (⟨0, 99, 99⟩) (⟨125, 0, 125⟩) (⟨0, 55, 55⟩) (@Cash.Proof.epsR ℝ q4 q485) rfl
   let q497 := Cash.Proof.leaf ⟨125, 0, 125⟩ q83
   let q498 := Cash.Proof.leaf ⟨0, 55, 55⟩ q485
   have q499 := Cash.Proof.mulL _ _ _ _ _ _ q495 q496 (@Cash.Proof.aj ℝ q4 q497 q498)
   let q500 := Cash.Proof.node q497 q498
   have q501 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q492 q493) q500
   have q502 := Cash.Proof.mLeaf _ _ _ (⟨0, 99, 99⟩) (⟨125, 0, 125⟩) (⟨0, 55, 55⟩) (@Cash.Proof.epsR ℝ q4 q468) (@Eq.refl Bool true)
   have q503 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125, 0, 125⟩) (⟨125, 0, 125⟩) (@Cash.Proof.epsR ℝ q4 q466) (@Eq.refl Bool true)
   let q504 := Cash.Proof.leaf ⟨0, 55, 55⟩ q468
   let q505 := Cash.Proof.leaf ⟨125, 0, 125⟩ q466
   have q506 := Cash.Proof.mulL _ _ _ _ _ _ q502 q503 (@Cash.Proof.aj ℝ q4 q504 q505)
   have q507 := Cash.Proof.mLeaf _ _ _ (⟨99, 0, 99⟩) (⟨125, 0, 125⟩) (⟨55, 0, 55⟩) (@Cash.Proof.epsR ℝ q4 q459) (@Eq.refl Bool true)
   have q508 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨125, 0, 125⟩) (⟨0, 125, 125⟩) (@Cash.Proof.epsR ℝ q4 q267) rfl
   let q509 := Cash.Proof.leaf ⟨55, 0, 55⟩ q459
   let q510 := Cash.Proof.leaf ⟨0, 125, 125⟩ q267
   have q511 := Cash.Proof.mulL _ _ _ _ _ _ q507 q508 (@Cash.Proof.aj ℝ q4 q509 q510)
   let q512 := Cash.Proof.node q509 q510
   have q513 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q504 q505) q512
   have q514 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q494 q499 q501) (Cash.Proof.mulL _ _ _ _ _ _ q506 q511 q513) (@Cash.Proof.aj ℝ _ _ _)
   have q515 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q453 q180 q489) (@Cash.Proof.hpos ℝ q4 (⟨125, 0, 125⟩) rfl) q514
   have q516 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q364 rfl
   have q517 := Cash.Proof.mLeaf _ _ _ (⟨99, 0, 99⟩) (⟨1, 0, 0⟩) (⟨99, 0, 99⟩) q148 rfl
   have q518 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q366) (Cash.Proof.leaf ⟨99, 0, 99⟩ q151)
   have q519 := Cash.Proof.hmul _ _ _ _ _ q180 q205 (Cash.Proof.mulL _ _ _ _ _ _ q516 q517 q518)
   have q520 := Cash.Proof.mLeaf _ _ _ (⟨99, 0, 99⟩) (⟨6250000, 0, 62⟩) (⟨687500, 0, 6⟩) (@Cash.Proof.epsR ℝ q4 q151) rfl
   have q521 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6250000, 0, 62⟩) (⟨0, 6250000, 62⟩) (@Cash.Proof.epsR ℝ q4 q366) rfl
   let q522 := Cash.Proof.leaf ⟨687500, 0, 6⟩ q151
   let q523 := Cash.Proof.leaf ⟨0, 6250000, 62⟩ q366
   have q524 := Cash.Proof.mulL _ _ _ _ _ _ q520 q521 (@Cash.Proof.aj ℝ q4 q522 q523)
   have q525 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q519 (@Cash.Proof.hpos ℝ q4 (⟨6250000, 0, 62⟩) rfl) q524
   have q526 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q525 q345 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q529 := fun (q527 : q5 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q298 q527
   have q532 := fun (q530 : q5 * q43 = OfNat.ofNat (nat_lit 1)) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q314 _ (@Cash.Proof.normOne ℝ q4) (@Cash.Proof.normNeg ℝ _ _ _ q314
     (@Cash.Proof.normMul ℝ _ q5 q43 _ _ _ (@Cash.Proof.normAtom ℝ q4 q5) (@Cash.Proof.normAtom ℝ q4 q43) q307) (@Cash.Proof.cLeaf ℝ _ q272 _ _ (@Eq.refl Bool true))) (@Cash.Proof.aj ℝ _ _ q314)) q530
   have q535 := fun (q533 : Cash.Proof.Holds Cash.Proof.Kind.eq q178) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q178 _ _ q533 q308 q303)
   have q536 := Or.resolve_left (Or.imp q529 q532 (And.right (And.right q301))) q535
   have q537 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 6237500, 62⟩) (⟨0, 6237500, 62⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q538 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 6237500, 62⟩) (⟨6237500, 0, 62⟩) (@Cash.Proof.epsR ℝ q4 q272) rfl
   let q539 := Cash.Proof.leaf ⟨6237500, 0, 62⟩ q272
   have q540 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 6237500, 62⟩ Cash.Proof.eps) q539
   have q541 := Cash.Proof.heqMul _ _ _ q536 (Cash.Proof.mulL _ _ _ _ _ _ q537 q538 q540)
   have q542 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q472 rfl
   have q543 := @Cash.Proof.preR ℝ _ q5 q50 Cash.Proof.eps q50 1 (@Cash.Proof.epsR ℝ q4 q50)
   have q544 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q543 (@Eq.refl Bool true)
   let q545 := Cash.Proof.leaf ⟨1, 0, 0⟩ q476
   let q546 := Cash.Proof.pre q5 1 q50
   let q547 := Cash.Proof.leaf ⟨1, 0, 0⟩ q546
   have q548 := Cash.Proof.mulL _ _ _ _ _ _ q542 q544 (@Cash.Proof.aj ℝ q4 q545 q547)
   have q549 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q10) rfl
   have q550 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q50) rfl
   have q551 := @Cash.Proof.mulL ℝ _ q284 q285 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q15 q53 (Cash.Proof.node q15 q53) q549 q550 (@Cash.Proof.aj ℝ q4 q15 q53)
   have q552 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q15 q53) (Cash.Proof.node q545 q547)
   let q553 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
   let q554 := Cash.Proof.node q547 q553
   have q555 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q553 q547) (@Cash.Proof.aj ℝ q4 q17 q554)
   let q556 := Cash.Proof.node q17 q554
   have q557 := Cash.Proof.right1 _ _ _ _ _ q555 (@Cash.Proof.aj ℝ q4 q545 q556)
   let q558 := Cash.Proof.leaf ⟨0, 1, 0⟩ q466
   let q559 := Cash.Proof.node q15 q558
   let q560 := Cash.Proof.leaf ⟨0, 1, 0⟩ q76
   have q561 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q558 q15) (@Cash.Proof.aj ℝ q4 q559 q560)
   let q562 := Cash.Proof.node q559 q560
   have q563 := Cash.Proof.right0 _ _ _ _ _ q561 (@Cash.Proof.aj ℝ q4 q562 q53)
   have q564 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q545 q556) (Cash.Proof.node q562 q53)
   have q565 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q16) rfl
   have q566 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q57) rfl
   have q567 := Cash.Proof.mulL _ _ _ _ _ _ q565 q566 (@Cash.Proof.aj ℝ q4 q17 q553)
   have q568 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q462 rfl
   have q569 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q74 rfl
   have q570 := @Cash.Proof.mulL ℝ _ q291 q60 (Cash.Proof.leaf ⟨1, 0, 0⟩ q162) q558 q560 (Cash.Proof.node q558 q560) q568 q569 (@Cash.Proof.aj ℝ q4 q558 q560)
   have q571 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q17 q553) (Cash.Proof.node q558 q560)
   have q572 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q567 q570 q571) (Cash.Proof.mulR _ _ _ _ _ _ q551 q548 q552) (Cash.Proof.both _ _ _ _ _ _ _ q557 q563 q564)
   have q573 := Cash.Proof.hmul _ _ _ _ _ q241 (Cash.Proof.certify _ _ _ _ q71 q72) q572
   have q574 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125, 0, 125⟩) (⟨125, 0, 125⟩) (@Cash.Proof.epsR ℝ q4 q476) rfl
   have q575 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125, 0, 125⟩) (⟨125, 0, 125⟩) (@Cash.Proof.epsR ℝ q4 q16) rfl
   have q576 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125, 0, 125⟩) (⟨125, 0, 125⟩) (@Cash.Proof.epsR ℝ q4 q546) (@Eq.refl Bool true)
   have q577 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125, 0, 125⟩) (⟨125, 0, 125⟩) (@Cash.Proof.epsR ℝ q4 q57) rfl
   let q578 := Cash.Proof.leaf ⟨125, 0, 125⟩ q546
   let q579 := Cash.Proof.leaf ⟨125, 0, 125⟩ q57
   have q580 := Cash.Proof.mulL _ _ _ _ _ _ q576 q577 (@Cash.Proof.aj ℝ q4 q578 q579)
   let q581 := Cash.Proof.leaf ⟨125, 0, 125⟩ q16
   let q582 := Cash.Proof.node q578 q579
   have q583 := Cash.Proof.mulL _ _ _ _ _ _ q575 q580 (@Cash.Proof.aj ℝ q4 q581 q582)
   let q584 := Cash.Proof.leaf ⟨125, 0, 125⟩ q476
   let q585 := Cash.Proof.node q581 q582
   have q586 := Cash.Proof.mulL _ _ _ _ _ _ q574 q583 (@Cash.Proof.aj ℝ q4 q584 q585)
   have q587 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨125, 0, 125⟩) (⟨0, 125, 125⟩) (@Cash.Proof.epsR ℝ q4 q50) rfl
   have q588 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨125, 0, 125⟩) (⟨0, 125, 125⟩) (@Cash.Proof.epsR ℝ q4 q76) rfl
   have q589 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨125, 0, 125⟩) (⟨0, 125, 125⟩) (@Cash.Proof.epsR ℝ q4 q10) rfl
   have q590 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨125, 0, 125⟩) (⟨0, 125, 125⟩) (@Cash.Proof.epsR ℝ q4 q466) rfl
   let q591 := Cash.Proof.leaf ⟨0, 125, 125⟩ q10
   let q592 := Cash.Proof.leaf ⟨0, 125, 125⟩ q466
   have q593 := Cash.Proof.mulL _ _ _ _ _ _ q589 q590 (@Cash.Proof.aj ℝ q4 q591 q592)
   let q594 := Cash.Proof.node q591 q592
   let q595 := Cash.Proof.leaf ⟨0, 125, 125⟩ q76
   have q596 := Cash.Proof.mulL _ _ _ _ _ _ q593 q588 (@Cash.Proof.aj ℝ q4 q594 q595)
   let q597 := Cash.Proof.leaf ⟨0, 125, 125⟩ q50
   have q598 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q594 q595) q597
   have q599 := Cash.Proof.mulL _ _ _ _ _ _ q586 (Cash.Proof.mulL _ _ _ _ _ _ q596 q587 q598) (@Cash.Proof.aj ℝ _ _ _)
   have q600 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q573 (@Cash.Proof.hpos ℝ q4 (⟨125, 0, 125⟩) rfl) q599
   have q601 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 6237500, 62⟩ Cash.Proof.eps) q584
   let q602 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 6237500, 62⟩ Cash.Proof.eps) q584
   have q603 := Cash.Proof.right0 _ _ _ _ _ q601 (@Cash.Proof.aj ℝ q4 q602 q585)
   let q604 := Cash.Proof.node q595 q539
   have q605 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q539 q595) (@Cash.Proof.aj ℝ q4 q594 q604)
   let q606 := Cash.Proof.node q594 q604
   have q607 := Cash.Proof.right0 _ _ _ _ _ q605 (@Cash.Proof.aj ℝ q4 q606 q597)
   have q608 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q602 q585) (Cash.Proof.node q606 q597)
   have q609 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q541 q600 (Cash.Proof.both _ _ _ _ _ _ _ q603 q607 q608)
   have q610 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 6237500, 62⟩) (⟨0, 6237374, 62⟩) rfl
   have q611 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 6237374, 62⟩ Cash.Proof.eps) q584
   let q612 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 6237374, 62⟩ Cash.Proof.eps) q584
   have q613 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 6237500, 62⟩ Cash.Proof.eps) q584 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 6237374, 62⟩ Cash.Proof.eps) q612 q610 q611
   let q614 := Cash.Proof.node q522 q523
   have q615 := Cash.Proof.left0 _ _ _ _ _ q613 (@Cash.Proof.aj ℝ q4 q612 q614)
   have q616 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q612 q614) q585
   let q617 := Cash.Proof.node q595 q337
   have q618 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q337 q595) (@Cash.Proof.aj ℝ q4 q617 q539)
   let q619 := Cash.Proof.node q617 q539
   have q620 := Cash.Proof.right1 _ _ _ _ _ q618 (@Cash.Proof.aj ℝ q4 q594 q619)
   have q621 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q594 q619) (Cash.Proof.node q90 q597)
   have q622 := Cash.Proof.both _ _ _ _ _ _ _ q620 (@Cash.Proof.aj ℝ q4 q90 q597) q621
   have q623 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q615 q616) q622 (@Cash.Proof.aj ℝ _ _ _)
   have q624 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q526 q609 q623
   have q625 := @Cash.Proof.cLeaf ℝ q4 q476 (⟨0, 125, 125⟩) (⟨125, 0, 125⟩) rfl
   have q626 := @Cash.Proof.left0 ℝ _ q492 q493 q584 Cash.Proof.z q493 q625 (@Cash.Proof.azl ℝ q4 q493)
   have q627 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 6237374, 62⟩ Cash.Proof.eps) q493
   let q628 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 6237374, 62⟩ Cash.Proof.eps) q493
   have q629 := @Cash.Proof.right1 ℝ _ (Cash.Proof.leaf ⟨0, 6237374, 62⟩ Cash.Proof.eps) q584 (Cash.Proof.node q492 q493) q493 q628 q626 q627
   let q630 := Cash.Proof.node q500 q614
   have q631 := Cash.Proof.both _ _ _ _ _ _ _ q629 (@Cash.Proof.aj ℝ q4 q500 q614) (@Cash.Proof.aj ℝ q4 q628 q630)
   have q632 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q628 q630) q585
   have q633 := @Cash.Proof.cLeaf ℝ q4 q466 (⟨125, 0, 125⟩) (⟨0, 125, 125⟩) rfl
   have q634 := @Cash.Proof.left1 ℝ _ q504 q505 q592 Cash.Proof.z q504 q633 (@Cash.Proof.azr ℝ q4 q504)
   let q635 := Cash.Proof.node q591 q504
   have q636 := @Cash.Proof.right1 ℝ _ q591 q592 (Cash.Proof.node q504 q505) q504 q635 q634 (@Cash.Proof.aj ℝ q4 q591 q504)
   have q637 := Cash.Proof.right0 _ _ _ _ _ q636 (@Cash.Proof.aj ℝ q4 q635 q619)
   let q638 := Cash.Proof.node q512 q90
   have q639 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q512 q90) (@Cash.Proof.aj ℝ q4 q638 q597)
   have q640 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q635 q619) (Cash.Proof.node q638 q597)
   have q641 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q631 q632) (Cash.Proof.both _ _ _ _ _ _ _ q637 q639 q640) (@Cash.Proof.aj ℝ _ _ _)
   have q642 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q515 q624 q641
   have q643 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q21) rfl
   have q644 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q16) rfl
   let q645 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
   have q646 := Cash.Proof.mulL _ _ _ _ _ _ q643 q644 (@Cash.Proof.aj ℝ q4 q645 q291)
   have q647 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q10) rfl
   have q648 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q13) rfl
   let q649 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
   have q650 := Cash.Proof.mulL _ _ _ _ _ _ q647 q648 (@Cash.Proof.aj ℝ q4 q284 q649)
   let q651 := Cash.Proof.node q645 q291
   let q652 := Cash.Proof.node q284 q649
   have q653 := Cash.Proof.mulL _ _ _ _ _ _ q646 q650 (@Cash.Proof.aj ℝ q4 q651 q652)
   let q654 := Cash.Proof.leaf ⟨1, 0, 0⟩ q485
   let q655 := Cash.Proof.leaf ⟨0, 1, 0⟩ q478
   let q656 := Cash.Proof.node q654 q645
   have q657 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q645 q654) (@Cash.Proof.aj ℝ q4 q655 q656)
   let q658 := Cash.Proof.node q655 q656
   have q659 := Cash.Proof.left0 _ _ _ _ _ q657 (@Cash.Proof.aj ℝ q4 q658 q291)
   let q660 := Cash.Proof.leaf ⟨1, 0, 0⟩ q468
   let q661 := Cash.Proof.node q284 q660
   have q662 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q660 q284) (@Cash.Proof.aj ℝ q4 q661 q649)
   let q663 := Cash.Proof.node q661 q649
   let q664 := Cash.Proof.leaf ⟨0, 1, 0⟩ q459
   have q665 := Cash.Proof.left0 _ _ _ _ _ q662 (@Cash.Proof.aj ℝ q4 q663 q664)
   have q666 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q658 q291) (Cash.Proof.node q663 q664)
   have q667 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q21) rfl
   have q668 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q16) rfl
   have q669 := @Cash.Proof.mulL ℝ _ q645 q291 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q645 q291 q651 q667 q668 (@Cash.Proof.aj ℝ q4 q645 q291)
   have q670 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q456 rfl
   have q671 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q464 rfl
   have q672 := @Cash.Proof.mulL ℝ _ q645 q291 q142 q664 q660 (Cash.Proof.node q660 q664) q670 q671 (@Cash.Proof.ajs ℝ q4 q664 q660)
   have q673 := @Cash.Proof.aj ℝ q4 q651 (Cash.Proof.node q660 q664)
   have q674 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q10) rfl
   have q675 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q13) rfl
   have q676 := Cash.Proof.mulL _ _ _ _ _ _ q674 q675 (@Cash.Proof.aj ℝ q4 q284 q649)
   have q677 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q474 rfl
   have q678 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q482 rfl
   have q679 := @Cash.Proof.mulL ℝ _ q284 q649 q142 q655 q654 (Cash.Proof.node q655 q654) q677 q678 (@Cash.Proof.aj ℝ q4 q655 q654)
   have q680 := @Cash.Proof.ajs ℝ q4 q652 (Cash.Proof.node q655 q654)
   have q681 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q669 q672 q673) (Cash.Proof.mulR _ _ _ _ _ _ q676 q679 q680) (Cash.Proof.both _ _ _ _ _ _ _ q659 q665 q666)
   have q683 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨55, 0, 55⟩) (⟨0, 55, 55⟩) (@Cash.Proof.epsR ℝ q4 q16) rfl
   have q684 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨55, 0, 55⟩) (⟨0, 55, 55⟩) (@Cash.Proof.epsR ℝ q4 q478) rfl
   have q685 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨55, 0, 55⟩) (⟨55, 0, 55⟩) (@Cash.Proof.epsR ℝ q4 q485) rfl
   have q686 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨55, 0, 55⟩) (⟨55, 0, 55⟩) (@Cash.Proof.epsR ℝ q4 q21) rfl
   let q687 := Cash.Proof.leaf ⟨55, 0, 55⟩ q485
   let q688 := Cash.Proof.leaf ⟨55, 0, 55⟩ q21
   have q689 := Cash.Proof.mulL _ _ _ _ _ _ q685 q686 (@Cash.Proof.aj ℝ q4 q687 q688)
   let q690 := Cash.Proof.leaf ⟨0, 55, 55⟩ q478
   let q691 := Cash.Proof.node q687 q688
   have q692 := Cash.Proof.mulL _ _ _ _ _ _ q684 q689 (@Cash.Proof.aj ℝ q4 q690 q691)
   let q693 := Cash.Proof.leaf ⟨0, 55, 55⟩ q16
   have q694 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q690 q691) q693
   have q695 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨55, 0, 55⟩) (⟨0, 55, 55⟩) (@Cash.Proof.epsR ℝ q4 q459) rfl
   have q696 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨55, 0, 55⟩) (⟨0, 55, 55⟩) (@Cash.Proof.epsR ℝ q4 q13) rfl
   have q697 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨55, 0, 55⟩) (⟨55, 0, 55⟩) (@Cash.Proof.epsR ℝ q4 q10) rfl
   have q698 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨55, 0, 55⟩) (⟨55, 0, 55⟩) (@Cash.Proof.epsR ℝ q4 q468) rfl
   let q699 := Cash.Proof.leaf ⟨55, 0, 55⟩ q10
   let q700 := Cash.Proof.leaf ⟨55, 0, 55⟩ q468
   have q701 := Cash.Proof.mulL _ _ _ _ _ _ q697 q698 (@Cash.Proof.aj ℝ q4 q699 q700)
   let q702 := Cash.Proof.node q699 q700
   have q703 := @Cash.Proof.aj ℝ q4 q702 (Cash.Proof.leaf ⟨0, 55, 55⟩ q13)
   let q704 := Cash.Proof.leaf ⟨0, 55, 55⟩ q459
   have q705 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q702 (Cash.Proof.leaf ⟨0, 55, 55⟩ q13)) q704
   have q706 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q701 q696 q703) q695 q705
   have q707 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q692 q683 q694) q706 (@Cash.Proof.aj ℝ _ _ _)
   have q708 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50000, 0, 0⟩) (⟨50000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q44) rfl
   have q709 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q710 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q4 q21) rfl
   let q711 := Cash.Proof.leaf ⟨0, 1, 1⟩ q21
   have q712 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q711
   let q713 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q711
   let q714 := Cash.Proof.leaf ⟨50000, 0, 0⟩ q44
   have q715 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q709 q710 q712) q708 (@Cash.Proof.aj ℝ q4 q713 q714)
   have q716 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q272) rfl
   have q717 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) q312 rfl
   have q718 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q711 q314 q314 q316 q320 q716 q717 (@Cash.Proof.ajs ℝ q4 q314 q316)
   have q719 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000, 0, 0⟩) (⟨0, 50000, 0⟩) (Cash.Proof.preL q5 _ _ _ 1 q318) rfl
   have q720 := @Cash.Proof.mulR ℝ _ q713 q714 q314 q320 q322 (Cash.Proof.node q320 q322) q718 q719 (@Cash.Proof.aj ℝ q4 q320 q322)
   have q721 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q713 q714) (Cash.Proof.node q320 q322)
   have q722 := Cash.Proof.heqMul _ _ _ q536 (Cash.Proof.mulL _ _ _ _ _ _ q715 q720 q721)
   have q723 := Cash.Proof.mLeaf _ _ _ (⟨50000, 0, 0⟩) (⟨0, 1, 62⟩) (⟨0, 50000, 62⟩) (@Cash.Proof.epsR ℝ q4 q44) rfl
   have q724 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 62⟩) (⟨0, 1, 62⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q725 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 62⟩) (⟨1, 0, 125⟩) (@Cash.Proof.epsR ℝ q4 q21) rfl
   let q726 := Cash.Proof.leaf ⟨1, 0, 125⟩ q21
   have q727 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 62⟩ Cash.Proof.eps) q726
   let q728 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 62⟩ Cash.Proof.eps) q726
   let q729 := Cash.Proof.leaf ⟨0, 50000, 62⟩ q44
   have q730 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q724 q725 q727) q723 (@Cash.Proof.aj ℝ q4 q728 q729)
   have q731 := Cash.Proof.mLeaf _ _ _ (⟨0, 50000, 0⟩) (⟨0, 1, 62⟩) (⟨50000, 0, 62⟩) (@Cash.Proof.epsR ℝ q4 q321) rfl
   have q732 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 62⟩) (⟨0, 1, 125⟩) (@Cash.Proof.epsR ℝ q4 q315) rfl
   have q733 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 62⟩) (⟨1, 0, 62⟩) (@Cash.Proof.epsR ℝ q4 q272) rfl
   let q734 := Cash.Proof.leaf ⟨0, 1, 125⟩ q315
   let q735 := Cash.Proof.leaf ⟨1, 0, 62⟩ q272
   have q736 := Cash.Proof.mulL _ _ _ _ _ _ q732 q733 (@Cash.Proof.aj ℝ q4 q734 q735)
   let q737 := Cash.Proof.node q734 q735
   let q738 := Cash.Proof.leaf ⟨50000, 0, 62⟩ q321
   have q739 := Cash.Proof.mulL _ _ _ _ _ _ q736 q731 (@Cash.Proof.aj ℝ q4 q737 q738)
   have q740 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q728 q729) (Cash.Proof.node q737 q738)
   have q741 := Cash.Proof.heqMul _ _ _ q722 (Cash.Proof.mulL _ _ _ _ _ _ q730 q739 q740)
   let q742 := Cash.Proof.node q729 q553
   have q743 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q729 q553) (@Cash.Proof.aj ℝ q4 q728 q742)
   let q744 := Cash.Proof.node q735 q649
   have q745 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q735 q649) (@Cash.Proof.aj ℝ q4 q734 q744)
   let q746 := Cash.Proof.node q734 q744
   let q747 := Cash.Proof.node q738 q341
   have q748 := Cash.Proof.both _ _ _ _ _ _ _ q745 (@Cash.Proof.aj ℝ q4 q738 q341) (@Cash.Proof.aj ℝ q4 q746 q747)
   have q749 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q728 q742) (Cash.Proof.node q746 q747)
   have q750 := Cash.Proof.hadd _ _ _ _ _ q741 q66 (Cash.Proof.both _ _ _ _ _ _ _ q743 q748 q749)
   have q751 := @Cash.Proof.ajs ℝ q4 q690 (Cash.Proof.leaf ⟨0, 1, 62⟩ Cash.Proof.eps)
   have q752 := @Cash.Proof.aLeaf ℝ q4 q21 (⟨55, 0, 55⟩) (⟨1, 0, 125⟩) (⟨499, 0, 503⟩) rfl
   let q753 := Cash.Proof.leaf ⟨499, 0, 503⟩ q21
   have q754 := Cash.Proof.left1 _ _ _ _ _ q752 (@Cash.Proof.aj ℝ q4 q687 q753)
   let q755 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 62⟩ Cash.Proof.eps) q690
   let q756 := Cash.Proof.node q687 q753
   have q757 := Cash.Proof.both _ _ _ _ _ _ _ q751 q754 (@Cash.Proof.aj ℝ q4 q755 q756)
   let q758 := Cash.Proof.node q755 q756
   have q759 := @Cash.Proof.aj ℝ q4 q758 (Cash.Proof.node q693 q742)
   have q760 := Cash.Proof.both _ _ _ _ _ _ _ q757 (@Cash.Proof.aj ℝ q4 q693 q742) q759
   let q761 := Cash.Proof.node q700 q734
   have q762 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q700 q734) (@Cash.Proof.aj ℝ q4 q699 q761)
   have q763 := @Cash.Proof.aLeaf ℝ q4 q13 (⟨0, 55, 55⟩) (⟨0, 1, 0⟩) (⟨0, 111, 55⟩) rfl
   let q764 := Cash.Proof.leaf ⟨0, 111, 55⟩ q13
   let q765 := Cash.Proof.node q735 q764
   have q766 := @Cash.Proof.right1 ℝ _ q735 q649 (Cash.Proof.leaf ⟨0, 55, 55⟩ q13) q764 q765 q763 (@Cash.Proof.aj ℝ q4 q735 q764)
   let q767 := Cash.Proof.node q699 q761
   have q768 := Cash.Proof.both _ _ _ _ _ _ _ q762 q766 (@Cash.Proof.aj ℝ q4 q767 q765)
   let q769 := Cash.Proof.node q704 q747
   have q770 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q767 q765) q769
   have q771 := Cash.Proof.both _ _ _ _ _ _ _ q768 (@Cash.Proof.aj ℝ q4 q704 q747) q770
   have q772 := Cash.Proof.both _ _ _ _ _ _ _ q760 q771 (@Cash.Proof.aj ℝ _ _ _)
   have q774 := @Cash.Proof.preL ℝ _ q5 Cash.Proof.eps q50 q50 1 (@Cash.Proof.epsL ℝ q4 q50)
   have q775 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 199⟩) (⟨0, 1, 199⟩) q774 (@Eq.refl Bool true)
   let q776 := Cash.Proof.leaf ⟨1, 0, 0⟩ q272
   let q777 := Cash.Proof.leaf ⟨0, 1, 199⟩ q546
   have q778 := Cash.Proof.mulR _ _ _ _ _ _ q307 q775 (@Cash.Proof.ajs ℝ q4 q776 q777)
   have q779 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q44) rfl
   have q780 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 199⟩) (⟨1, 0, 199⟩) (@Cash.Proof.epsL ℝ q4 q50) rfl
   let q781 := Cash.Proof.leaf ⟨0, 1, 0⟩ q44
   let q782 := Cash.Proof.leaf ⟨1, 0, 199⟩ q50
   have q783 := Cash.Proof.mulR _ _ _ _ _ _ q779 q780 (@Cash.Proof.aj ℝ q4 q781 q782)
   have q784 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q781 q777) (Cash.Proof.node q776 q782)
   have q785 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q781 q777) (@Cash.Proof.ajs ℝ q4 q782 q776) q784
   have q786 := Cash.Proof.mLeaf _ _ _ (⟨200, 0, 0⟩) (⟨1, 0, 199⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q44) rfl
   have q787 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 199⟩) (⟨0, 1, 199⟩) (@Cash.Proof.epsR ℝ q4 q50) rfl
   have q788 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q44) (Cash.Proof.leaf ⟨0, 1, 199⟩ q50)
   have q789 := Cash.Proof.hmul _ _ _ _ _ q56 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 199⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q786 q787 q788)
   have q790 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.certify _ _ _ _ q71 q72) q789 (Cash.Proof.mulL _ _ _ _ _ _ q783 q778 q785)
   have q791 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨12500, 0, 62⟩) (⟨0, 12500, 62⟩) (@Cash.Proof.epsR ℝ q4 q44) rfl
   have q792 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 199⟩) (⟨12500, 0, 62⟩) (⟨0, 125, 125⟩) (@Cash.Proof.epsR ℝ q4 q546) rfl
   let q793 := Cash.Proof.leaf ⟨0, 12500, 62⟩ q44
   let q794 := Cash.Proof.leaf ⟨0, 125, 125⟩ q546
   have q795 := Cash.Proof.mulL _ _ _ _ _ _ q791 q792 (@Cash.Proof.aj ℝ q4 q793 q794)
   have q796 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12500, 0, 62⟩) (⟨12500, 0, 62⟩) (@Cash.Proof.epsR ℝ q4 q272) rfl
   have q797 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 199⟩) (⟨12500, 0, 62⟩) (⟨125, 0, 125⟩) (@Cash.Proof.epsR ℝ q4 q50) rfl
   let q798 := Cash.Proof.leaf ⟨12500, 0, 62⟩ q272
   let q799 := Cash.Proof.leaf ⟨125, 0, 125⟩ q50
   have q800 := Cash.Proof.mulL _ _ _ _ _ _ q796 q797 (@Cash.Proof.aj ℝ q4 q798 q799)
   let q801 := Cash.Proof.node q798 q799
   have q802 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q793 q794) q801
   have q803 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q790 (@Cash.Proof.hpos ℝ q4 (⟨12500, 0, 62⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q795 q800 q802)
   have q804 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨49900, 0, 62⟩) (⟨49900, 0, 62⟩) (@Cash.Proof.epsR ℝ q4 q44) rfl
   have q805 := Cash.Proof.hmul _ _ _ _ _ q306 (@Cash.Proof.hpos ℝ q4 (⟨49900, 0, 62⟩) rfl) q804
   have q806 := @Cash.Proof.aLeaf ℝ q4 q44 (⟨0, 12500, 62⟩) (⟨49900, 0, 62⟩) (⟨37400, 0, 62⟩) rfl
   let q807 := Cash.Proof.leaf ⟨37400, 0, 62⟩ q44
   have q808 := Cash.Proof.left0 _ _ _ _ _ q806 (@Cash.Proof.aj ℝ q4 q807 q794)
   have q809 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q807 q794) q801
   have q810 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q803 q805 (Cash.Proof.left0 _ _ _ _ _ q808 q809)
   have q811 := @Cash.Proof.aLeaf ℝ q4 q44 (⟨0, 50000, 62⟩) (⟨37400, 0, 62⟩) (⟨0, 200, 0⟩) rfl
   let q812 := Cash.Proof.leaf ⟨0, 200, 0⟩ q44
   let q813 := Cash.Proof.node q794 q553
   have q814 := Cash.Proof.both _ _ _ _ _ _ _ q811 (@Cash.Proof.ajs ℝ q4 q553 q794) (@Cash.Proof.aj ℝ q4 q812 q813)
   let q815 := Cash.Proof.node q812 q813
   have q816 := Cash.Proof.left1 _ _ _ _ _ q814 (@Cash.Proof.aj ℝ q4 q693 q815)
   have q817 := @Cash.Proof.aj ℝ q4 q758 (Cash.Proof.node q693 q815)
   have q818 := @Cash.Proof.aLeaf ℝ q4 q272 (⟨1, 0, 62⟩) (⟨12500, 0, 62⟩) (⟨1389, 0, 6⟩) rfl
   let q819 := Cash.Proof.leaf ⟨1389, 0, 6⟩ q272
   have q820 := Cash.Proof.left0 _ _ _ _ _ q818 (@Cash.Proof.aj ℝ q4 q819 q764)
   let q821 := Cash.Proof.node q819 q764
   have q822 := Cash.Proof.left1 _ _ _ _ _ q820 (@Cash.Proof.aj ℝ q4 q767 q821)
   have q823 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q767 q821) (Cash.Proof.node q769 q799)
   have q824 := Cash.Proof.both _ _ _ _ _ _ _ q822 (@Cash.Proof.aj ℝ q4 q769 q799) q823
   have q825 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q816 q817) q824 (@Cash.Proof.aj ℝ _ _ _)
   have q827 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨0, 6237374, 62⟩) (⟨0, 1, 62⟩) (⟨0, 2079125, 20⟩) rfl
   have q828 := @Cash.Proof.cLeaf ℝ q4 q478 (⟨55, 0, 55⟩) (⟨0, 55, 55⟩) rfl
   have q829 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨0, 2079125, 20⟩ Cash.Proof.eps)
   have q830 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 6237374, 62⟩ Cash.Proof.eps) q493 (Cash.Proof.leaf ⟨0, 1, 62⟩ Cash.Proof.eps) q690 (Cash.Proof.leaf ⟨0, 2079125, 20⟩ Cash.Proof.eps) Cash.Proof.z (Cash.Proof.leaf
     ⟨0, 2079125, 20⟩ Cash.Proof.eps) q827 q828 q829
   have q831 := @Cash.Proof.cLeaf ℝ q4 q485 (⟨0, 55, 55⟩) (⟨55, 0, 55⟩) rfl
   have q832 := @Cash.Proof.left1 ℝ _ q497 q498 q687 Cash.Proof.z q497 q831 (@Cash.Proof.azr ℝ q4 q497)
   let q833 := Cash.Proof.node q522 q753
   have q834 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q522 q753) (@Cash.Proof.aj ℝ q4 q833 q523)
   let q835 := Cash.Proof.node q833 q523
   have q836 := Cash.Proof.both _ _ _ _ _ _ _ q832 q834 (@Cash.Proof.aj ℝ q4 q497 q835)
   have q837 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2079125, 20⟩ Cash.Proof.eps) (Cash.Proof.node q497 q835)
   have q838 := @Cash.Proof.aLeaf ℝ q4 q16 (⟨125, 0, 125⟩) (⟨0, 55, 55⟩) (⟨5, 0, 503⟩) rfl
   have q839 := @Cash.Proof.cLeaf ℝ q4 q546 (⟨125, 0, 125⟩) (⟨0, 125, 125⟩) rfl
   have q840 := @Cash.Proof.aLeaf ℝ q4 q57 (⟨125, 0, 125⟩) (⟨1, 0, 0⟩) (⟨251, 0, 125⟩) rfl
   let q841 := Cash.Proof.leaf ⟨251, 0, 125⟩ q57
   have q842 := Cash.Proof.both _ _ _ _ _ _ _ q839 q840 (@Cash.Proof.azl ℝ q4 q841)
   have q843 := Cash.Proof.right1 _ _ _ _ _ q842 (@Cash.Proof.aj ℝ q4 q812 q841)
   have q844 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨5, 0, 503⟩ q16) (Cash.Proof.node q812 q841)
   have q845 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q830 q836 q837) (Cash.Proof.both _ _ _ _ _ _ _ q838 q843 q844) (@Cash.Proof.aj ℝ _ _ _)
   have q846 := @Cash.Proof.aLeaf ℝ q4 q10 (⟨0, 125, 125⟩) (⟨55, 0, 55⟩) (⟨0, 5, 503⟩) rfl
   have q847 := @Cash.Proof.cLeaf ℝ q4 q468 (⟨0, 55, 55⟩) (⟨55, 0, 55⟩) rfl
   have q848 := @Cash.Proof.right0 ℝ _ q700 q734 q504 Cash.Proof.z q734 q847 (@Cash.Proof.azl ℝ q4 q734)
   let q849 := Cash.Proof.leaf ⟨0, 5, 503⟩ q10
   have q850 := Cash.Proof.both _ _ _ _ _ _ _ q846 q848 (@Cash.Proof.aj ℝ q4 q849 q734)
   have q851 := @Cash.Proof.aLeaf ℝ q4 q272 (⟨6237500, 0, 62⟩) (⟨1389, 0, 6⟩) (⟨6250001, 0, 62⟩) rfl
   let q852 := Cash.Proof.leaf ⟨6250001, 0, 62⟩ q272
   have q853 := Cash.Proof.right0 _ _ _ _ _ q851 (@Cash.Proof.aj ℝ q4 q852 q764)
   let q854 := Cash.Proof.node q852 q764
   have q855 := Cash.Proof.left1 _ _ _ _ _ q853 (@Cash.Proof.aj ℝ q4 q617 q854)
   have q856 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q849 q734) (Cash.Proof.node q617 q854)
   have q857 := @Cash.Proof.cLeaf ℝ q4 q50 (⟨0, 125, 125⟩) (⟨125, 0, 125⟩) rfl
   have q858 := @Cash.Proof.cLeaf ℝ q4 q459 (⟨55, 0, 55⟩) (⟨0, 55, 55⟩) rfl
   have q859 := @Cash.Proof.left0 ℝ _ q509 q510 q704 Cash.Proof.z q510 q858 (@Cash.Proof.azl ℝ q4 q510)
   have q860 := @Cash.Proof.cLeaf ℝ q4 q80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q861 := @Cash.Proof.right1 ℝ _ q738 q341 q90 Cash.Proof.z q738 q860 (@Cash.Proof.azr ℝ q4 q738)
   have q862 := @Cash.Proof.both ℝ _ q512 q90 q704 q747 q510 q738 (Cash.Proof.node q510 q738) q859 q861 (@Cash.Proof.aj ℝ q4 q510 q738)
   have q863 := Cash.Proof.both _ _ _ _ _ _ _ q862 q857 (@Cash.Proof.azr ℝ q4 (Cash.Proof.node q510 q738))
   have q864 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q850 q855 q856) q863 (@Cash.Proof.aj ℝ _ _ _)
   have q865 := Cash.Proof.both _ _ _ _ _ _ _ q845 q864 (@Cash.Proof.aj ℝ _ _ _)
   have q867 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2079125, 0, 20⟩) (⟨0, 2079125, 20⟩) rfl
   have q868 := @Cash.Proof.cLeaf ℝ q4 q83 (⟨0, 125, 125⟩) (⟨125, 0, 125⟩) rfl
   have q869 := @Cash.Proof.cLeaf ℝ q4 q151 (⟨0, 687500, 6⟩) (⟨687500, 0, 6⟩) rfl
   have q870 := @Cash.Proof.cLeaf ℝ q4 q21 (⟨0, 499, 503⟩) (⟨499, 0, 503⟩) rfl
   have q871 := @Cash.Proof.both ℝ _ q220 q115 q522 q753 Cash.Proof.z Cash.Proof.z Cash.Proof.z q869 q870 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q872 := @Cash.Proof.cLeaf ℝ q4 q366 (⟨6250000, 0, 62⟩) (⟨0, 6250000, 62⟩) rfl
   have q873 := @Cash.Proof.both ℝ _ q225 q376 q833 q523 Cash.Proof.z Cash.Proof.z Cash.Proof.z q871 q872 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q874 := @Cash.Proof.both ℝ _ q101 q422 q497 q835 Cash.Proof.z Cash.Proof.z Cash.Proof.z q868 q873 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q875 := Cash.Proof.both _ _ _ _ _ _ _ q867 q874 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q876 := @Cash.Proof.cLeaf ℝ q4 q16 (⟨0, 5, 503⟩) (⟨5, 0, 503⟩) rfl
   have q877 := @Cash.Proof.cLeaf ℝ q4 q57 (⟨0, 251, 125⟩) (⟨251, 0, 125⟩) rfl
   have q878 := @Cash.Proof.right1 ℝ _ q812 q841 q431 Cash.Proof.z q812 q877 (@Cash.Proof.azr ℝ q4 q812)
   have q879 := @Cash.Proof.both ℝ _ q429 q431 (Cash.Proof.leaf ⟨5, 0, 503⟩ q16) (Cash.Proof.node q812 q841) Cash.Proof.z q812 q812 q876 q878 (@Cash.Proof.azl ℝ q4 q812)
   have q880 := Cash.Proof.both _ _ _ _ _ _ _ q875 q879 (@Cash.Proof.azl ℝ q4 q812)
   have q881 := @Cash.Proof.cLeaf ℝ q4 q10 (⟨5, 0, 503⟩) (⟨0, 5, 503⟩) rfl
   have q882 := @Cash.Proof.cLeaf ℝ q4 q315 (⟨1, 0, 125⟩) (⟨0, 1, 125⟩) rfl
   have q883 := @Cash.Proof.both ℝ _ q436 q328 q849 q734 Cash.Proof.z Cash.Proof.z Cash.Proof.z q881 q882 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q884 := @Cash.Proof.cLeaf ℝ q4 q76 (⟨125, 0, 125⟩) (⟨0, 125, 125⟩) rfl
   have q885 := @Cash.Proof.cLeaf ℝ q4 q147 (⟨0, 100000, 0⟩) (⟨100000, 0, 0⟩) rfl
   have q886 := @Cash.Proof.both ℝ _ q106 q439 q595 q337 Cash.Proof.z Cash.Proof.z Cash.Proof.z q884 q885 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q887 := @Cash.Proof.cLeaf ℝ q4 q272 (⟨0, 6250001, 62⟩) (⟨6250001, 0, 62⟩) rfl
   have q888 := @Cash.Proof.cLeaf ℝ q4 q13 (⟨111, 0, 55⟩) (⟨0, 111, 55⟩) rfl
   have q889 := @Cash.Proof.both ℝ _ q403 q125 q852 q764 Cash.Proof.z Cash.Proof.z Cash.Proof.z q887 q888 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q890 := @Cash.Proof.both ℝ _ q441 q442 q617 q854 Cash.Proof.z Cash.Proof.z Cash.Proof.z q886 q889 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q891 := @Cash.Proof.both ℝ _ (Cash.Proof.node q436 q328) (Cash.Proof.node q441 q442) (Cash.Proof.node q849 q734) (Cash.Proof.node q617 q854) Cash.Proof.z Cash.Proof.z Cash.Proof.z q883 q890 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q892 := @Cash.Proof.cLeaf ℝ q4 q267 (⟨125, 0, 125⟩) (⟨0, 125, 125⟩) rfl
   have q893 := @Cash.Proof.cLeaf ℝ q4 q321 (⟨0, 50000, 62⟩) (⟨50000, 0, 62⟩) rfl
   have q894 := @Cash.Proof.both ℝ _ q278 q331 q510 q738 Cash.Proof.z Cash.Proof.z Cash.Proof.z q892 q893 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q895 := @Cash.Proof.left0 ℝ _ (Cash.Proof.node q278 q331) q285 (Cash.Proof.node q510 q738) Cash.Proof.z q285 q894 (@Cash.Proof.azl ℝ q4 q285)
   have q896 := Cash.Proof.both _ _ _ _ _ _ _ q891 q895 (@Cash.Proof.azl ℝ q4 q285)
   have q897 := Cash.Proof.both _ _ _ _ _ _ _ q880 q896 (@Cash.Proof.aj ℝ q4 q812 q285)
   have q902 := Cash.Proof.normNeg _ _ _ q238 (@Cash.Proof.both ℝ _ _ q284 _ q15 _ _ _ (@Cash.Proof.both ℝ _ q291 q60 q17 q553 _ _ _ (@Cash.Proof.cLeaf ℝ _ q16 _ _ (@Eq.refl Bool true)) q62 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) q11
     (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
   have q903 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q49) q902 (@Cash.Proof.right1 ℝ _ _ q15 q285 _ _ (@Cash.Proof.ajs ℝ _ q285 q15) (@Cash.Proof.aj ℝ _ _ _))
   have q904 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q903 (And.left (And.right q240))
   have q905 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q462 rfl
   have q906 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99, 0, 99⟩) (⟨99, 0, 99⟩) q464 rfl
   have q907 := Cash.Proof.mulR _ _ _ _ _ _ q905 q906 (@Cash.Proof.ajs ℝ _ q558 _)
   have q908 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q74 rfl
   have q909 := Cash.Proof.preR (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q57)
   have q910 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99, 0, 99⟩) (⟨99, 0, 99⟩) q909 rfl
   have q911 := @Cash.Proof.ajs ℝ q4 q560 (Cash.Proof.leaf ⟨99, 0, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q57))
   have q912 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 99⟩ q468) q558) (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q57)) q560)
   have q913 := Cash.Proof.mulL _ _ _ _ _ _ q907 (Cash.Proof.mulR _ _ _ _ _ _ q908 q910 q911) q912
   have q914 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q472 rfl
   have q915 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨99, 0, 99⟩) (⟨0, 99, 99⟩) q474 rfl
   have q916 := Cash.Proof.mulR _ _ _ _ _ _ q914 q915 (@Cash.Proof.aj ℝ _ q545 _)
   have q917 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q543 rfl
   have q918 := Cash.Proof.preR (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q50)
   have q919 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99, 0, 99⟩) (⟨99, 0, 99⟩) q918 rfl
   have q920 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q546) (Cash.Proof.leaf ⟨99, 0, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q50))
   have q921 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q545 (Cash.Proof.leaf ⟨0, 99, 99⟩ q478)) (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q50)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q546))
   have q922 := Cash.Proof.mulL _ _ _ _ _ _ q916 (Cash.Proof.mulR _ _ _ _ _ _ q917 q919 q920) q921
   have q923 := Cash.Proof.mulL _ _ _ _ _ _ q913 q922 (@Cash.Proof.ajs ℝ _ _ _)
   have q924 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|a - q47|)) (@Cash.Proof.normNeg ℝ _ _ _ _ (Cash.Proof.normNeg _ _ _ q61 q63) (@Cash.Proof.both ℝ _ q553 q649 q60 q14 _ _ _ q58 (@Cash.Proof.cLeaf ℝ _ q13 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))) (@Cash.Proof.right1 ℝ _ q60 q14 q341 _ _ (@Cash.Proof.ajs ℝ _ q341 q14) (@Cash.Proof.aj ℝ _ q60 _))
   have q925 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 (a - q47)))
   have q926 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q924 (And.left q925)
   have q927 := Cash.Proof.mulL _ _ _ _ _ _ q648 q89 (@Cash.Proof.aj ℝ q4 q649 q90)
   have q928 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q482 rfl
   have q929 := Cash.Proof.preR (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q80)
   have q930 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q929 rfl
   have q931 := @Cash.Proof.aj ℝ q4 q654 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 q80))
   have q932 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q649 q90) (Cash.Proof.node q654 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 q80)))
   have q933 := Cash.Proof.mulR _ _ _ _ _ _ q927 (Cash.Proof.mulL _ _ _ _ _ _ q928 q930 q931) q932
   have q934 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q909 rfl
   have q935 := @Cash.Proof.aj ℝ q4 q553 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 q57))
   have q936 := @Cash.Proof.ajs ℝ q4 q553 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 q80))
   have q937 := @Cash.Proof.aj ℝ q4 q654 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 q80)) q553)
   have q938 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 q57)) q649
   have q939 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 q57)) q649) q90
   have q940 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q654 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 q80)) q553)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
     (Nat.cast k) 1 q57)) q649) q90)
   have q941 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q936 q937) (Cash.Proof.right0 _ _ _ _ _ q938 q939) q940
   have q942 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q566 q934 q935) q933 q941
   have q943 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q926 q210 q942
   have q944 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99, 0, 99⟩) (⟨99, 0, 99⟩) (@Cash.Proof.epsR ℝ q4 q485) rfl
   have q945 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99, 0, 99⟩) (⟨99, 0, 99⟩) (@Cash.Proof.epsR ℝ q4 q57) rfl
   have q946 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Nat.cast k) 1 q80)
   have q947 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99, 0, 99⟩) (⟨99, 0, 99⟩) q946 (@Eq.refl Bool true)
   have q948 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨99, 0, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q80)) (Cash.Proof.leaf ⟨99, 0, 99⟩ q57)
   have q949 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨99, 0, 99⟩ q485) (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q80)) (Cash.Proof.leaf ⟨99, 0, 99⟩ q57))
   have q950 := Cash.Proof.mulL _ _ _ _ _ _ q944 (Cash.Proof.mulL _ _ _ _ _ _ q947 q945 q948) q949
   have q951 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨99, 0, 99⟩) (⟨0, 99, 99⟩) (@Cash.Proof.epsR ℝ q4 q80) rfl
   have q952 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨99, 0, 99⟩) (⟨0, 99, 99⟩) (@Cash.Proof.epsR ℝ q4 q13) rfl
   have q953 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Nat.cast k) 1 q57)
   have q954 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨99, 0, 99⟩) (⟨0, 99, 99⟩) q953 (@Eq.refl Bool true)
   have q955 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 99, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q57)) (Cash.Proof.leaf ⟨0, 99, 99⟩ q13)
   have q956 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q57)) (Cash.Proof.leaf ⟨0, 99, 99⟩ q13)) (Cash.Proof.leaf ⟨0, 99, 99⟩ q80)
   have q957 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q954 q952 q955) q951 q956
   have q958 := Cash.Proof.mulL _ _ _ _ _ _ q950 q957 (@Cash.Proof.aj ℝ _ _ _)
   have q959 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q943 (@Cash.Proof.hpos ℝ q4 (⟨99, 0, 99⟩) rfl) q958
   have q960 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 99800, 0⟩ q151) (Cash.Proof.leaf ⟨99, 0, 99⟩ q485)
   have q961 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨99800, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 99⟩ q485) (Cash.Proof.leaf ⟨0, 99800, 0⟩ q151))
   have q962 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨99800, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 99⟩ q485) (Cash.Proof.leaf ⟨0, 99800, 0⟩ q151))) (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 99⟩
     (Cash.Proof.pre (Nat.cast k) 1 q80)) (Cash.Proof.leaf ⟨99, 0, 99⟩ q57))
   have q963 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q960 q961) q962
   have q964 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨99800, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 99⟩ q485) (Cash.Proof.leaf ⟨0, 99800, 0⟩ q151))) (Cash.Proof.node
     (Cash.Proof.leaf ⟨99, 0, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q80)) (Cash.Proof.leaf ⟨99, 0, 99⟩ q57))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q57)) (Cash.Proof.leaf
     ⟨0, 99, 99⟩ q13)) (Cash.Proof.leaf ⟨0, 99, 99⟩ q80))
   have q965 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99800, 0, 0⟩) (⟨99800, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q966 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨99800, 0, 0⟩) (⟨0, 99800, 0⟩) (@Cash.Proof.epsR ℝ q4 q151) rfl
   have q967 := Cash.Proof.mulL _ _ _ _ _ _ q965 q966 (@Cash.Proof.aj ℝ _ _ _)
   have q968 := Cash.Proof.heqMul _ _ _ (Or.resolve_left q157 q191) q967
   have q969 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q968 q959 (Cash.Proof.right0 _ _ _ _ _ q963 q964)
   have q970 := @Cash.Proof.aLeaf ℝ q4 q151 (⟨0, 99800, 0⟩) (⟨800, 0, 0⟩) (⟨0, 99000, 0⟩) rfl
   have q971 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨99, 0, 99⟩ q485) (Cash.Proof.leaf ⟨0, 99000, 0⟩ q151)
   have q972 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨99800, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 99⟩ q485) (Cash.Proof.leaf ⟨0, 99000, 0⟩ q151))
   have q973 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q970 q971) q972
   have q974 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨99800, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 99⟩ q485) (Cash.Proof.leaf ⟨0, 99000, 0⟩ q151))) (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 99⟩
     (Cash.Proof.pre (Nat.cast k) 1 q80)) (Cash.Proof.leaf ⟨99, 0, 99⟩ q57))
   have q975 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 99, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q57)) (Cash.Proof.leaf ⟨0, 800, 0⟩ q147)
   have q976 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q57)) (Cash.Proof.leaf ⟨0, 800, 0⟩ q147)) (Cash.Proof.leaf ⟨0, 99, 99⟩ q13)
   have q977 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q57)) (Cash.Proof.leaf ⟨0, 800, 0⟩ q147)) (Cash.Proof.leaf ⟨0, 99, 99⟩ q13)) (Cash.Proof.leaf ⟨0, 99, 99⟩ q80)
   have q978 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q975 q976) q977
   have q979 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨99800, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 99⟩ q485) (Cash.Proof.leaf ⟨0, 99000, 0⟩ q151))) (Cash.Proof.node
     (Cash.Proof.leaf ⟨99, 0, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q80)) (Cash.Proof.leaf ⟨99, 0, 99⟩ q57))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q57)) (Cash.Proof.leaf
     ⟨0, 800, 0⟩ q147)) (Cash.Proof.leaf ⟨0, 99, 99⟩ q13)) (Cash.Proof.leaf ⟨0, 99, 99⟩ q80))
   have q980 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q973 q974) q978 q979
   have q981 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨800, 0, 0⟩) (⟨800, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q151) rfl
   have q982 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨800, 0, 0⟩) (⟨0, 800, 0⟩) (@Cash.Proof.epsR ℝ q4 q147) rfl
   have q983 := Cash.Proof.mulL _ _ _ _ _ _ q981 q982 (@Cash.Proof.aj ℝ _ _ _)
   have q984 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q213 (@Cash.Proof.hpos ℝ q4 (⟨800, 0, 0⟩) rfl) q983
   have q985 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q969 q984 q980
   have q986 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q546) (Cash.Proof.leaf ⟨99, 0, 99⟩ q57)
   have q987 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨99, 0, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q80)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q546) (Cash.Proof.leaf ⟨99, 0, 99⟩ q57))
   have q988 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨99800, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 99⟩ q485) (Cash.Proof.leaf ⟨0, 99000, 0⟩ q151))) (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 99⟩
     (Cash.Proof.pre (Nat.cast k) 1 q80)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q546) (Cash.Proof.leaf ⟨99, 0, 99⟩ q57)))
   have q989 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q986 q987) q988
   have q990 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨200, 0, 0⟩ q272) (Cash.Proof.leaf ⟨0, 99, 99⟩ q13)
   have q991 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q57)) (Cash.Proof.leaf ⟨0, 800, 0⟩ q147)) (Cash.Proof.node (Cash.Proof.leaf ⟨200, 0, 0⟩ q272) (Cash.Proof.leaf
     ⟨0, 99, 99⟩ q13))
   have q992 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q57)) (Cash.Proof.leaf ⟨0, 800, 0⟩ q147)) (Cash.Proof.node (Cash.Proof.leaf ⟨200, 0, 0⟩ q272) (Cash.Proof.leaf
     ⟨0, 99, 99⟩ q13))) (Cash.Proof.leaf ⟨0, 99, 99⟩ q80)
   have q993 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q990 q991) q992
   have q994 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨99800, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 99⟩ q485) (Cash.Proof.leaf ⟨0, 99000, 0⟩ q151))) (Cash.Proof.node
     (Cash.Proof.leaf ⟨99, 0, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q80)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q546) (Cash.Proof.leaf ⟨99, 0, 99⟩ q57)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99, 99⟩
     (Cash.Proof.pre (Nat.cast k) 1 q57)) (Cash.Proof.leaf ⟨0, 800, 0⟩ q147)) (Cash.Proof.node (Cash.Proof.leaf ⟨200, 0, 0⟩ q272) (Cash.Proof.leaf ⟨0, 99, 99⟩ q13))) (Cash.Proof.leaf ⟨0, 99, 99⟩ q80))
   have q995 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q308 q789 q778
   have q996 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 199⟩) (⟨200, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q546) rfl
   have q997 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨200, 0, 0⟩) (⟨200, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q272) rfl
   have q998 := Cash.Proof.mulL _ _ _ _ _ _ q996 q997 (@Cash.Proof.aj ℝ _ _ _)
   have q999 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q995 (@Cash.Proof.hpos ℝ q4 (⟨200, 0, 0⟩) rfl) q998
   have q1000 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q999 q985 (Cash.Proof.both _ _ _ _ _ _ _ q989 q993 q994)
   have q1001 := @Cash.Proof.aLeaf ℝ q4 q546 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q1002 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨99, 0, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q50)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q546)
   have q1003 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q50)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q546)) (Cash.Proof.leaf ⟨99, 0, 99⟩ q57)
   have q1004 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1001 q1002) q1003
   have q1005 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨99, 0, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q80)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q50)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q546))
     (Cash.Proof.leaf ⟨99, 0, 99⟩ q57))
   have q1006 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q545 (Cash.Proof.leaf ⟨0, 99, 99⟩ q478)) (Cash.Proof.leaf ⟨99800, 0, 0⟩ Cash.Proof.eps)
   have q1007 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨99800, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q545 (Cash.Proof.leaf ⟨0, 99, 99⟩ q478))) (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 99⟩ q485) (Cash.Proof.leaf
     ⟨0, 99000, 0⟩ q151))
   have q1008 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨99800, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q545 (Cash.Proof.leaf ⟨0, 99, 99⟩ q478))) (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 99⟩ q485)
     (Cash.Proof.leaf ⟨0, 99000, 0⟩ q151))) (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q80)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q50))
     (Cash.Proof.leaf ⟨0, 2, 0⟩ q546)) (Cash.Proof.leaf ⟨99, 0, 99⟩ q57)))
   have q1009 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q1006 q1007) (Cash.Proof.right1 _ _ _ _ _ q1004 q1005) q1008
   have q1010 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast k) 1 q57) (⟨99, 0, 99⟩) (⟨0, 99, 99⟩) rfl
   have q1011 := Cash.Proof.left0 _ _ _ _ _ q1010 (@Cash.Proof.azl ℝ q4 q560)
   have q1012 := @Cash.Proof.aj ℝ q4 q560 (Cash.Proof.leaf ⟨0, 800, 0⟩ q147)
   have q1013 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q560 (Cash.Proof.leaf ⟨0, 800, 0⟩ q147)) (Cash.Proof.node (Cash.Proof.leaf ⟨200, 0, 0⟩ q272) (Cash.Proof.leaf ⟨0, 99, 99⟩ q13))
   have q1014 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q1011 q1012) q1013
   have q1015 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 99⟩ q468) q558) (Cash.Proof.node (Cash.Proof.node q560 (Cash.Proof.leaf ⟨0, 800, 0⟩ q147)) (Cash.Proof.node (Cash.Proof.leaf ⟨200, 0, 0⟩ q272) (Cash.Proof.leaf
     ⟨0, 99, 99⟩ q13)))
   have q1016 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 99⟩ q468) q558) (Cash.Proof.node (Cash.Proof.node q560 (Cash.Proof.leaf ⟨0, 800, 0⟩ q147)) (Cash.Proof.node (Cash.Proof.leaf ⟨200, 0, 0⟩ q272)
     (Cash.Proof.leaf ⟨0, 99, 99⟩ q13)))) (Cash.Proof.leaf ⟨0, 99, 99⟩ q80)
   have q1017 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1014 q1015) q1016
   have q1018 := Cash.Proof.both _ _ _ _ _ _ _ q1009 q1017 (@Cash.Proof.aj ℝ _ _ _)
   have q1019 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q904 q180 q923) q1000 q1018
   have q1020 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨99, 0, 99⟩) (⟨0, 99, 99⟩) (@Cash.Proof.epsR ℝ q4 q21) rfl
   have q1021 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨99, 0, 99⟩) (⟨0, 99, 99⟩) (@Cash.Proof.epsR ℝ q4 q16) rfl
   have q1022 := Cash.Proof.mulL _ _ _ _ _ _ q1020 q1021 (@Cash.Proof.aj ℝ _ _ _)
   have q1023 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99, 0, 99⟩) (⟨99, 0, 99⟩) (@Cash.Proof.epsR ℝ q4 q10) rfl
   have q1024 := Cash.Proof.mulL _ _ _ _ _ _ q1023 q952 (@Cash.Proof.aj ℝ _ _ _)
   have q1025 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99, 99⟩ q21) (Cash.Proof.leaf ⟨0, 99, 99⟩ q16)) (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 99⟩ q10) (Cash.Proof.leaf ⟨0, 99, 99⟩ q13))
   have q1028 := @Cash.Proof.ajs ℝ q4 q645 (Cash.Proof.leaf ⟨0, 1, 0⟩ q485)
   have q1029 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q478) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q485) q645)
   have q1030 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q478) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q485) q645)) q17
   have q1031 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q1028 q1029) q1030
   have q1032 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q468) q15
   have q1033 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ q468)) q14
   have q1034 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.node q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ q468)) q14) q664
   have q1035 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q1032 q1033) q1034
   have q1036 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q478) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q485) q645)) q17) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node q15 (Cash.Proof.leaf
     ⟨0, 1, 0⟩ q468)) q14) q664)
   have q1037 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q16) rfl
   have q1038 := Cash.Proof.mulL _ _ _ _ _ _ q667 q1037 (@Cash.Proof.aj ℝ q4 q645 q17)
   have q1039 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q464 rfl
   have q1040 := Cash.Proof.mulL _ _ _ _ _ _ q670 q1039 (@Cash.Proof.ajs ℝ _ q664 _)
   have q1041 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q645 q17) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q468) q664)
   have q1042 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q10) rfl
   have q1043 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q13) rfl
   have q1044 := Cash.Proof.mulL _ _ _ _ _ _ q1042 q1043 (@Cash.Proof.aj ℝ q4 q15 q14)
   have q1045 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q474 rfl
   have q1046 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q482 rfl
   have q1047 := Cash.Proof.mulL _ _ _ _ _ _ q1045 q1046 (@Cash.Proof.aj ℝ _ _ _)
   have q1048 := @Cash.Proof.ajs ℝ q4 q18 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q478) (Cash.Proof.leaf ⟨0, 1, 0⟩ q485))
   have q1049 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q1038 q1040 q1041) (Cash.Proof.mulR _ _ _ _ _ _ q1044 q1047 q1048) (Cash.Proof.both _ _ _ _ _ _ _ q1031 q1035 q1036)
   have q1050 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99, 0, 99⟩) (⟨99, 0, 99⟩) (@Cash.Proof.epsR ℝ q4 q16) rfl
   have q1051 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99, 0, 99⟩) (⟨99, 0, 99⟩) (@Cash.Proof.epsR ℝ q4 q478) rfl
   have q1052 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨99, 0, 99⟩) (⟨0, 99, 99⟩) (@Cash.Proof.epsR ℝ q4 q485) rfl
   have q1053 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99, 0, 99⟩) (⟨99, 0, 99⟩) (@Cash.Proof.epsR ℝ q4 q21) rfl
   have q1054 := Cash.Proof.mulL _ _ _ _ _ _ q1052 q1053 (@Cash.Proof.aj ℝ _ q486 _)
   have q1055 := @Cash.Proof.aj ℝ q4 q479 (Cash.Proof.node q486 (Cash.Proof.leaf ⟨99, 0, 99⟩ q21))
   have q1056 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q479 (Cash.Proof.node q486 (Cash.Proof.leaf ⟨99, 0, 99⟩ q21))) (Cash.Proof.leaf ⟨99, 0, 99⟩ q16)
   have q1057 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q1051 q1054 q1055) q1050 q1056
   have q1058 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨99, 0, 99⟩) (⟨0, 99, 99⟩) (@Cash.Proof.epsR ℝ q4 q459) rfl
   have q1059 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99, 0, 99⟩) (⟨99, 0, 99⟩) (@Cash.Proof.epsR ℝ q4 q13) rfl
   have q1060 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨99, 0, 99⟩) (⟨0, 99, 99⟩) (@Cash.Proof.epsR ℝ q4 q10) rfl
   have q1061 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨99, 0, 99⟩) (⟨0, 99, 99⟩) (@Cash.Proof.epsR ℝ q4 q468) rfl
   have q1062 := Cash.Proof.mulL _ _ _ _ _ _ q1060 q1061 (@Cash.Proof.aj ℝ _ _ q469)
   have q1063 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99, 99⟩ q10) q469) (Cash.Proof.leaf ⟨99, 0, 99⟩ q13)
   have q1064 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99, 99⟩ q10) q469) (Cash.Proof.leaf ⟨99, 0, 99⟩ q13)) (Cash.Proof.leaf ⟨0, 99, 99⟩ q459)
   have q1065 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q1062 q1059 q1063) q1058 q1064
   have q1066 := Cash.Proof.mulL _ _ _ _ _ _ q1057 q1065 (@Cash.Proof.aj ℝ _ _ _)
   have q1068 := @Cash.Proof.cLeaf ℝ q4 q16 (⟨0, 99, 99⟩) (⟨99, 0, 99⟩) rfl
   have q1069 := @Cash.Proof.cLeaf ℝ q4 q21 (⟨0, 99, 99⟩) (⟨99, 0, 99⟩) rfl
   have q1070 := Cash.Proof.right1 _ _ _ _ _ q1069 (@Cash.Proof.azr ℝ q4 q486)
   have q1071 := Cash.Proof.right1 _ _ _ _ _ q1070 (@Cash.Proof.aj ℝ q4 q479 q486)
   have q1072 := Cash.Proof.both _ _ _ _ _ _ _ q1071 q1068 (@Cash.Proof.azr ℝ q4 (Cash.Proof.node q479 q486))
   have q1073 := @Cash.Proof.cLeaf ℝ q4 q13 (⟨0, 99, 99⟩) (⟨99, 0, 99⟩) rfl
   have q1074 := @Cash.Proof.cLeaf ℝ q4 q10 (⟨99, 0, 99⟩) (⟨0, 99, 99⟩) rfl
   have q1075 := Cash.Proof.right0 _ _ _ _ _ q1074 (@Cash.Proof.azl ℝ q4 q469)
   have q1076 := Cash.Proof.both _ _ _ _ _ _ _ q1075 q1073 (@Cash.Proof.azr ℝ q4 q469)
   have q1077 := @Cash.Proof.aj ℝ q4 q469 (Cash.Proof.leaf ⟨0, 99, 99⟩ q459)
   have q1078 := Cash.Proof.both _ _ _ _ _ _ _ q1072 (Cash.Proof.right0 _ _ _ _ _ q1076 q1077) (@Cash.Proof.aj ℝ _ _ _)
   have q1079 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q139) rfl
   have q1080 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50000, 0, 0⟩) (⟨50000, 0, 0⟩) q148 rfl
   have q1081 := Cash.Proof.preL (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q80)
   have q1082 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q1081 rfl
   have q1083 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨50000, 0, 0⟩ q151) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Nat.cast k) 1 q80))
   have q1084 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q139) (Cash.Proof.node (Cash.Proof.leaf ⟨50000, 0, 0⟩ q151) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Nat.cast k) 1 q80)))
   have q1085 := Cash.Proof.mulR _ _ _ _ _ _ q1079 (Cash.Proof.mulR _ _ _ _ _ _ q1080 q1082 q1083) q1084
   have q1086 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q188 q353 q1085
   have q1087 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99, 0, 49⟩) (⟨99, 0, 49⟩) (@Cash.Proof.epsR ℝ q4 q139) rfl
   have q1088 := Cash.Proof.mLeaf _ _ _ (⟨50000, 0, 0⟩) (⟨99, 0, 49⟩) (⟨99000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q151) rfl
   have q1089 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨99, 0, 49⟩) (⟨0, 99, 99⟩) q946 rfl
   have q1090 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨99000, 0, 0⟩ q151) (Cash.Proof.leaf ⟨0, 99, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q80))
   have q1091 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨99000, 0, 0⟩ q151) (Cash.Proof.leaf ⟨0, 99, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q80))) (Cash.Proof.leaf ⟨99, 0, 49⟩ q139)
   have q1092 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q1088 q1089 q1090) q1087 q1091
   have q1093 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q1086 (@Cash.Proof.hpos ℝ q4 (⟨99, 0, 49⟩) rfl) q1092
   have q1094 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q270 rfl
   have q1095 := Cash.Proof.preR q43 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q139)
   have q1096 := Cash.Proof.mLeaf _ _ _ (⟨99, 0, 99⟩) (⟨1, 0, 0⟩) (⟨99, 0, 99⟩) q1095 rfl
   have q1097 := @Cash.Proof.ajs ℝ q4 q314 (Cash.Proof.leaf ⟨99, 0, 99⟩ (Cash.Proof.pre q43 1 q139))
   have q1098 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 199⟩) (⟨1, 0, 199⟩) q774 rfl
   have q1099 := Cash.Proof.preL (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q50)
   have q1100 := Cash.Proof.mLeaf _ _ _ (⟨99, 0, 99⟩) (⟨0, 1, 199⟩) (⟨0, 99, 19999⟩) q1099 rfl
   have q1101 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 199⟩ q546) (Cash.Proof.leaf ⟨0, 99, 19999⟩ (Cash.Proof.pre (Nat.cast k) 1 q50))
   have q1102 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 99⟩ (Cash.Proof.pre q43 1 q139)) q314) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99, 19999⟩ (Cash.Proof.pre (Nat.cast k) 1 q50)) (Cash.Proof.leaf ⟨1, 0, 199⟩ q546))
   have q1103 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q1094 q1096 q1097) (Cash.Proof.mulL _ _ _ _ _ _ q1098 q1100 q1101) q1102
   have q1104 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ q180 q789 q1103
   have q1105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 199⟩) (⟨200, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q546) rfl
   have q1106 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Nat.cast k) 1 q50)
   have q1107 := Cash.Proof.mLeaf _ _ _ (⟨0, 99, 19999⟩) (⟨200, 0, 0⟩) (⟨0, 99, 99⟩) q1106 (@Eq.refl Bool true)
   have q1108 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 99, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q50)) q547
   have q1109 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨200, 0, 0⟩) (⟨0, 200, 0⟩) (@Cash.Proof.epsR ℝ q4 q272) rfl
   have q1110 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre q43 1 q139)
   have q1111 := Cash.Proof.mLeaf _ _ _ (⟨99, 0, 99⟩) (⟨200, 0, 0⟩) (⟨198, 0, 0⟩) q1110 (@Eq.refl Bool true)
   have q1112 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨198, 0, 0⟩ (Cash.Proof.pre q43 1 q139)) (Cash.Proof.leaf ⟨0, 200, 0⟩ q272)
   have q1113 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q50)) q547) (Cash.Proof.node (Cash.Proof.leaf ⟨198, 0, 0⟩ (Cash.Proof.pre q43 1 q139)) (Cash.Proof.leaf ⟨0, 200, 0⟩ q272))
   have q1114 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q1107 q1105 q1108) (Cash.Proof.mulL _ _ _ _ _ _ q1111 q1109 q1112) q1113
   have q1115 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q1104 (@Cash.Proof.hpos ℝ q4 (⟨200, 0, 0⟩) rfl) q1114
   have q1116 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q1093 q1115 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.ajs ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ _))
   have q1117 := @Cash.Proof.aj ℝ q4 q486 (Cash.Proof.leaf ⟨99000, 0, 0⟩ q151)
   have q1118 := @Cash.Proof.aj ℝ q4 q479 (Cash.Proof.node q486 (Cash.Proof.leaf ⟨99000, 0, 0⟩ q151))
   have q1119 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q479 (Cash.Proof.node q486 (Cash.Proof.leaf ⟨99000, 0, 0⟩ q151))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q80)) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 99, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q50)) q547))
   have q1120 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1117 q1118) q1119
   have q1121 := @Cash.Proof.aj ℝ q4 q469 (Cash.Proof.node (Cash.Proof.leaf ⟨198, 0, 0⟩ (Cash.Proof.pre q43 1 q139)) (Cash.Proof.leaf ⟨0, 200, 0⟩ q272))
   have q1122 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 99, 99⟩ q459) (Cash.Proof.leaf ⟨99, 0, 49⟩ q139)
   have q1123 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q469 (Cash.Proof.node (Cash.Proof.leaf ⟨198, 0, 0⟩ (Cash.Proof.pre q43 1 q139)) (Cash.Proof.leaf ⟨0, 200, 0⟩ q272))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99, 99⟩ q459) (Cash.Proof.leaf
     ⟨99, 0, 49⟩ q139))
   have q1124 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.node q479 (Cash.Proof.node q486 (Cash.Proof.leaf ⟨99000, 0, 0⟩ q151))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q80)) (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 99, 99⟩ (Cash.Proof.pre (Nat.cast k) 1 q50)) q547))) (Cash.Proof.node (Cash.Proof.node q469 (Cash.Proof.node (Cash.Proof.leaf ⟨198, 0, 0⟩ (Cash.Proof.pre q43 1 q139)) (Cash.Proof.leaf ⟨0, 200, 0⟩ q272)))
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99, 99⟩ q459) (Cash.Proof.leaf ⟨99, 0, 49⟩ q139)))
   have q1125 := Cash.Proof.both _ _ _ _ _ _ _ q1120 (Cash.Proof.both _ _ _ _ _ _ _ q1121 q1122 q1123) q1124
   have q1127 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨99800, 0, 0⟩ Cash.Proof.eps) q545
   have q1128 := @Cash.Proof.cLeaf ℝ q4 q478 (⟨0, 99, 99⟩) (⟨99, 0, 99⟩) rfl
   have q1129 := Cash.Proof.left1 _ _ _ _ _ q1128 (@Cash.Proof.azr ℝ q4 q545)
   have q1130 := @Cash.Proof.cLeaf ℝ q4 q485 (⟨99, 0, 99⟩) (⟨0, 99, 99⟩) rfl
   have q1131 := @Cash.Proof.cLeaf ℝ q4 q151 (⟨0, 99000, 0⟩) (⟨99000, 0, 0⟩) rfl
   have q1132 := Cash.Proof.both _ _ _ _ _ _ _ q1130 q1131 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q1133 := @Cash.Proof.azr ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨99800, 0, 0⟩ Cash.Proof.eps) q545)
   have q1134 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1129 q1127) q1132 q1133
   have q1135 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast k) 1 q80) (⟨99, 0, 99⟩) (⟨0, 99, 99⟩) rfl
   have q1136 := @Cash.Proof.aLeaf ℝ q4 q546 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1137 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast k) 1 q50) (⟨99, 0, 99⟩) (⟨0, 99, 99⟩) rfl
   have q1138 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q546)
   have q1139 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1137 q1136 q1138) q986
   have q1140 := @Cash.Proof.azl ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q546) (Cash.Proof.leaf ⟨99, 0, 99⟩ q57))
   have q1141 := Cash.Proof.both _ _ _ _ _ _ _ q1134 (Cash.Proof.both _ _ _ _ _ _ _ q1135 q1139 q1140) (@Cash.Proof.aj ℝ _ _ _)
   have q1142 := @Cash.Proof.cLeaf ℝ q4 q272 (⟨200, 0, 0⟩) (⟨0, 200, 0⟩) rfl
   have q1143 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 99, 99⟩ q13)
   have q1144 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨198, 0, 0⟩ (Cash.Proof.pre q43 1 q139)) (Cash.Proof.leaf ⟨0, 99, 99⟩ q13)
   have q1145 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q1142 q1143) q1144
   have q1146 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q560 (Cash.Proof.leaf ⟨0, 800, 0⟩ q147)) (Cash.Proof.node (Cash.Proof.leaf ⟨198, 0, 0⟩ (Cash.Proof.pre q43 1 q139)) (Cash.Proof.leaf ⟨0, 99, 99⟩ q13))
   have q1147 := @Cash.Proof.cLeaf ℝ q4 q468 (⟨99, 0, 99⟩) (⟨0, 99, 99⟩) rfl
   have q1148 := Cash.Proof.left0 _ _ _ _ _ q1147 (@Cash.Proof.azl ℝ q4 q558)
   have q1149 := @Cash.Proof.aj ℝ q4 q558 (Cash.Proof.node (Cash.Proof.node q560 (Cash.Proof.leaf ⟨0, 800, 0⟩ q147)) (Cash.Proof.node (Cash.Proof.leaf ⟨198, 0, 0⟩ (Cash.Proof.pre q43 1 q139)) (Cash.Proof.leaf ⟨0, 99, 99⟩ q13)))
   have q1150 := Cash.Proof.both _ _ _ _ _ _ _ q1148 (Cash.Proof.left1 _ _ _ _ _ q1145 q1146) q1149
   have q1151 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 99, 99⟩ q80) (Cash.Proof.leaf ⟨0, 99, 99⟩ q459)
   have q1152 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99, 99⟩ q459) (Cash.Proof.leaf ⟨0, 99, 99⟩ q80)) (Cash.Proof.leaf ⟨99, 0, 49⟩ q139)
   have q1153 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q558 (Cash.Proof.node (Cash.Proof.node q560 (Cash.Proof.leaf ⟨0, 800, 0⟩ q147)) (Cash.Proof.node (Cash.Proof.leaf ⟨198, 0, 0⟩ (Cash.Proof.pre q43 1 q139)) (Cash.Proof.leaf
     ⟨0, 99, 99⟩ q13)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99, 99⟩ q459) (Cash.Proof.leaf ⟨0, 99, 99⟩ q80)) (Cash.Proof.leaf ⟨99, 0, 49⟩ q139))
   have q1154 := Cash.Proof.both _ _ _ _ _ _ _ q1150 (Cash.Proof.right0 _ _ _ _ _ q1151 q1152) q1153
   have q1155 := Cash.Proof.both _ _ _ _ _ _ _ q1141 q1154 (@Cash.Proof.aj ℝ _ _ _)
   have q1157 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q162) rfl
   have q1158 := Cash.Proof.mLeaf _ _ _ (⟨99, 0, 99⟩) (⟨0, 1, 0⟩) (⟨0, 99, 99⟩) (@Cash.Proof.epsR ℝ q4 q139) rfl
   have q1159 := Cash.Proof.mulL _ _ _ _ _ _ q1157 q1158 (@Cash.Proof.aj ℝ _ _ _)
   have q1160 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q265 rfl
   have q1161 := Cash.Proof.preR q20 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q139)
   have q1162 := Cash.Proof.mLeaf _ _ _ (⟨99, 0, 99⟩) (⟨1, 0, 1⟩) (⟨99, 0, 199⟩) q1161 rfl
   have q1163 := Cash.Proof.mulL _ _ _ _ _ _ q1160 q1162 (@Cash.Proof.ajs ℝ _ _ _)
   have q1164 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q162) (Cash.Proof.leaf ⟨0, 99, 99⟩ q139)) (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 199⟩ q459) (Cash.Proof.leaf ⟨0, 1, 1⟩ q267))
   have q1165 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 50000, 0⟩) (⟨50000, 0, 0⟩) q270 rfl
   have q1166 := Cash.Proof.mLeaf _ _ _ (⟨99, 0, 99⟩) (⟨0, 50000, 0⟩) (⟨0, 49500, 0⟩) q1095 rfl
   have q1167 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨50000, 0, 0⟩ q272) (Cash.Proof.leaf ⟨0, 49500, 0⟩ (Cash.Proof.pre q43 1 q139))
   have q1168 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 199⟩ q459) (Cash.Proof.leaf ⟨0, 1, 1⟩ q267)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q162) (Cash.Proof.leaf ⟨0, 99, 99⟩ q139)))
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 49500, 0⟩ (Cash.Proof.pre q43 1 q139)) (Cash.Proof.leaf ⟨50000, 0, 0⟩ q272))
   have q1169 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q1159 q1163 q1164) (Cash.Proof.mulL _ _ _ _ _ _ q1165 q1166 q1167) q1168
   have q1171 := Cash.Proof.mLeaf _ _ _ (⟨50000, 0, 0⟩) (⟨2, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q272) rfl
   have q1172 := Cash.Proof.mLeaf _ _ _ (⟨0, 49500, 0⟩) (⟨2, 0, 0⟩) (⟨0, 99000, 0⟩) q1110 rfl
   have q1173 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 99000, 0⟩ (Cash.Proof.pre q43 1 q139)) (Cash.Proof.leaf ⟨100000, 0, 0⟩ q272)
   have q1174 := Cash.Proof.mLeaf _ _ _ (⟨99, 0, 199⟩) (⟨2, 0, 0⟩) (⟨99, 0, 99⟩) (@Cash.Proof.epsR ℝ q4 q459) rfl
   have q1175 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q267) rfl
   have q1176 := Cash.Proof.mulL _ _ _ _ _ _ q1174 q1175 (@Cash.Proof.aj ℝ q4 q460 q458)
   have q1177 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q162) rfl
   have q1178 := Cash.Proof.mLeaf _ _ _ (⟨0, 99, 99⟩) (⟨2, 0, 0⟩) (⟨0, 99, 49⟩) (@Cash.Proof.epsR ℝ q4 q139) rfl
   have q1179 := Cash.Proof.mulL _ _ _ _ _ _ q1177 q1178 (@Cash.Proof.aj ℝ _ _ _)
   have q1180 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q460 q458) (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q162) (Cash.Proof.leaf ⟨0, 99, 49⟩ q139))
   have q1181 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99000, 0⟩ (Cash.Proof.pre q43 1 q139)) (Cash.Proof.leaf ⟨100000, 0, 0⟩ q272)) (Cash.Proof.node (Cash.Proof.node q460 q458) (Cash.Proof.node (Cash.Proof.leaf
     ⟨2, 0, 0⟩ q162) (Cash.Proof.leaf ⟨0, 99, 49⟩ q139)))
   have q1182 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q1172 q1171 q1173) (Cash.Proof.mulL _ _ _ _ _ _ q1176 q1179 q1180) q1181
   have q1184 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q291 q60 q547 _ _ (@Cash.Proof.ajs ℝ _ q60 q547) (@Cash.Proof.aj ℝ _ q291 _)) (@Cash.Proof.aj ℝ _ q477 _)
   have q1185 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q284 q467) (Cash.Proof.leaf ⟨1, 0, 0⟩ q76)
   have q1186 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q467 q284) q1185
   have q1187 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.node q284 q467) (Cash.Proof.leaf ⟨1, 0, 0⟩ q76)) q53
   have q1188 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q477 (Cash.Proof.node q291 (Cash.Proof.node q547 q60))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node q284 q467) (Cash.Proof.leaf ⟨1, 0, 0⟩ q76)) q53)
   have q1189 := Cash.Proof.both _ _ _ _ _ _ _ q1184 (Cash.Proof.right0 _ _ _ _ _ q1186 q1187) q1188
   have q1190 := Cash.Proof.mulL _ _ _ _ _ _ q644 q73 (@Cash.Proof.aj ℝ q4 q291 q60)
   have q1191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q462 rfl
   have q1192 := Cash.Proof.mulL _ _ _ _ _ _ q1191 q75 (@Cash.Proof.aj ℝ _ q467 _)
   have q1193 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q291 q60) (Cash.Proof.node q467 (Cash.Proof.leaf ⟨1, 0, 0⟩ q76))
   have q1194 := Cash.Proof.mulL _ _ _ _ _ _ q647 q550 (@Cash.Proof.aj ℝ q4 q284 q53)
   have q1195 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q472 rfl
   have q1196 := Cash.Proof.mulL _ _ _ _ _ _ q1195 q544 (@Cash.Proof.aj ℝ q4 q477 q547)
   have q1197 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q284 q53) (Cash.Proof.node q477 q547)
   have q1198 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q1190 q1192 q1193) (Cash.Proof.mulR _ _ _ _ _ _ q1194 q1196 q1197) q1189
   have q1199 := Cash.Proof.hmul _ _ _ _ _ q904 (Cash.Proof.certify _ _ _ _ q71 q72) q1198
   have q1200 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q76) (Cash.Proof.leaf ⟨800, 0, 0⟩ q147)
   have q1201 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q284 q467) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q76) (Cash.Proof.leaf ⟨800, 0, 0⟩ q147))
   have q1202 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.node q284 q467) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q76) (Cash.Proof.leaf ⟨800, 0, 0⟩ q147))) q53
   have q1203 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1200 q1201) q1202
   have q1204 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q477 (Cash.Proof.node q291 (Cash.Proof.node q547 q60))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node q284 q467) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q76) (Cash.Proof.leaf
     ⟨800, 0, 0⟩ q147))) q53)
   have q1205 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨800, 0, 0⟩) (⟨800, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q147) rfl
   have q1206 := Cash.Proof.hmul _ _ _ _ _ q205 (@Cash.Proof.hpos ℝ q4 (⟨800, 0, 0⟩) rfl) q1205
   have q1207 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q1199 q1206 (Cash.Proof.left1 _ _ _ _ _ q1203 q1204)
   have q1208 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 99800, 0⟩) (⟨0, 99800, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q1209 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 99800, 0⟩) (⟨99800, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q272) rfl
   have q1210 := Cash.Proof.mulL _ _ _ _ _ _ q1208 q1209 (@Cash.Proof.aj ℝ _ _ _)
   have q1211 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 99800, 0⟩ Cash.Proof.eps) (Cash.Proof.node q17 q553)
   have q1212 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨99800, 0, 0⟩ q272) q15
   have q1213 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q15 (Cash.Proof.leaf ⟨99800, 0, 0⟩ q272)) q285
   have q1214 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99800, 0⟩ Cash.Proof.eps) (Cash.Proof.node q17 q553)) (Cash.Proof.node (Cash.Proof.node q15 (Cash.Proof.leaf ⟨99800, 0, 0⟩ q272)) q285)
   have q1215 := Cash.Proof.both _ _ _ _ _ _ _ q1211 (Cash.Proof.right0 _ _ _ _ _ q1212 q1213) q1214
   have q1216 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q536 q1210) q904 q1215
   have q1217 := @Cash.Proof.ajs ℝ q4 q477 (Cash.Proof.leaf ⟨0, 99800, 0⟩ Cash.Proof.eps)
   have q1218 := Cash.Proof.both _ _ _ _ _ _ _ q1217 (@Cash.Proof.both ℝ _ q291 _ q17 q553 _ q547 q547 (@Cash.Proof.cLeaf ℝ _ q16 _ _ (@Eq.refl Bool true)) (@Cash.Proof.left1 ℝ _ q547 q60 q553 _ q547 q62 (@Cash.Proof.azr ℝ _ q547))
     (@Cash.Proof.azl ℝ _ q547)) (@Cash.Proof.aj ℝ _ _ q547)
   have q1219 := @Cash.Proof.cLeaf ℝ q4 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1220 := Cash.Proof.left0 _ _ _ _ _ q11 (@Cash.Proof.azl ℝ q4 q467)
   have q1221 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q76) (Cash.Proof.leaf ⟨800, 0, 0⟩ q147)) (Cash.Proof.leaf ⟨99800, 0, 0⟩ q272)
   have q1222 := @Cash.Proof.aj ℝ q4 q467 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q76) (Cash.Proof.leaf ⟨800, 0, 0⟩ q147)) (Cash.Proof.leaf ⟨99800, 0, 0⟩ q272))
   have q1223 := @Cash.Proof.azr ℝ q4 (Cash.Proof.node q467 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q76) (Cash.Proof.leaf ⟨800, 0, 0⟩ q147)) (Cash.Proof.leaf ⟨99800, 0, 0⟩ q272)))
   have q1224 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1220 q1221 q1222) q1219 q1223
   have q1225 := Cash.Proof.both _ _ _ _ _ _ _ q1218 q1224 (@Cash.Proof.aj ℝ _ _ _)
   have q1226 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q1207 q1216 q1225
   have q1227 := @Cash.Proof.aLeaf ℝ q4 q272 (⟨100000, 0, 0⟩) (⟨99800, 0, 0⟩) (⟨199800, 0, 0⟩) rfl
   have q1228 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 99000, 0⟩ (Cash.Proof.pre q43 1 q139)) (Cash.Proof.leaf ⟨199800, 0, 0⟩ q272)
   have q1229 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q76) (Cash.Proof.leaf ⟨800, 0, 0⟩ q147)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99000, 0⟩ (Cash.Proof.pre q43 1 q139)) (Cash.Proof.leaf ⟨199800, 0, 0⟩ q272))
   have q1230 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1227 q1228) q1229
   have q1231 := @Cash.Proof.aj ℝ q4 q467 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q76) (Cash.Proof.leaf ⟨800, 0, 0⟩ q147)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99000, 0⟩ (Cash.Proof.pre q43 1 q139)) (Cash.Proof.leaf
     ⟨199800, 0, 0⟩ q272)))
   have q1232 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q467 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q76) (Cash.Proof.leaf ⟨800, 0, 0⟩ q147)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99000, 0⟩ (Cash.Proof.pre q43 1 q139))
     (Cash.Proof.leaf ⟨199800, 0, 0⟩ q272)))) (Cash.Proof.node (Cash.Proof.node q460 q458) (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q162) (Cash.Proof.leaf ⟨0, 99, 49⟩ q139)))
   have q1233 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q1230 q1231) q1232
   have q1234 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99800, 0⟩ Cash.Proof.eps) q477) q547) (Cash.Proof.node (Cash.Proof.node q467 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q76)
     (Cash.Proof.leaf ⟨800, 0, 0⟩ q147)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99000, 0⟩ (Cash.Proof.pre q43 1 q139)) (Cash.Proof.leaf ⟨199800, 0, 0⟩ q272)))) (Cash.Proof.node (Cash.Proof.node q460 q458) (Cash.Proof.node (Cash.Proof.leaf
     ⟨2, 0, 0⟩ q162) (Cash.Proof.leaf ⟨0, 99, 49⟩ q139))))
   have q1236 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q1237 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q4 q21) rfl
   have q1238 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 50000, 0⟩) (⟨50000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q44) rfl
   have q1239 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q1236 q1237 q712) q1238 (@Cash.Proof.aj ℝ q4 q713 q714)
   have q1240 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q713 q714) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 50000, 0⟩ q272) (Cash.Proof.node q268 q178))
   have q1241 := Cash.Proof.mulL _ _ _ _ _ _ q1239 (Cash.Proof.mulR _ _ _ _ _ _ q269 q271 q273) q1240
   have q1243 := Cash.Proof.mLeaf _ _ _ (⟨50000, 0, 0⟩) (⟨2, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q44) rfl
   have q1244 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q1245 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q21) rfl
   have q1246 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q24
   have q1247 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q24) (Cash.Proof.leaf ⟨100000, 0, 0⟩ q44)
   have q1248 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q1244 q1245 q1246) q1243 q1247
   have q1249 := Cash.Proof.mLeaf _ _ _ (⟨0, 50000, 0⟩) (⟨2, 0, 0⟩) (⟨0, 100000, 0⟩) (@Cash.Proof.epsR ℝ q4 q272) rfl
   have q1250 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q267) rfl
   have q1251 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q162) rfl
   have q1252 := Cash.Proof.mulL _ _ _ _ _ _ q1250 q1251 (@Cash.Proof.aj ℝ _ _ _)
   have q1253 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 100000, 0⟩ q272) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q267) (Cash.Proof.leaf ⟨0, 2, 0⟩ q162))
   have q1254 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q24) (Cash.Proof.leaf ⟨100000, 0, 0⟩ q44)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 100000, 0⟩ q272) (Cash.Proof.node
     (Cash.Proof.leaf ⟨1, 0, 0⟩ q267) (Cash.Proof.leaf ⟨0, 2, 0⟩ q162)))
   have q1255 := Cash.Proof.mulL _ _ _ _ _ _ q1248 (Cash.Proof.mulL _ _ _ _ _ _ q1249 q1252 q1253) q1254
   have q1257 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨99, 0, 99⟩) (⟨0, 99, 99⟩) (@Cash.Proof.epsR ℝ q4 q57) rfl
   have q1258 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99, 0, 99⟩) (⟨99, 0, 99⟩) (@Cash.Proof.epsR ℝ q4 q80) rfl
   have q1259 := Cash.Proof.mulL _ _ _ _ _ _ q1059 q1258 (@Cash.Proof.aj ℝ _ _ _)
   have q1260 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 99, 99⟩ q57) (Cash.Proof.node (Cash.Proof.leaf ⟨99, 0, 99⟩ q13) (Cash.Proof.leaf ⟨99, 0, 99⟩ q80))
   have q1261 := Cash.Proof.hmul _ _ _ _ _ q926 (@Cash.Proof.hpos ℝ q4 (⟨99, 0, 99⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q1257 q1259 q1260)
   have q1262 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨100000, 0, 0⟩ q44) (Cash.Proof.leaf ⟨0, 99, 99⟩ q57)
   have q1263 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q24) (Cash.Proof.node (Cash.Proof.leaf ⟨100000, 0, 0⟩ q44) (Cash.Proof.leaf ⟨0, 99, 99⟩ q57))
   have q1264 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 100000, 0⟩ q272) (Cash.Proof.leaf ⟨99, 0, 99⟩ q13)
   have q1265 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q267) (Cash.Proof.leaf ⟨99, 0, 99⟩ q80)
   have q1266 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q267) (Cash.Proof.leaf ⟨99, 0, 99⟩ q80)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q162)
   have q1267 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 100000, 0⟩ q272) (Cash.Proof.leaf ⟨99, 0, 99⟩ q13)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q267) (Cash.Proof.leaf ⟨99, 0, 99⟩ q80))
     (Cash.Proof.leaf ⟨0, 2, 0⟩ q162))
   have q1268 := Cash.Proof.both _ _ _ _ _ _ _ q1264 (Cash.Proof.left0 _ _ _ _ _ q1265 q1266) q1267
   have q1269 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q24) (Cash.Proof.node (Cash.Proof.leaf ⟨100000, 0, 0⟩ q44) (Cash.Proof.leaf ⟨0, 99, 99⟩ q57))) (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 100000, 0⟩ q272) (Cash.Proof.leaf ⟨99, 0, 99⟩ q13)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q267) (Cash.Proof.leaf ⟨99, 0, 99⟩ q80)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q162)))
   have q1270 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1262 q1263) q1268 q1269
   have q1272 := @Cash.Proof.aLeaf ℝ q4 q272 (⟨0, 100000, 0⟩) (⟨0, 99800, 0⟩) (⟨0, 199800, 0⟩) rfl
   have q1273 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 199800, 0⟩ q272) (Cash.Proof.leaf ⟨99, 0, 99⟩ q13)
   have q1274 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨98802, 0, 0⟩ (Cash.Proof.pre q43 1 q139)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 199800, 0⟩ q272) (Cash.Proof.leaf ⟨99, 0, 99⟩ q13))
   have q1275 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q1272 q1273) q1274
   have q1276 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨98802, 0, 0⟩ (Cash.Proof.pre q43 1 q139)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 199800, 0⟩ q272) (Cash.Proof.leaf ⟨99, 0, 99⟩ q13))) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.leaf ⟨1, 0, 0⟩ q267) (Cash.Proof.leaf ⟨99, 0, 99⟩ q80)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q162))
   have q1277 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q24) (Cash.Proof.node (Cash.Proof.leaf ⟨100000, 0, 0⟩ q44) (Cash.Proof.leaf ⟨0, 99, 99⟩ q57))) (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.leaf ⟨98802, 0, 0⟩ (Cash.Proof.pre q43 1 q139)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 199800, 0⟩ q272) (Cash.Proof.leaf ⟨99, 0, 99⟩ q13))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q267)
     (Cash.Proof.leaf ⟨99, 0, 99⟩ q80)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q162)))
   have q1278 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q1275 q1276) q1277
   have q1279 := Cash.Proof.hmul _ _ _ _ _ q180 q306 (Cash.Proof.mulL _ _ _ _ _ _ q1094 q1096 q1097)
   have q1280 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨99800, 0, 0⟩) (⟨0, 99800, 0⟩) (@Cash.Proof.epsR ℝ q4 q272) rfl
   have q1281 := Cash.Proof.mLeaf _ _ _ (⟨99, 0, 99⟩) (⟨99800, 0, 0⟩) (⟨98802, 0, 0⟩) q1110 rfl
   have q1282 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨98802, 0, 0⟩ (Cash.Proof.pre q43 1 q139)) (Cash.Proof.leaf ⟨0, 99800, 0⟩ q272)
   have q1283 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q1279 (@Cash.Proof.hpos ℝ q4 (⟨99800, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q1281 q1280 q1282)
   have q1285 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨0, 99800, 0⟩) (⟨2, 0, 0⟩) (⟨0, 99798, 0⟩) rfl
   have q1286 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 99798, 0⟩ Cash.Proof.eps) q477
   have q1287 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99798, 0⟩ Cash.Proof.eps) q477) q24
   have q1288 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q1285 q1286) q1287
   have q1289 := @Cash.Proof.aj ℝ q4 q547 (Cash.Proof.leaf ⟨0, 99, 99⟩ q57)
   have q1290 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨100000, 0, 0⟩ q44) (Cash.Proof.node q547 (Cash.Proof.leaf ⟨0, 99, 99⟩ q57))
   have q1291 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99798, 0⟩ Cash.Proof.eps) q477) q24) (Cash.Proof.node (Cash.Proof.leaf ⟨100000, 0, 0⟩ q44) (Cash.Proof.node q547 (Cash.Proof.leaf ⟨0, 99, 99⟩ q57)))
   have q1292 := Cash.Proof.both _ _ _ _ _ _ _ q1288 (Cash.Proof.right1 _ _ _ _ _ q1289 q1290) q1291
   have q1293 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre q43 1 q139) (⟨0, 99000, 0⟩) (⟨98802, 0, 0⟩) (⟨0, 198, 0⟩) rfl
   have q1294 := @Cash.Proof.cLeaf ℝ q4 q272 (⟨199800, 0, 0⟩) (⟨0, 199800, 0⟩) rfl
   have q1295 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨99, 0, 99⟩ q13)
   have q1296 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 198, 0⟩ (Cash.Proof.pre q43 1 q139)) (Cash.Proof.leaf ⟨99, 0, 99⟩ q13)
   have q1297 := Cash.Proof.both _ _ _ _ _ _ _ q1293 (Cash.Proof.right0 _ _ _ _ _ q1294 q1295) q1296
   have q1298 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q76) (Cash.Proof.leaf ⟨800, 0, 0⟩ q147)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 198, 0⟩ (Cash.Proof.pre q43 1 q139)) (Cash.Proof.leaf ⟨99, 0, 99⟩ q13))
   have q1299 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1297 q1298) (@Cash.Proof.aj ℝ _ q467 _)
   have q1300 := @Cash.Proof.cLeaf ℝ q4 q267 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1301 := Cash.Proof.left1 _ _ _ _ _ q1300 (@Cash.Proof.azr ℝ q4 q460)
   have q1302 := @Cash.Proof.aj ℝ q4 q460 (Cash.Proof.leaf ⟨99, 0, 99⟩ q80)
   have q1303 := @Cash.Proof.cLeaf ℝ q4 q162 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q1304 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 99, 49⟩ q139)
   have q1305 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q460 (Cash.Proof.leaf ⟨99, 0, 99⟩ q80)) (Cash.Proof.leaf ⟨0, 99, 49⟩ q139)
   have q1306 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q1301 q1302) (Cash.Proof.left0 _ _ _ _ _ q1303 q1304) q1305
   have q1307 := Cash.Proof.both _ _ _ _ _ _ _ q1299 q1306 (@Cash.Proof.aj ℝ _ _ _)
   have q1308 := Cash.Proof.both _ _ _ _ _ _ _ q1292 q1307 (@Cash.Proof.aj ℝ _ _ _)
   have q1310 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨99800, 0, 0⟩) (⟨0, 99798, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1311 := @Cash.Proof.cLeaf ℝ q4 q476 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1312 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q1313 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1310 q1311 q1312) q1246
   have q1314 := @Cash.Proof.cLeaf ℝ q4 q546 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1315 := @Cash.Proof.cLeaf ℝ q4 q57 (⟨99, 0, 99⟩) (⟨0, 99, 99⟩) rfl
   have q1316 := Cash.Proof.both _ _ _ _ _ _ _ q1314 q1315 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q1317 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨100000, 0, 0⟩ q44)
   have q1318 := Cash.Proof.both _ _ _ _ _ _ _ q1313 (Cash.Proof.right1 _ _ _ _ _ q1316 q1317) q1247
   have q1319 := @Cash.Proof.cLeaf ℝ q4 q466 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1320 := @Cash.Proof.cLeaf ℝ q4 q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1321 := @Cash.Proof.cLeaf ℝ q4 q147 (⟨0, 800, 0⟩) (⟨800, 0, 0⟩) rfl
   have q1322 := Cash.Proof.both _ _ _ _ _ _ _ q1320 q1321 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q1323 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q43 1 q139) (⟨198, 0, 0⟩) (⟨0, 198, 0⟩) rfl
   have q1324 := Cash.Proof.both _ _ _ _ _ _ _ q1323 q1073 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q1325 := Cash.Proof.both _ _ _ _ _ _ _ q1322 q1324 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q1326 := Cash.Proof.both _ _ _ _ _ _ _ q1319 q1325 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q1327 := @Cash.Proof.cLeaf ℝ q4 q139 (⟨99, 0, 49⟩) (⟨0, 99, 49⟩) rfl
   have q1328 := @Cash.Proof.cLeaf ℝ q4 q459 (⟨0, 99, 99⟩) (⟨99, 0, 99⟩) rfl
   have q1329 := @Cash.Proof.cLeaf ℝ q4 q80 (⟨0, 99, 99⟩) (⟨99, 0, 99⟩) rfl
   have q1330 := Cash.Proof.both _ _ _ _ _ _ _ q1328 q1329 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q1331 := Cash.Proof.both _ _ _ _ _ _ _ q1330 q1327 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q1332 := Cash.Proof.both _ _ _ _ _ _ _ q1326 q1331 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q1333 := Cash.Proof.both _ _ _ _ _ _ _ q1318 q1332 (@Cash.Proof.azr ℝ _ _)
   have q1338 := fun (q1 : ¬Center (m.n j) (a + q2)) => have q255 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q254 (@Cash.Proof.negLE ℝ _ q20 _ q1) :); have q263 := (Cash.Proof.hmul _ _ _ _ _ q255 (@Cash.Proof.hpos ℝ q4
     (⟨1, 0, 1⟩) rfl) q262 :); have q274 := (Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hadd ℝ _ _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q71 q72)
     (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q69 (@Cash.Proof.azl ℝ _ _))) q263 (Cash.Proof.mulR _ _ _ _ _ _ q269 q271 q273) :); have q283 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q274 (@Cash.Proof.hpos ℝ q4 (⟨125, 0, 62⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q275 q280 q282) :); have q293 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q241 q283 (Cash.Proof.left1 _ _ _ _ _ q290 q292) :);
     have q324 := (Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q309 q263 q323 :); have q333 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q324 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 62⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q330 q325 q332) :); have q401 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q333 q392 (Cash.Proof.right1 _ _ _ _ _ q399 q400) :);
     have q420 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q293 q401 (Cash.Proof.both _ _ _ _ _ _ _ q418 q414 q419) :); have q900 := (fun (q41 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q25 q18)) =>
     have q123 := (Cash.Proof.heqMul _ _ _ q41 (Cash.Proof.mulL _ _ _ _ _ _ q117 q120 q122) :); have q137 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q112 q123 (Cash.Proof.both _ _ _ _ _ _ _ q135 q130 q136) :);
     have q237 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q137 q224 q236 :); have q451 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q237 q420 q450 :); have q682 := (Cash.Proof.heqMul _ _ _
     (Cash.Proof.heqMul _ _ _ q41 q653) q681 :); have q773 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q682 q707) q750 q772 :);
     have q826 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q773 q810 q825 :); have q866 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q642 q826 q865 :);
     have q898 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q451 q866 q897 :); have q899 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q56 q898 (@Cash.Proof.both ℝ _ _ q53 q812 q285 _ _ _ (@Cash.Proof.cLeaf ℝ _ q44 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q50 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q899 :) :); have q1170 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q180 q263 q1169 :);
     have q1183 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q1170 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q1182 :); have q1235 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q1183 q1226
     (Cash.Proof.right1 _ _ _ _ _ q1233 q1234) :); have q1242 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.certify _ _ _ _ q71 q72) q263 q1241 :); have q1256 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q1242
     (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q1255 :); have q1271 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q1256 q1261 q1270 :);
     have q1284 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q1271 q1283 q1278 :); have q1309 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q1235 q1284 q1308 :); have q1336 := (fun
     (q901 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.node q24 q291) q652)) => have q1026 := (Cash.Proof.heqMul _ _ _ q901 (Cash.Proof.mulL _ _ _ _ _ _ q1022 q1024 q1025) :);
     have q1027 := (Cash.Proof.heqMul _ _ _ q901 (@Cash.Proof.mulL ℝ _ _ q652 _ _ q18 _ (@Cash.Proof.mulL ℝ _ q24 q291 _ q645 q17 _ q643 q565 (@Cash.Proof.aj ℝ _ q645 q17)) (@Cash.Proof.mulL ℝ _ q284 q649 _ q15 q14 q18 q549 q88
     (@Cash.Proof.aj ℝ _ q15 q14)) (@Cash.Proof.aj ℝ _ _ q18)) :); have q1067 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q1027 q1049) q1066 :); have q1126 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _
     (Cash.Proof.hadd _ _ _ _ _ q1026 q1067 q1078) q1116 q1125 :); have q1156 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q1019 q1126 q1155 :);
     have q1334 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q1156 q1309 q1333 :); have q1335 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q255 q1334 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@Cash.Proof.both ℝ _ _ q645 _ q24 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q22 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q44 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q1335 :) :); (Or.elim (Or.imp q29 q39 (And.right q40)) q900 q1336 :)
   exact Classical.byContradiction q1338)

set_option maxHeartbeats 4000000 in
lemma window (ht : 32 ≤ t) (hj : 0 < m.n j) {a z r q : ℝ}
    (hr : 0 < r) (h : |log r - (z + a)| ≤ 1.001 * radius t k)
    (hq : 0 < q) (g : |q/r - s.val j| ≤ exp (-precision t k)) :
    |log q - (z + (a + log (s.val j)))| ≤ radius t (m.n j) := by
  have hk := m.positive hj
  have hs := m.share_pos hj
  have e : exp (-precision t k) ≤ (radius t k / 1000) * (s.val j / 2) := by
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 := rexp (-precision t k)
     have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
     have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have qq6 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
     have qq7 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
     have qq8 := @Cash.Proof.epsL ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have qq9 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) qq8 rfl
     have qq10 := @Cash.Proof.epsL ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have qq11 := Cash.Proof.mLeaf _ _ _ (⟨193494, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193494, 0, 0⟩) qq10 rfl
     have qq12 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 0⟩) (⟨83333, 0, 0⟩) rfl
     have qq13 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨193494, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq14 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ qq6 qq7 (@Cash.Proof.hpos ℝ qq5 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq5 (⟨2, 0, 0⟩) rfl) qq9 qq11 (Cash.Proof.left0 _ _ _ _ _ qq12 qq13) (@Eq.refl Bool true)
     have qq15 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨193494, 0, 0⟩) (⟨0, 193494, 0⟩) rfl
     have qq16 := Cash.Proof.both _ _ _ _ _ _ _ qq12 qq15 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq17 := @Cash.Proof.epsR ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have qq18 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 83332⟩) (⟨1, 0, 0⟩) qq17 rfl
     have qq19 := @Cash.Proof.epsR ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have qq20 := Cash.Proof.mLeaf _ _ _ (⟨0, 193494, 0⟩) (⟨1, 0, 83332⟩) (⟨0, 193494, 83332⟩) qq19 rfl
     have qq21 := Cash.Proof.mulL _ _ _ _ _ _ qq18 qq20 (@Cash.Proof.aj ℝ _ _ _)
     have qq22 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 83332⟩) rfl) qq21 (Cash.L.negD _ _ 1 qq16 (Cash.L.packD _ _ qq14))
     have qq23 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq24 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 193494, 83332⟩) (⟨193494, 0, 83332⟩) rfl
     have qq25 := Cash.Proof.both _ _ _ _ _ _ _ qq23 qq24 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq26 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨193494, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq25 qq22)
     have qq27 := @Cash.Proof.hpos ℝ qq5 (⟨100000000, 0, 69314718⟩) rfl
     have qq28 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq29 := @Cash.Proof.azr ℝ qq5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
     have qq30 := Cash.L.log2Upper _ _ qq7 (Cash.Proof.left1 _ _ _ _ _ qq28 qq29)
     have qq31 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
     have qq32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) qq19 rfl
     have qq33 := Cash.Proof.mulL _ _ _ _ _ _ qq31 qq32 (@Cash.Proof.aj ℝ _ _ _)
     have qq34 := Cash.L.posScaleD _ _ _ 1 qq27 qq33 (Cash.L.packD _ _ qq30)
     have qq35 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq34
     have qq36 := @Cash.Proof.hpos ℝ qq5 (⟨174931573903241470994933, 0, 4166649999999⟩) rfl
     have qq37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨174931573903241470994933, 0, 4166649999999⟩) (⟨174931573903241470994933, 0, 4166649999999⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
     have qq38 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨174931573903241470994933, 0, 4166649999999⟩) (⟨0, 5047458214560214, 83332⟩) qq19 rfl
     have qq39 := Cash.Proof.mulL _ _ _ _ _ _ qq37 qq38 (@Cash.Proof.aj ℝ _ _ _)
     have qq41 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
     let qq42 := rexp (-5 * t)
     let qq43 : ℝ := Cash.Proof.pre (Nat.cast k)⁻¹ 1 Cash.Proof.eps
     let qq44 := Cash.Proof.pre qq42 1 qq43
     let qq45 := Cash.Proof.leaf ⟨1, 0, 999⟩ qq44
     let qq46 := Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps
     let qq47 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq46
     let qq48 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq44
     let qq49 := Cash.Proof.pre (Cash.L.Lg qq48) 1 Cash.Proof.eps
     let qq50 := Cash.Proof.node (Cash.Proof.node qq47 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq49) (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) (Cash.Proof.leaf
       ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq51 := Cash.Proof.mLeaf _ _ _ (⟨125, 0, 0⟩) (⟨8, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
     have qq52 := Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨5, 0, 0⟩) (⟨125, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
     have qq53 := @Cash.Proof.aLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
     have qq54 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨25, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
     have qq55 := @Cash.Proof.aLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq56 := Cash.L.assemble _ _ _ _ _ _ qq6 qq6 (@Cash.Proof.hpos ℝ qq5 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq5 (⟨5, 0, 0⟩) rfl) qq54 qq55
     have qq57 := Cash.L.assemble _ _ _ _ _ _ qq56 qq6 (@Cash.Proof.hpos ℝ qq5 (⟨25, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq5 (⟨5, 0, 0⟩) rfl) qq52 qq53
     have qq58 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
     have qq59 := @Cash.Proof.aLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
     have qq60 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
     have qq61 := @Cash.Proof.aLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq62 := Cash.L.assemble _ _ _ _ _ _ qq7 qq7 (@Cash.Proof.hpos ℝ qq5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq5 (⟨2, 0, 0⟩) rfl) qq60 qq61
     have qq63 := Cash.L.assemble _ _ _ _ _ _ qq62 qq7 (@Cash.Proof.hpos ℝ qq5 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq5 (⟨2, 0, 0⟩) rfl) qq58 qq59
     have qq64 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq65 := Cash.L.assemble _ _ _ _ _ _ qq57 qq63 (@Cash.Proof.hpos ℝ qq5 (⟨125, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq5 (⟨8, 0, 0⟩) rfl) qq51 qq64
     have qq66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
     have qq67 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
     have qq68 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
     have qq69 := Cash.Proof.both _ _ _ _ _ _ _ qq67 qq68 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq70 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ qq5 Cash.L.Rules.realLaw) qq65 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 999⟩) rfl) (@Cash.Proof.hpos ℝ qq5 (⟨1000, 0, 0⟩) rfl) qq66 qq69
     have qq71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsR ℝ qq5 qq44) rfl
     have qq72 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
     have qq73 := @Cash.Proof.cLeaf ℝ qq5 qq49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq74 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
     have qq75 := Cash.Proof.both _ _ _ _ _ _ _ qq73 qq74 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq76 := Cash.Proof.left1 _ _ _ _ _ qq75 (@Cash.Proof.azr ℝ qq5 qq47)
     have qq77 := Cash.Proof.both _ _ _ _ _ _ _ qq76 qq72 (@Cash.Proof.azr ℝ qq5 qq47)
     have qq78 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq48) qq70 (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq45) qq71 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
       (@Cash.Proof.aj ℝ _ _ _)) qq77
     have qq80 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq42 _ _ _ _ (@Cash.Proof.normAtom ℝ _ qq42) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ qq5 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-5 * t)))
     have qq82 := And.right (@Cash.Rules.inv_rule ℝ qq5 (Nat.cast k))
     let qq88 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
     have qq89 := @Cash.Proof.cLeaf ℝ qq5 qq88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq90 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq5 (Nat.cast k)) qq89
     have qq91 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq88)
     have qq92 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq5) qq90 qq91
     let qq95 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq88
     have qq96 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq97 := Cash.Proof.left0 _ _ _ _ _ qq96 (@Cash.Proof.azl ℝ qq5 qq95)
     have qq98 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 0⟩) rfl)
     have qq99 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq100 := @Cash.Proof.cLeaf ℝ qq5 qq88 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq101 := Cash.Proof.both _ _ _ _ _ _ _ qq99 qq100 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq102 := Cash.Proof.both _ _ _ _ _ _ _ qq96 qq89 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq103 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have qq104 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ qq5) (@Cash.Proof.normOne ℝ qq5) qq103
     have qq105 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ qq104 qq99
     have qq106 := @Cash.Proof.ajs ℝ qq5 qq95 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have qq107 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 (Nat.cast k)) qq105 qq106
     have qq108 := @Cash.Proof.sendGap ℝ qq5 ℕ (Cash.embeddingNat ℝ) 0 k rfl hk
     have qq109 := Cash.L.packD _ _ (Cash.Proof.certify _ _ _ _ qq107 qq108)
     have qq110 := Cash.L.negD _ _ 6 qq101 (Cash.L.negD _ _ 5 qq102 qq109)
     have qq112 := fun (qq94 : Cash.L.D qq95 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ qq95 _ (@Cash.Proof.normAtom ℝ qq5 (Nat.cast k)) (@Cash.Proof.normAtom ℝ _ _))
       (@Cash.L.linkOne ℝ qq5 Cash.L.Rules.realLaw) qq97 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ qq94 qq98 qq110 (@Cash.L.topD ℝ _ _) rfl
     have qq114 := fun (qq87 : @LE.le ℝ _ (Nat.cast k) 0) => have qq93 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq92 qq87 :); have qq113 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ qq93) (Cash.L.negD _ _ _ qq89
       (Cash.L.refute _ _ qq112)) :); (Cash.L.botD _ qq113 :)
     have qq115 := fun (qq81 : Cash.L.D (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 : Cash.Proof.Q } qq43) (nat_lit 6)) => have qq86 := (fun (qq83 : @LT.lt ℝ _ 0 ((Nat.cast k)⁻¹)) =>
       have qq84 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ qq5 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) qq83 :); have qq85 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ qq84) qq81 :); (Cash.L.botD _ qq85 :) :); (Or.elim (And.left (And.right qq82)) qq86 qq114 :)
     have qq116 := Cash.Proof.preL qq42 _ _ _ 1 (@Cash.Proof.epsL ℝ qq5 qq43)
     have qq117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq116 rfl
     have qq119 := fun (qq79 : Cash.L.D qq48 6) => Cash.L.Product.conflict _ _ _ qq117 1 _ _ (Cash.L.packD _ _ qq80) (Cash.L.refute _ _ qq115) qq79 (@Eq.refl Bool true)
     have qq120 := @Cash.L.weaken ℝ _ qq48 1 3 rfl (Cash.L.refute _ _ qq119)
     have qq121 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 999⟩) rfl) qq71 qq120
     have qq122 := fun (qq40 : Cash.L.D qq50 3) => Cash.L.orClash _ _ _ _ qq78 qq121 qq40
     have qq123 := @Cash.L.unpackD ℝ qq5 qq50 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq122)
     have qq124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ qq5 qq46) (@Eq.refl Bool true)
     have qq125 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ qq5 qq49) rfl
     have qq126 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 4⟩) (⟨3, 0, 4⟩) qq17 rfl
     have qq127 := Cash.Proof.mulL _ _ _ _ _ _ qq125 qq126 (@Cash.Proof.aj ℝ _ _ _)
     let qq128 := Cash.Proof.leaf ⟨1, 0, 4⟩ qq46
     let qq129 := Cash.Proof.leaf ⟨0, 1, 4⟩ qq49
     have qq130 := @Cash.Proof.aj ℝ qq5 qq128 (Cash.Proof.node qq129 (Cash.Proof.leaf ⟨3, 0, 4⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     have qq131 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 4⟩) (⟨3, 0, 4⟩) qq19 rfl
     have qq132 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq124 qq127 qq130) qq131 (@Cash.Proof.aj ℝ _ _ _)
     let qq134 := Cash.Proof.pre (s.val j) 1 Cash.Proof.eps
     let qq135 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨50, 0, 0⟩ qq134)) 1 Cash.Proof.eps
     let qq136 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq135
     let qq137 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq134
     let qq138 := Cash.Proof.pre (Cash.L.Lg qq137) 1 Cash.Proof.eps
     let qq139 := Cash.Proof.node (Cash.Proof.node qq136 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq138) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
       (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq140 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq137
     have qq141 := Cash.Proof.mLeaf _ _ _ (⟨50, 0, 0⟩) (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 qq134) rfl
     have qq142 := @Cash.Proof.cLeaf ℝ qq5 qq138 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq143 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq144 := Cash.Proof.both _ _ _ _ _ _ _ qq142 qq143 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq145 := Cash.Proof.left1 _ _ _ _ _ qq144 (@Cash.Proof.azr ℝ qq5 qq136)
     have qq146 := Cash.Proof.both _ _ _ _ _ _ _ qq145 qq28 (@Cash.Proof.azr ℝ qq5 qq136)
     have qq147 := Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨2, 0, 0⟩) (⟨50, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
     have qq148 := Cash.L.assemble _ _ _ _ _ _ qq56 qq7 (@Cash.Proof.hpos ℝ qq5 (⟨25, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq5 (⟨2, 0, 0⟩) rfl) qq147 (@Cash.Proof.aj ℝ _ _ _)
     have qq149 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨50, 0, 0⟩ qq134)
     let qq150 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq138
     have qq151 := @Cash.Proof.ajs ℝ qq5 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq150
     have qq152 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq150 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq153 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq148 qq140 qq149 qq141 (Cash.Proof.left0 _ _ _ _ _ qq151 qq152) qq146
     have qq154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (⟨50, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq134) rfl
     let qq157 := Cash.Proof.pre (Nat.cast k) 1 qq134
     let qq158 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq157
     let qq160 : ℝ := Cash.Proof.pre (Nat.cast (m.n j)) 1 Cash.Proof.eps
     let qq161 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq160
     have qq162 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq161
     have qq163 := Cash.Proof.left0 _ _ _ _ _ qq96 (@Cash.Proof.azl ℝ qq5 qq161)
     have qq164 := Cash.L.packD _ _ (@Cash.Proof.certify ℝ _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ qq161 _ _ (@Cash.Proof.normAtom ℝ _ _) qq105 (@Cash.Proof.ajs ℝ _ qq161 _)) (@Cash.Proof.sendGap ℝ _ ℕ _ _ _ (@Eq.refl Bool true) hj))
     have qq165 := @Cash.Proof.cLeaf ℝ qq5 qq160 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq166 := Cash.Proof.both _ _ _ _ _ _ _ qq96 qq165 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq167 := @Cash.Proof.cLeaf ℝ qq5 qq160 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq168 := Cash.Proof.both _ _ _ _ _ _ _ qq99 qq167 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq169 := Cash.L.negD _ _ 6 qq168 (Cash.L.negD _ _ 5 qq166 qq164)
     have qq171 := fun (qq159 : Cash.L.D qq161 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq162 (@Cash.L.linkOne ℝ qq5 Cash.L.Rules.realLaw) qq163 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ qq159 qq98 qq169 (@Cash.L.topD ℝ _ _) rfl
     have qq172 := Cash.Proof.preR (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsR ℝ qq5 qq134)
     have qq173 := Cash.Proof.mLeaf _ _ _ (⟨50, 0, 0⟩) (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) qq172 rfl
     have qq174 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq5 50) (@Cash.Proof.normAtom ℝ qq5 (s.val j)) qq141
     have qq175 := Cash.Proof.normMul _ _ _ _ _ qq174 (@Cash.Proof.normAtom ℝ qq5 (Nat.cast k)) qq173
     have qq176 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq5 (Nat.cast (m.n j))) qq165
     let qq177 := Cash.Proof.leaf ⟨50, 0, 0⟩ qq157
     have qq178 := @Cash.Proof.aj ℝ qq5 qq177 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq160)
     have qq179 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq175 qq176 qq178) (@le k s m j)
     have qq180 := Cash.Proof.mLeaf _ _ _ (⟨50, 0, 0⟩) (⟨1, 0, 49⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq157) (@Eq.refl Bool true)
     have qq181 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 49⟩) (⟨0, 1, 49⟩) (@Cash.Proof.epsR ℝ qq5 qq160) rfl
     have qq182 := @Cash.Proof.aj ℝ qq5 qq158 (Cash.Proof.leaf ⟨0, 1, 49⟩ qq160)
     have qq183 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 49⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq180 qq181 qq182) (Cash.L.packD _ _ qq179)
     have qq184 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (⟨50, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq157) rfl
     have qq185 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 49⟩) (⟨50, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq160) rfl
     have qq186 := @Cash.Proof.mulL ℝ _ qq158 (Cash.Proof.leaf ⟨0, 1, 49⟩ qq160) (Cash.Proof.leaf ⟨50, 0, 0⟩ Cash.Proof.eps) qq177 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq160) (Cash.Proof.node qq177 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq160)) qq184 qq185 qq178
     have qq187 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq5 (⟨50, 0, 0⟩) rfl) qq186 qq183
     have qq188 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq177
     have qq189 := @Cash.Proof.left1 ℝ _ qq177 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq160) qq161 Cash.Proof.z qq177 qq167 (@Cash.Proof.azr ℝ qq5 qq177)
     let qq190 := Cash.Proof.pre (Cash.L.Lg qq161) 1 Cash.Proof.eps
     have qq191 := @Cash.Proof.cLeaf ℝ qq5 qq190 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let qq192 := Cash.Proof.pre (Cash.L.Lg qq177) 1 Cash.Proof.eps
     let qq193 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq192
     have qq194 := Cash.Proof.left0 _ _ _ _ _ qq191 (@Cash.Proof.azl ℝ qq5 qq193)
     have qq196 := @Cash.Proof.cLeaf ℝ qq5 qq190 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq197 := @Cash.Proof.cLeaf ℝ qq5 qq192 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq198 := Cash.Proof.both _ _ _ _ _ _ _ qq196 qq197 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     let qq199 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq190
     let qq200 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq192
     let qq201 := Cash.Proof.node qq199 qq200
     have qq202 := Cash.L.negD _ _ _ qq198 (@Cash.L.topD ℝ qq5 qq201)
     have qq204 := fun (qq156 : Cash.L.D qq158 6) => have qq195 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq5 (⟨50, 0, 0⟩) rfl) qq184 qq156 :);
       (Cash.L.OrderBox.conflict _ _ _ _ _ _ qq188 qq162 qq189 qq194 _ _ _ 7 qq195 (Cash.L.refute _ _ qq171) qq187 qq202 (@Eq.refl Bool true) :)
     have qq205 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq172 rfl
     have qq207 := fun (qq155 : Cash.L.D qq137 6) => Cash.L.Product.conflict _ _ _ qq205 _ _ _ qq155 (Cash.L.refute _ _ qq112) (Cash.L.refute _ _ qq204) (@Eq.refl Bool true)
     have qq208 := @Cash.L.weaken ℝ _ qq137 1 3 rfl (Cash.L.refute _ _ qq207)
     have qq209 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq5 (⟨50, 0, 0⟩) rfl) qq154 qq208
     have qq210 := fun (qq133 : Cash.L.D qq139 3) => Cash.L.orClash _ _ _ _ qq153 qq209 qq133
     have qq211 := @Cash.L.unpackD ℝ qq5 qq139 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq210)
     have qq212 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ qq5 qq135) (@Eq.refl Bool true)
     have qq213 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ qq5 qq138) rfl
     have qq214 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 4⟩) (⟨2, 0, 4⟩) qq17 rfl
     have qq215 := Cash.Proof.mulL _ _ _ _ _ _ qq213 qq214 (@Cash.Proof.aj ℝ _ _ _)
     let qq216 := Cash.Proof.leaf ⟨0, 1, 4⟩ qq135
     let qq217 := Cash.Proof.leaf ⟨1, 0, 4⟩ qq138
     have qq218 := @Cash.Proof.aj ℝ qq5 qq216 (Cash.Proof.node qq217 (Cash.Proof.leaf ⟨2, 0, 4⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     have qq219 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) qq19 rfl
     have qq220 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq212 qq215 qq218) qq219 (@Cash.Proof.aj ℝ _ _ _)
     have qq222 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq5 (⟨50, 0, 0⟩) rfl) qq184 (@Cash.L.topD ℝ qq5 qq158)
     have qq224 := fun (qq221 : Cash.L.D qq201 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq188 qq162 qq189 qq194 _ _ _ 2 qq222 (Cash.L.refute _ _ qq171) qq187 (@Cash.L.negD ℝ _ qq201 _ 1 qq198 qq221) rfl
     have qq225 := Cash.L.negD _ _ _ qq198 (Cash.L.refute _ _ qq224)
     have qq226 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq190) qq193) Cash.Proof.Kind.ge qq225
     have qq227 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ qq5 qq190) rfl
     have qq228 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ qq5 qq192) rfl
     have qq229 := Cash.Proof.mulL _ _ _ _ _ _ qq227 qq228 (@Cash.Proof.aj ℝ _ _ _)
     have qq230 := Cash.Proof.hmul _ _ _ _ _ qq226 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 4⟩) rfl) qq229
     have qq231 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ qq211 qq220) qq230 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ qq216 _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ qq216 _) (@Cash.Proof.ajs ℝ _ _ _)
       (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have qq232 := @Cash.Proof.aLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 4⟩) (⟨2, 0, 4⟩) (⟨1, 0, 0⟩) rfl
     have qq233 := @Cash.Proof.aj ℝ qq5 qq129 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let qq234 := Cash.Proof.node qq129 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq235 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq232 qq233) (@Cash.Proof.aj ℝ qq5 qq217 qq234)
     let qq236 := Cash.Proof.leaf ⟨1, 0, 4⟩ qq192
     let qq237 := Cash.Proof.node qq217 qq234
     have qq238 := Cash.Proof.right1 _ _ _ _ _ qq235 (@Cash.Proof.aj ℝ qq5 qq236 qq237)
     let qq239 := Cash.Proof.leaf ⟨0, 1, 4⟩ qq190
     let qq240 := Cash.Proof.node qq216 qq239
     let qq241 := Cash.Proof.node qq128 qq240
     let qq242 := Cash.Proof.node qq236 qq237
     have qq243 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq128 qq240) qq238 (@Cash.Proof.aj ℝ qq5 qq241 qq242)
     have qq244 := @Cash.Proof.aLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 4⟩) (⟨1, 0, 4⟩) (⟨4, 0, 4⟩) rfl
     have qq245 := Cash.Proof.both _ _ _ _ _ _ _ qq243 qq244 (@Cash.Proof.aj ℝ _ _ _)
     have qq246 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ qq123 qq132) qq231 qq245
     have qq247 := @Cash.Proof.aLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 5047458214560214, 83332⟩) (⟨4, 0, 4⟩) (⟨0, 25237291072467738, 416664⟩) rfl
     have qq248 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨174931573903241470994933, 0, 4166649999999⟩ Cash.Proof.eps) qq241
     let qq249 := Cash.Proof.node (Cash.Proof.leaf ⟨174931573903241470994933, 0, 4166649999999⟩ Cash.Proof.eps) qq241
     have qq250 := Cash.Proof.right0 _ _ _ _ _ qq248 (@Cash.Proof.aj ℝ qq5 qq249 qq242)
     have qq251 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq249 qq242) (Cash.Proof.leaf ⟨0, 25237291072467738, 416664⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq252 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq35 qq36 qq39) qq246 (Cash.Proof.both _ _ _ _ _ _ _ qq250 qq247 qq251)
     let qq254 := Cash.Proof.pre (log (Nat.cast k)) 1 Cash.Proof.eps
     let qq255 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq254
     let qq256 := Cash.Proof.node qq136 (Cash.Proof.node qq255 qq200)
     have qq257 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq5 (Nat.cast k)) (@Cash.Proof.normAtom ℝ qq5 (log (Nat.cast k)))
     have qq258 := @Cash.Proof.cLeaf ℝ qq5 qq135 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq259 := @Cash.Proof.cLeaf ℝ qq5 qq254 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq260 := Cash.Proof.left0 _ _ _ _ _ qq259 (@Cash.Proof.azl ℝ qq5 qq193)
     have qq261 := Cash.Proof.both _ _ _ _ _ _ _ qq258 qq260 (@Cash.Proof.azl ℝ qq5 qq193)
     have qq262 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq149 qq257 qq188 qq173 (@Cash.Proof.aj ℝ qq5 qq136 qq255) qq261
     have qq263 := @Cash.L.weaken ℝ _ qq158 1 3 rfl (Cash.L.refute _ _ qq204)
     have qq264 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq5 (⟨50, 0, 0⟩) rfl) qq184 qq263
     have qq265 := @Cash.Proof.cLeaf ℝ qq5 qq135 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq266 := @Cash.Proof.cLeaf ℝ qq5 qq254 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq267 := Cash.Proof.both _ _ _ _ _ _ _ qq266 qq197 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq268 := Cash.Proof.both _ _ _ _ _ _ _ qq265 qq267 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq270 := fun (qq253 : Cash.L.D qq256 3) => Cash.L.orClash _ _ _ _ qq262 qq264 (Cash.L.negD _ _ _ qq268 qq253)
     have qq271 := @Cash.L.unpackD ℝ qq5 qq256 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq270)
     have qq272 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ qq5 qq135) rfl
     have qq273 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ qq5 qq254) rfl
     have qq274 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ qq5 qq192) rfl
     have qq275 := Cash.Proof.mulL _ _ _ _ _ _ qq273 qq274 (@Cash.Proof.aj ℝ _ _ _)
     let qq276 := Cash.Proof.leaf ⟨1, 0, 4⟩ qq135
     let qq277 := Cash.Proof.leaf ⟨0, 1, 4⟩ qq192
     have qq278 := @Cash.Proof.aj ℝ qq5 qq276 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 4⟩ qq254) qq277)
     have qq279 := Cash.Proof.heqMul _ _ _ qq271 (Cash.Proof.mulL _ _ _ _ _ _ qq272 qq275 qq278)
     let qq280 := Cash.Proof.pre t 1 Cash.Proof.eps
     have qq281 := @Cash.Proof.cLeaf ℝ qq5 qq280 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
     have qq282 := Cash.Proof.both _ _ _ _ _ _ _ qq99 qq281 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq283 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
     have qq284 := @Cash.Proof.cLeaf ℝ qq5 qq280 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq285 := Cash.Proof.both _ _ _ _ _ _ _ qq283 qq284 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq286 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
     have qq287 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq5 32) qq286
     let qq288 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq280
     have qq289 := @Cash.Proof.ajs ℝ qq5 qq288 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
     have qq290 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 t) qq287 qq289
     have qq291 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq290 ht
     have qq292 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
     have qq293 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ qq5 qq280) rfl
     have qq294 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 31⟩ qq280)
     have qq295 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq292 qq293 qq294) (Cash.L.negD _ _ 5 qq285 (Cash.L.packD _ _ qq291))
     have qq296 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ qq280)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ qq282 qq295)
     have qq297 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨608, 0, 0⟩) (⟨0, 608, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
     have qq298 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨608, 0, 0⟩) (⟨19, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq280) rfl
     let qq299 := Cash.Proof.leaf ⟨19, 0, 0⟩ qq280
     have qq300 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 608, 0⟩ Cash.Proof.eps) qq299
     have qq301 := Cash.Proof.hmul _ _ _ _ _ qq296 (@Cash.Proof.hpos ℝ qq5 (⟨608, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq297 qq298 qq300)
     have qq302 := And.right (And.right (Cash.L.Rules.inv (Nat.cast k)))
     have qq303 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq5 (log (Nat.cast k))) qq266
     let qq304 := Cash.Proof.pre (log (Nat.cast k)⁻¹) 1 Cash.Proof.eps
     have qq305 := @Cash.Proof.cLeaf ℝ qq5 qq304 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq306 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq5 (log (Nat.cast k)⁻¹)) qq305
     let qq307 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq304
     have qq308 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq254) qq307
     have qq309 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq303 qq306 qq308) qq302
     have qq310 := @Cash.Proof.cLeaf ℝ qq5 qq304 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq311 := Cash.Proof.both _ _ _ _ _ _ _ qq259 qq310 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     let qq312 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq304
     have qq313 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq255 qq312) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 qq311 (Cash.L.packD _ _ qq309))
     have qq314 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ qq5 qq304) rfl
     have qq315 := Cash.Proof.mulL _ _ _ _ _ _ qq273 qq314 (@Cash.Proof.aj ℝ _ _ _)
     have qq316 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq301 (Cash.Proof.heqMul _ _ _ qq313 qq315) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ qq299 _ _ _ (@Cash.Proof.ajs ℝ _ qq299 _) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.aj ℝ _ _ _))
     have qq317 := @Cash.Proof.ajs ℝ qq5 qq276 (Cash.Proof.leaf ⟨0, 608, 0⟩ Cash.Proof.eps)
     have qq318 := @Cash.Proof.aLeaf ℝ qq5 qq254 (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (⟨2, 0, 4⟩) rfl
     let qq319 := Cash.Proof.leaf ⟨2, 0, 4⟩ qq254
     let qq320 := Cash.Proof.node qq299 qq277
     have qq321 := Cash.Proof.both _ _ _ _ _ _ _ qq318 (@Cash.Proof.ajs ℝ qq5 qq277 qq299) (@Cash.Proof.aj ℝ qq5 qq319 qq320)
     let qq322 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 608, 0⟩ Cash.Proof.eps) qq276
     let qq323 := Cash.Proof.node qq319 qq320
     have qq324 := Cash.Proof.both _ _ _ _ _ _ _ qq317 qq321 (@Cash.Proof.aj ℝ qq5 qq322 qq323)
     have qq325 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq322 qq323) (Cash.Proof.leaf ⟨1, 0, 4⟩ qq304)
     have qq326 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq279 qq316 (Cash.Proof.right0 _ _ _ _ _ qq324 qq325)
     let qq328 := Cash.Proof.pre (log qq2) 1 Cash.Proof.eps
     let qq329 := Cash.Proof.pre qq42 1 (Cash.Proof.pre (Nat.cast k)⁻¹ 1 qq134)
     let qq330 := Cash.Proof.leaf ⟨1, 0, 1999⟩ qq329
     let qq331 := Cash.Proof.pre (Cash.L.Lg qq330) 1 Cash.Proof.eps
     let qq332 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq331
     let qq333 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq328) qq332
     have qq334 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq330
     have qq335 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1999⟩) (⟨1, 0, 1999⟩) (@Cash.Proof.epsR ℝ qq5 qq329) rfl
     let qq337 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq329
     have qq338 := Cash.Proof.preL ((Nat.cast k)⁻¹) _ _ _ 1 (@Cash.Proof.epsL ℝ qq5 qq134)
     have qq339 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq42 _ _ _ 1 qq338) (@Eq.refl Bool true)
     have qq341 := fun (qq336 : Cash.L.D qq337 6) => Cash.L.Product.conflict _ _ _ qq339 _ _ _ (Cash.L.refute _ _ qq119) (Cash.L.refute _ _ qq207) qq336 rfl
     have qq342 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1999⟩) rfl) qq335 (Cash.L.refute _ _ qq341)
     have qq343 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
     have qq344 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ qq5 1000) qq343
     have qq345 := Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ qq48 (@Cash.Rules.div_rule ℝ _ qq42 _) (@Cash.Proof.normMul ℝ _ qq42 _ _ _ qq48 (@Cash.Proof.normAtom ℝ _ qq42) (@Cash.Proof.normAtom ℝ _ _) qq117)) qq344 qq71
     have qq346 := Eq.trans (@Cash.Rules.div_rule ℝ qq5 (radius t k) 1000) qq345
     have qq347 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
     have qq348 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ qq5 2) qq347
     have qq349 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq134) rfl
     have qq350 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 (s.val j)) qq348 qq349
     have qq351 := Eq.trans (@Cash.Rules.div_rule ℝ qq5 (s.val j) 2) qq350
     have qq352 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1999⟩) (Cash.Proof.preL qq42 _ _ _ 1 qq338) rfl
     have qq353 := @Cash.Proof.cLeaf ℝ qq5 qq329 (⟨1, 0, 1999⟩) (⟨0, 1, 1999⟩) rfl
     have qq354 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ qq346 qq351 qq352) qq353
     have qq355 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq2) qq354 (@Cash.Proof.ajs ℝ _ _ _)
     have qq357 := @Cash.Proof.cLeaf ℝ qq5 qq329 (⟨0, 1, 1999⟩) (⟨1, 0, 1999⟩) rfl
     let qq358 := Cash.Proof.pre qq2 1 Cash.Proof.eps
     have qq359 := @Cash.Proof.cLeaf ℝ qq5 qq358 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq360 := Cash.Proof.both _ _ _ _ _ _ _ qq357 qq359 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq361 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1999⟩) (⟨2000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq329) rfl
     have qq362 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2000, 0, 0⟩) (⟨0, 2000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq358) (@Eq.refl Bool true)
     have qq363 := @Cash.Proof.aj ℝ qq5 qq337 (Cash.Proof.leaf ⟨0, 2000, 0⟩ qq358)
     have qq365 := Cash.Proof.mLeaf _ _ _ (⟨0, 2000, 0⟩) (⟨1, 0, 1999⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq358) rfl
     have qq366 := @Cash.Proof.aj ℝ qq5 qq330 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq358)
     have qq368 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq2) (@Cash.Proof.normAtom ℝ qq5 (log qq2))
     have qq369 := @Cash.Proof.cLeaf ℝ qq5 qq358 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq370 := @Cash.Proof.left1 ℝ _ qq330 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq358) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq358) Cash.Proof.z qq330 qq369 (@Cash.Proof.azr ℝ qq5 qq330)
     have qq371 := @Cash.Proof.cLeaf ℝ qq5 qq328 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq372 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq331)
     have qq373 := @Cash.L.topD ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq358)
     have qq374 := @Cash.Proof.cLeaf ℝ qq5 qq328 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq375 := @Cash.Proof.cLeaf ℝ qq5 qq331 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq376 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ qq328) qq332 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq328) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq331) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq374 qq375 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq380 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ qq5 qq328) rfl
     have qq381 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ qq5 qq331) (@Eq.refl Bool true)
     let qq382 := Cash.Proof.leaf ⟨1, 0, 4⟩ qq328
     let qq383 := Cash.Proof.leaf ⟨0, 1, 4⟩ qq331
     have qq384 := Cash.Proof.mulL _ _ _ _ _ _ qq380 qq381 (@Cash.Proof.aj ℝ qq5 qq382 qq383)
     let qq387 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq49
     let qq388 := Cash.Proof.pre (log qq42) 1 Cash.Proof.eps
     let qq389 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq388
     let qq390 := Cash.Proof.node qq387 (Cash.Proof.node qq389 qq307)
     have qq391 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq42) (@Cash.Proof.normAtom ℝ qq5 (log qq42))
     have qq392 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ _ _ qq95 _ (@Cash.Proof.normAtom ℝ qq5 (Nat.cast k)) (@Cash.Proof.normAtom ℝ qq5 (Nat.cast k)) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normAtom ℝ qq5 (log
       (Nat.cast k)⁻¹))
     have qq393 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq388) qq312
     have qq394 := @Cash.Proof.cLeaf ℝ qq5 qq388 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq395 := Cash.Proof.both _ _ _ _ _ _ _ qq394 qq310 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq396 := Cash.Proof.left1 _ _ _ _ _ qq395 (@Cash.Proof.azr ℝ qq5 qq387)
     have qq397 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq391 qq392 (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq48) qq117 qq393 qq396
     have qq398 := fun (qq386 : Cash.L.D qq390 3) => Cash.L.orClash _ _ _ _ qq397 qq120 qq386
     have qq399 := @Cash.L.unpackD ℝ qq5 qq390 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq398)
     have qq400 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ qq5 qq49) rfl
     have qq401 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ qq5 qq388) rfl
     have qq402 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ qq5 qq304) rfl
     have qq403 := Cash.Proof.mulL _ _ _ _ _ _ qq401 qq402 (@Cash.Proof.aj ℝ _ _ _)
     let qq404 := Cash.Proof.leaf ⟨1, 0, 4⟩ qq49
     let qq405 := Cash.Proof.leaf ⟨0, 1, 4⟩ qq388
     have qq406 := @Cash.Proof.aj ℝ qq5 qq404 (Cash.Proof.node qq405 (Cash.Proof.leaf ⟨0, 1, 4⟩ qq304))
     have qq407 := Cash.Proof.heqMul _ _ _ qq399 (Cash.Proof.mulL _ _ _ _ _ _ qq400 qq403 qq406)
     have qq408 := @Cash.Proof.hpos ℝ qq5 (⟨50000000, 0, 34657358⟩) rfl
     have qq409 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
     have qq410 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq411 := Cash.L.log2Lower _ _ qq7 (Cash.Proof.left0 _ _ _ _ _ qq409 qq410)
     have qq412 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq413 := Cash.Proof.both _ _ _ _ _ _ _ qq409 qq412 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq414 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
     have qq415 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) qq19 rfl
     have qq416 := Cash.Proof.mulL _ _ _ _ _ _ qq414 qq415 (@Cash.Proof.aj ℝ _ _ _)
     have qq417 := Cash.L.posScaleD _ _ _ 2 qq408 qq416 (Cash.L.negD _ _ 1 qq413 (Cash.L.packD _ _ qq411))
     have qq418 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
     have qq419 := Cash.Proof.both _ _ _ _ _ _ _ qq99 qq418 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq420 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq419 qq417)
     have qq421 := @Cash.Proof.hpos ℝ qq5 (⟨174931571369918270994933, 0, 4166649999999⟩) rfl
     have qq422 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨174931571369918270994933, 0, 4166649999999⟩) (⟨0, 174931571369918270994933, 4166649999999⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
     have qq423 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨174931571369918270994933, 0, 4166649999999⟩) (⟨5047458214283387, 0, 83332⟩) qq19 rfl
     have qq424 := Cash.Proof.mulL _ _ _ _ _ _ qq422 qq423 (@Cash.Proof.aj ℝ _ _ _)
     have qq425 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq407 (Cash.Proof.hmul _ _ _ _ _ qq420 qq421 qq424) (@Cash.Proof.both ℝ _ qq404 _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ qq404 _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have qq427 := @Cash.Proof.cLeaf ℝ qq5 qq304 (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) rfl
     have qq428 := @Cash.Proof.right1 ℝ _ qq405 (Cash.Proof.leaf ⟨0, 1, 4⟩ qq304) (Cash.Proof.leaf ⟨1, 0, 4⟩ qq304) Cash.Proof.z qq405 qq427 (@Cash.Proof.azr ℝ qq5 qq405)
     have qq429 := Cash.Proof.right1 _ _ _ _ _ qq428 (@Cash.Proof.aj ℝ qq5 qq382 qq405)
     let qq430 := Cash.Proof.node qq382 qq405
     let qq431 := Cash.Proof.node qq383 (Cash.Proof.leaf ⟨5047458214283387, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq432 := Cash.Proof.right0 _ _ _ _ _ qq429 (@Cash.Proof.aj ℝ qq5 qq430 qq431)
     have qq433 := @Cash.Proof.aLeaf ℝ qq5 Cash.Proof.eps (⟨0, 608, 0⟩) (⟨0, 174931571369918270994933, 4166649999999⟩) (⟨0, 174931573903241470994933, 4166649999999⟩) rfl
     have qq434 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 174931573903241470994933, 4166649999999⟩ Cash.Proof.eps) qq276
     let qq435 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 174931573903241470994933, 4166649999999⟩ Cash.Proof.eps) qq276
     let qq436 := Cash.Proof.node qq323 qq404
     have qq437 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq433 qq434) (@Cash.Proof.aj ℝ qq5 qq323 qq404) (@Cash.Proof.aj ℝ qq5 qq435 qq436)
     have qq438 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq435 qq436) (Cash.Proof.node qq430 qq431)
     have qq440 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨174931573903241470994933, 0, 4166649999999⟩) (⟨0, 174931573903241470994933, 4166649999999⟩) rfl
     have qq441 := @Cash.Proof.cLeaf ℝ qq5 qq135 (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) rfl
     have qq442 := @Cash.Proof.left0 ℝ _ qq216 qq239 qq276 Cash.Proof.z qq239 qq441 (@Cash.Proof.azl ℝ qq5 qq239)
     let qq443 := Cash.Proof.node qq128 qq239
     have qq444 := @Cash.Proof.left1 ℝ _ qq128 qq240 qq276 qq239 qq443 qq442 (@Cash.Proof.aj ℝ qq5 qq128 qq239)
     have qq445 := Cash.Proof.both _ _ _ _ _ _ _ qq440 qq444 (@Cash.Proof.azl ℝ qq5 qq443)
     have qq446 := @Cash.Proof.cLeaf ℝ qq5 qq192 (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) rfl
     have qq447 := Cash.Proof.right1 _ _ _ _ _ qq446 (@Cash.Proof.azr ℝ qq5 qq299)
     let qq448 := Cash.Proof.node qq319 qq299
     have qq449 := @Cash.Proof.right1 ℝ _ qq319 qq320 qq236 qq299 qq448 qq447 (@Cash.Proof.aj ℝ qq5 qq319 qq299)
     have qq450 := @Cash.Proof.cLeaf ℝ qq5 qq49 (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) rfl
     have qq451 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq452 := @Cash.Proof.aj ℝ qq5 qq217 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq453 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq450 qq451) qq452
     let qq454 := Cash.Proof.node qq217 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq455 := Cash.Proof.both _ _ _ _ _ _ _ qq449 qq453 (@Cash.Proof.aj ℝ qq5 qq448 qq454)
     have qq456 := Cash.Proof.both _ _ _ _ _ _ _ qq445 qq455 (@Cash.Proof.aj ℝ _ qq443 _)
     have qq457 := @Cash.Proof.aLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 25237291072467738, 416664⟩) (⟨5047458214283387, 0, 83332⟩) (⟨0, 1050803, 416664⟩) rfl
     have qq458 := @Cash.Proof.aj ℝ qq5 qq383 (Cash.Proof.leaf ⟨0, 1050803, 416664⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let qq459 := Cash.Proof.node qq383 (Cash.Proof.leaf ⟨0, 1050803, 416664⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq460 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq457 qq458) (@Cash.Proof.aj ℝ qq5 qq430 qq459)
     have qq461 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq443 (Cash.Proof.node qq448 qq454)) (Cash.Proof.node qq430 qq459)
     have qq463 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 t) (@Cash.Proof.normAtom ℝ qq5 (log (Nat.cast k))) (@Cash.Proof.ajs ℝ qq5 qq288 qq255)
     have qq464 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 qq254) rfl
     have qq465 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 qq280) rfl
     have qq466 := Cash.Proof.mulR _ _ _ _ _ _ qq464 qq465 (@Cash.Proof.aj ℝ _ _ _)
     have qq467 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq5 100) qq463 qq466
     have qq468 := @Cash.Proof.cLeaf ℝ qq5 qq254 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
     have qq469 := @Cash.Proof.cLeaf ℝ qq5 qq280 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
     have qq470 := Cash.Proof.both _ _ _ _ _ _ _ qq468 qq469 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq471 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ qq467 qq470) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 (log qq2)) qq374) (@Cash.Proof.aj ℝ _ _ _)
     have qq472 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq471 (And.right (Cash.L.Rules.exp (-precision t k)))
     have qq473 := @Cash.Proof.cLeaf ℝ qq5 qq254 (⟨0, 100, 0⟩) (⟨100, 0, 0⟩) rfl
     have qq474 := @Cash.Proof.cLeaf ℝ qq5 qq280 (⟨0, 100, 0⟩) (⟨100, 0, 0⟩) rfl
     have qq475 := Cash.Proof.both _ _ _ _ _ _ _ qq473 qq474 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq476 := Cash.Proof.both _ _ _ _ _ _ _ qq475 qq371 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq477 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) (@Cash.Proof.epsR ℝ qq5 qq328) rfl
     have qq478 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq254) rfl
     have qq479 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq280) rfl
     have qq480 := Cash.Proof.mulL _ _ _ _ _ _ qq478 qq479 (@Cash.Proof.aj ℝ qq5 qq255 qq288)
     let qq481 := Cash.Proof.node qq255 qq288
     let qq482 := Cash.Proof.leaf ⟨1, 0, 99⟩ qq328
     have qq483 := Cash.Proof.mulL _ _ _ _ _ _ qq480 qq477 (@Cash.Proof.aj ℝ qq5 qq481 qq482)
     have qq484 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 99⟩) rfl) qq483 (Cash.L.negD _ _ 4 qq476 (Cash.L.packD _ _ qq472))
     have qq485 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq481 qq482) Cash.Proof.Kind.eq qq484
     have qq486 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 99⟩) (⟨0, 20, 0⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ qq5 qq328) rfl
     have qq487 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20, 0⟩) (⟨0, 20, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq254) rfl
     have qq488 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20, 0⟩) (⟨0, 20, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq280) rfl
     have qq489 := Cash.Proof.mulL _ _ _ _ _ _ qq487 qq488 (@Cash.Proof.aj ℝ _ _ _)
     let qq490 := Cash.Proof.leaf ⟨0, 20, 0⟩ qq254
     let qq491 := Cash.Proof.leaf ⟨0, 1, 4⟩ qq328
     have qq492 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq490 (Cash.Proof.leaf ⟨0, 20, 0⟩ qq280)) qq491
     have qq493 := Cash.Proof.heqMul _ _ _ qq485 (Cash.Proof.mulL _ _ _ _ _ _ qq489 qq486 qq492)
     have qq494 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
     have qq495 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq5 5) qq494
     have qq496 := Cash.Proof.mLeaf _ _ _ (⟨0, 5, 0⟩) (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) (@Cash.Proof.epsL ℝ qq5 qq280) rfl
     have qq497 := Cash.Proof.normMul _ _ _ _ _ qq495 (@Cash.Proof.normAtom ℝ qq5 t) qq496
     have qq498 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 5, 0⟩ qq280) qq389
     have qq499 := @Cash.Proof.cLeaf ℝ qq5 qq388 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq500 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq5 (log qq42)) qq499
     have qq501 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq497 qq500 qq498) (And.right (Cash.L.Rules.exp (-5 * t)))
     have qq502 := @Cash.Proof.cLeaf ℝ qq5 qq280 (⟨0, 5, 0⟩) (⟨5, 0, 0⟩) rfl
     have qq503 := Cash.Proof.both _ _ _ _ _ _ _ qq502 qq394 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq504 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq280) rfl
     have qq505 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ qq5 qq388) rfl
     have qq506 := Cash.Proof.mulL _ _ _ _ _ _ qq504 qq505 (@Cash.Proof.aj ℝ _ qq288 _)
     have qq507 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 4⟩) rfl) qq506 (Cash.L.negD _ _ 4 qq503 (Cash.L.packD _ _ qq501))
     let qq508 := Cash.Proof.leaf ⟨1, 0, 4⟩ qq388
     have qq509 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq288 qq508) Cash.Proof.Kind.eq qq507
     have qq512 := fun (qq510 : Cash.L.D qq199 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq162 (@Cash.L.linkOne ℝ qq5 Cash.L.Rules.realLaw) qq163 (@Cash.Proof.azr ℝ qq5 qq199) _ 1 5 _ (@Cash.L.topD ℝ qq5 qq161) qq98 qq169 qq510 rfl
     have qq513 := @Cash.L.unpackD ℝ qq5 qq199 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq512)
     have qq514 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ qq5 qq190) rfl
     have qq515 := Cash.Proof.hmul _ _ _ _ _ qq513 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 4⟩) rfl) qq514
     have qq516 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq509 qq515 (@Cash.Proof.left0 ℝ _ qq288 qq508 _ _ _ (@Cash.Proof.ajs ℝ _ qq288 _) (@Cash.Proof.aj ℝ _ _ qq508))
     have qq517 := @Cash.Proof.aLeaf ℝ qq5 qq280 (⟨0, 20, 0⟩) (⟨1, 0, 0⟩) (⟨0, 19, 0⟩) rfl
     let qq518 := Cash.Proof.leaf ⟨0, 19, 0⟩ qq280
     let qq519 := Cash.Proof.node qq490 qq518
     have qq520 := @Cash.Proof.left1 ℝ _ qq490 (Cash.Proof.leaf ⟨0, 20, 0⟩ qq280) qq288 qq518 qq519 qq517 (@Cash.Proof.aj ℝ qq5 qq490 qq518)
     let qq521 := Cash.Proof.leaf ⟨1, 0, 4⟩ qq190
     have qq522 := Cash.Proof.right1 _ _ _ _ _ qq520 (@Cash.Proof.aj ℝ qq5 qq521 qq519)
     let qq523 := Cash.Proof.node qq491 qq508
     have qq524 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq521 qq519) qq523
     have qq525 := Cash.Proof.both _ _ _ _ _ _ _ qq522 (@Cash.Proof.aj ℝ qq5 qq491 qq508) qq524
     have qq526 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq493 qq516 qq525
     let qq528 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 1⟩ qq134)) 1 Cash.Proof.eps
     let qq529 := Cash.Proof.node qq150 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq528) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     have qq530 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
     have qq531 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ qq5 Cash.L.Rules.realLaw) qq7 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.hpos ℝ qq5 (⟨2, 0, 0⟩) rfl) qq530 qq28
     have qq532 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 1⟩ qq134)
     have qq533 := @Cash.Proof.aj ℝ qq5 qq150 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let qq534 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq528
     have qq535 := Cash.Proof.left1 _ _ _ _ _ qq412 (@Cash.Proof.azr ℝ qq5 qq534)
     have qq536 := Cash.Proof.both _ _ _ _ _ _ _ qq142 qq535 (@Cash.Proof.azl ℝ qq5 qq534)
     have qq537 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq140 qq531 qq532 qq349 qq533 qq536
     have qq538 := @Cash.Proof.cLeaf ℝ qq5 qq138 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq539 := @Cash.Proof.cLeaf ℝ qq5 qq528 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq540 := Cash.Proof.both _ _ _ _ _ _ _ qq539 qq28 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq541 := Cash.Proof.both _ _ _ _ _ _ _ qq538 qq540 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq543 := fun (qq527 : Cash.L.D qq529 3) => Cash.L.orClash _ _ _ _ qq537 (@Cash.L.posScaleD ℝ _ qq137 _ _ 3 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq349 qq208) (Cash.L.negD _ _ _ qq541 qq527)
     have qq544 := @Cash.L.unpackD ℝ qq5 qq529 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq543)
     have qq545 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ qq5 qq138) rfl
     have qq546 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ qq5 qq528) rfl
     have qq547 := Cash.Proof.mulL _ _ _ _ _ _ qq546 qq219 (@Cash.Proof.aj ℝ _ _ _)
     let qq548 := Cash.Proof.leaf ⟨0, 1, 4⟩ qq138
     have qq549 := @Cash.Proof.aj ℝ qq5 qq548 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 4⟩ qq528) (Cash.Proof.leaf ⟨1, 0, 4⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     have qq550 := Cash.Proof.heqMul _ _ _ qq544 (Cash.Proof.mulL _ _ _ _ _ _ qq545 qq547 qq549)
     let qq552 := Cash.Proof.node qq47 (Cash.Proof.node qq534 qq332)
     have qq553 := @Cash.L.weaken ℝ _ qq337 1 3 rfl (Cash.L.refute _ _ qq341)
     have qq554 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1999⟩) rfl) qq335 qq553
     have qq555 := @Cash.Proof.cLeaf ℝ qq5 qq46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq556 := @Cash.Proof.cLeaf ℝ qq5 qq528 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq557 := Cash.Proof.both _ _ _ _ _ _ _ qq556 qq375 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq558 := Cash.Proof.both _ _ _ _ _ _ _ qq555 qq557 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq559 := @Cash.Proof.cLeaf ℝ qq5 qq46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq560 := Cash.Proof.both _ _ _ _ _ _ _ qq559 (Cash.Proof.left0 _ _ _ _ _ qq539 qq372) qq372
     have qq561 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq45) qq532 qq334 qq352 (@Cash.Proof.aj ℝ qq5 qq47 qq534) qq560
     have qq563 := fun (qq551 : Cash.L.D qq552 3) => Cash.L.orClash _ _ _ _ qq561 qq554 (Cash.L.negD _ _ _ qq558 qq551)
     have qq564 := @Cash.L.unpackD ℝ qq5 qq552 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq563)
     have qq565 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ qq5 qq46) rfl
     have qq566 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ qq5 qq528) rfl
     have qq567 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ qq5 qq331) rfl
     let qq568 := Cash.Proof.leaf ⟨0, 1, 4⟩ qq528
     let qq569 := Cash.Proof.leaf ⟨1, 0, 4⟩ qq331
     have qq570 := Cash.Proof.mulL _ _ _ _ _ _ qq566 qq567 (@Cash.Proof.aj ℝ qq5 qq568 qq569)
     let qq571 := Cash.Proof.leaf ⟨0, 1, 4⟩ qq46
     have qq572 := @Cash.Proof.aj ℝ qq5 qq571 (Cash.Proof.node qq568 qq569)
     have qq573 := Cash.Proof.heqMul _ _ _ qq564 (Cash.Proof.mulL _ _ _ _ _ _ qq565 qq570 qq572)
     have qq574 := @Cash.Proof.cLeaf ℝ qq5 qq528 (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) rfl
     have qq575 := @Cash.Proof.right0 ℝ _ qq568 qq569 (Cash.Proof.leaf ⟨1, 0, 4⟩ qq528) Cash.Proof.z qq569 qq574 (@Cash.Proof.azl ℝ qq5 qq569)
     have qq576 := @Cash.Proof.aj ℝ qq5 qq569 (Cash.Proof.leaf ⟨1, 0, 4⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let qq577 := Cash.Proof.node qq569 (Cash.Proof.leaf ⟨1, 0, 4⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq578 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq571 qq548) qq577
     have qq579 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq548 qq571) (Cash.Proof.left0 _ _ _ _ _ qq575 qq576) qq578
     have qq582 := fun (qq580 : Cash.L.D qq255 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq257 (@Cash.L.linkOne ℝ qq5 Cash.L.Rules.realLaw) qq97 (@Cash.Proof.azr ℝ qq5 qq255) _ 1 5 _ (@Cash.L.topD ℝ qq5 qq95) qq98 qq110 qq580 rfl
     have qq583 := @Cash.L.unpackD ℝ qq5 qq255 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq582)
     have qq584 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨98, 0, 4⟩) (⟨98, 0, 4⟩) (@Cash.Proof.epsR ℝ qq5 qq254) rfl
     have qq585 := Cash.Proof.hmul _ _ _ _ _ qq583 (@Cash.Proof.hpos ℝ qq5 (⟨98, 0, 4⟩) rfl) qq584
     have qq586 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hadd _ _ _ _ _ qq550 qq573 qq579) qq585 (@Cash.Proof.left0 ℝ _ _ qq577 _ _ _ (@Cash.Proof.left1 ℝ _ qq571 qq548 _ _ _ (@Cash.Proof.ajs ℝ _ qq548 _)
       (@Cash.Proof.aj ℝ _ qq571 _)) (@Cash.Proof.aj ℝ _ _ qq577))
     have qq587 := @Cash.Proof.aLeaf ℝ qq5 qq254 (⟨0, 20, 0⟩) (⟨98, 0, 4⟩) (⟨0, 2, 4⟩) rfl
     have qq588 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 2, 4⟩ qq254) qq518
     let qq589 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 4⟩ qq254) qq518
     have qq590 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq587 qq588) (@Cash.Proof.aj ℝ qq5 qq589 qq548)
     let qq591 := Cash.Proof.node qq571 qq521
     let qq592 := Cash.Proof.node qq589 qq548
     have qq593 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq521 qq571) qq590 (@Cash.Proof.aj ℝ qq5 qq591 qq592)
     have qq594 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq591 qq592) (Cash.Proof.node qq523 qq577)
     have qq595 := Cash.Proof.both _ _ _ _ _ _ _ qq593 (@Cash.Proof.aj ℝ qq5 qq523 qq577) qq594
     have qq596 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq526 qq586 qq595
     have qq597 := @Cash.Proof.cLeaf ℝ qq5 qq46 (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) rfl
     have qq598 := @Cash.Proof.cLeaf ℝ qq5 qq190 (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) rfl
     have qq599 := @Cash.Proof.both ℝ _ qq128 qq239 qq571 qq521 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq597 qq598 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq600 := @Cash.Proof.cLeaf ℝ qq5 qq254 (⟨2, 0, 4⟩) (⟨0, 2, 4⟩) rfl
     have qq601 := @Cash.Proof.cLeaf ℝ qq5 qq280 (⟨19, 0, 0⟩) (⟨0, 19, 0⟩) rfl
     have qq602 := Cash.Proof.both _ _ _ _ _ _ _ qq600 qq601 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq603 := @Cash.Proof.cLeaf ℝ qq5 qq138 (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) rfl
     have qq604 := Cash.Proof.both _ _ _ _ _ _ _ qq602 (Cash.Proof.left0 _ _ _ _ _ qq603 qq451) qq451
     have qq605 := @Cash.Proof.cLeaf ℝ qq5 qq328 (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) rfl
     have qq606 := @Cash.Proof.cLeaf ℝ qq5 qq388 (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) rfl
     have qq607 := Cash.Proof.both _ _ _ _ _ _ _ qq605 qq606 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq608 := @Cash.Proof.cLeaf ℝ qq5 qq331 (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) rfl
     have qq609 := @Cash.Proof.aLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1050803, 416664⟩) (⟨1, 0, 4⟩) (⟨0, 193494, 83332⟩) rfl
     have qq610 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨0, 193494, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq611 := Cash.Proof.both _ _ _ _ _ _ _ qq607 (Cash.Proof.both _ _ _ _ _ _ _ qq608 qq609 qq610) qq610
     have qq612 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 193494, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq613 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ qq599 qq604 qq451) qq611 qq612
     have qq616 := fun (qq1 : ¬qq2 ≤ radius t k / 1000 * (s.val j / 2)) => have qq356 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq355 (@Cash.Proof.negLE ℝ _ qq2 _ qq1) :); have qq364 := (Cash.L.posScaleD _ _ _ 2
       (@Cash.Proof.hpos ℝ qq5 (⟨2000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq361 qq362 qq363) (Cash.L.negD _ _ 1 qq360 (Cash.L.packD _ _ qq356)) :); have qq367 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1999⟩) rfl)
       (Cash.Proof.mulL _ _ _ _ _ _ qq335 qq365 qq366) qq364 :); have qq378 := (fun (qq327 : Cash.L.D qq333 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq334 qq368 qq370 (Cash.Proof.left0 _ _ _ _ _ qq371 qq372) _ _ _ 5 qq342 qq373 qq367
       (Cash.L.negD _ _ _ qq376 qq327) (@Eq.refl Bool true) :); have qq379 := (@Cash.L.unpackD ℝ qq5 qq333 Cash.Proof.Kind.gt (Cash.L.refute _ _ qq378) :); have qq385 := (Cash.Proof.hmul _ _ _ _ _ qq379 (@Cash.Proof.hpos ℝ qq5
       (⟨1, 0, 4⟩) rfl) qq384 :); have qq426 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq385 qq425 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ qq382 qq383 _ _ _ _ _ (@Cash.Proof.aj ℝ _ qq382 _)
       (@Cash.Proof.aj ℝ _ qq383 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have qq439 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq326 qq426 (Cash.Proof.both _ _ _ _ _ _ _ qq437 qq432 qq438) :);
       have qq462 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq252 qq439 (Cash.Proof.both _ _ _ _ _ _ _ qq456 qq460 qq461) :);
       have qq614 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq462 qq596 qq613 :); have qq615 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq26 qq614 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
       (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)) :); (Cash.Proof.hfalse qq615 :)
     exact Classical.byContradiction qq616)
  have r0 := radius_pos t hk
  have r1 : radius t k ≤ 1 := by (set_option backward.isDefEq.respectTransparency false in
                                  let qq3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                  have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
                                  let qq5 := rexp (-5 * t)
                                  let qq6 : ℝ := Cash.Proof.pre (Nat.cast k)⁻¹ 1 Cash.Proof.eps
                                  let qq7 := Cash.Proof.pre qq5 1 qq6
                                  let qq8 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq7
                                  let qq9 := Cash.Proof.pre (Cash.L.Lg qq8) 1 Cash.Proof.eps
                                  let qq10 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq9
                                  have qq11 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have qq12 := Cash.Proof.left0 _ _ _ _ _ qq11 (@Cash.Proof.azl ℝ qq3 qq8)
                                  have qq13 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl)
                                  have qq14 := Cash.Proof.preL qq5 _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq6)
                                  have qq15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq14 rfl
                                  have qq16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq5) (@Cash.Proof.normAtom ℝ qq3 ((Nat.cast k)⁻¹)) qq15
                                  have qq17 := Eq.trans (@Cash.Rules.div_rule ℝ qq3 qq5 (Nat.cast k)) qq16
                                  have qq18 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have qq19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq3) qq18
                                  have qq20 := @Cash.Proof.ajs ℝ qq3 qq8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                  have qq22 := @Cash.Proof.cLeaf ℝ qq3 qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  let qq23 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq7
                                  have qq24 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq23 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq11 qq22
                                    (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                  have qq25 := @Cash.Proof.cLeaf ℝ qq3 qq7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have qq26 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq23 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq8 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq18 qq25
                                    (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                  have qq31 := @Cash.Proof.hpos ℝ qq3 (⟨100000000, 0, 69314718⟩) rfl
                                  have qq32 := @Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                  have qq33 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have qq34 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                  have qq35 := Cash.L.log2Upper _ _ qq32 (Cash.Proof.left1 _ _ _ _ _ qq33 qq34)
                                  have qq36 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                  have qq37 := @Cash.Proof.epsR ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                  have qq38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) qq37 rfl
                                  have qq39 := Cash.Proof.mulL _ _ _ _ _ _ qq36 qq38 (@Cash.Proof.aj ℝ _ _ _)
                                  have qq40 := Cash.L.posScaleD _ _ _ 1 qq31 qq39 (Cash.L.packD _ _ qq35)
                                  have qq41 := @Cash.L.unpackD ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                    ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq40
                                  have qq42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨11090355040, 0, 0⟩) (⟨11090355040, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                  have qq43 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨11090355040, 0, 0⟩) (⟨0, 16000000000, 0⟩) qq37 rfl
                                  have qq44 := Cash.Proof.mulL _ _ _ _ _ _ qq42 qq43 (@Cash.Proof.aj ℝ _ _ _)
                                  have qq45 := Cash.Proof.hmul _ _ _ _ _ qq41 (@Cash.Proof.hpos ℝ qq3 (⟨11090355040, 0, 0⟩) rfl) qq44
                                  let qq47 := Cash.Proof.pre (log (Nat.cast k)) 1 Cash.Proof.eps
                                  let qq48 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq47
                                  have qq49 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Nat.cast k)) (@Cash.Proof.normAtom ℝ qq3 (log (Nat.cast k)))
                                  let qq50 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
                                  let qq51 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq50
                                  have qq52 := Cash.Proof.left0 _ _ _ _ _ qq11 (@Cash.Proof.azl ℝ qq3 qq51)
                                  have qq53 := @Cash.Proof.cLeaf ℝ qq3 qq50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have qq54 := Cash.Proof.both _ _ _ _ _ _ _ qq18 qq53 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                  have qq55 := @Cash.Proof.cLeaf ℝ qq3 qq50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have qq56 := Cash.Proof.both _ _ _ _ _ _ _ qq11 qq55 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                  have qq57 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                  have qq58 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ qq3) (@Cash.Proof.normOne ℝ qq3) qq57
                                  have qq59 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ qq58 qq18
                                  have qq60 := @Cash.Proof.ajs ℝ qq3 qq51 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                  have qq61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Nat.cast k)) qq59 qq60
                                  have qq62 := @Cash.Proof.sendGap ℝ qq3 ℕ (Cash.embeddingNat ℝ) 0 k rfl hk
                                  have qq63 := Cash.L.packD _ _ (Cash.Proof.certify _ _ _ _ qq61 qq62)
                                  have qq64 := Cash.L.negD _ _ 6 qq54 (Cash.L.negD _ _ 5 qq56 qq63)
                                  have qq66 := fun (qq46 : Cash.L.D qq48 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq49 (@Cash.L.linkOne ℝ qq3 Cash.L.Rules.realLaw) qq52 (@Cash.Proof.azr ℝ qq3 qq48) _ 1 5 _
                                    (@Cash.L.topD ℝ qq3 qq51) qq13 qq64 qq46 rfl
                                  have qq67 := @Cash.L.unpackD ℝ qq3 qq48 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq66)
                                  let qq69 := Cash.Proof.pre (log (Nat.cast k)⁻¹) 1 Cash.Proof.eps
                                  let qq70 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq69
                                  let qq71 := Cash.Proof.node qq10 qq70
                                  let qq72 := log qq5
                                  let qq73 := Cash.Proof.pre qq72 1 Cash.Proof.eps
                                  let qq74 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq73
                                  let qq75 := Cash.Proof.node qq71 qq74
                                  have qq76 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq5) (@Cash.Proof.normAtom ℝ qq3 qq72)
                                  have qq77 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ _ _ qq51 _ (@Cash.Proof.normAtom ℝ qq3 (Nat.cast k)) (@Cash.Proof.normAtom ℝ qq3 (Nat.cast k)) (@Cash.Proof.normAtom ℝ qq3 ((Nat.cast k)⁻¹)))
                                    (@Cash.Proof.normAtom ℝ qq3 (log (Nat.cast k)⁻¹))
                                  let qq78 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq73
                                  let qq79 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq69
                                  have qq80 := @Cash.Proof.cLeaf ℝ qq3 qq69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have qq81 := Cash.Proof.left1 _ _ _ _ _ qq80 (@Cash.Proof.azr ℝ qq3 qq10)
                                  have qq82 := @Cash.Proof.cLeaf ℝ qq3 qq73 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have qq83 := @Cash.Proof.both ℝ _ qq71 qq74 qq79 qq78 qq10 Cash.Proof.z qq10 qq81 qq82 (@Cash.Proof.azr ℝ qq3 qq10)
                                  have qq84 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq76 qq77 (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq8) qq15 (@Cash.Proof.ajs ℝ qq3 qq78 qq79) qq83
                                  have qq86 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq5 _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                    (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-5 * t)))
                                  have qq88 := And.right (@Cash.Rules.inv_rule ℝ qq3 (Nat.cast k))
                                  have qq94 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Nat.cast k)) qq55
                                  have qq95 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq50)
                                  have qq96 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq3) qq94 qq95
                                  have qq100 := fun (qq98 : Cash.L.D qq51 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq49 (@Cash.L.linkOne ℝ qq3 Cash.L.Rules.realLaw) qq52 (@Cash.Proof.azr ℝ qq3 qq48) _ 1 5 _ qq98 qq13 qq64
                                    (@Cash.L.topD ℝ qq3 qq48) rfl
                                  have qq102 := fun (qq93 : @LE.le ℝ _ (Nat.cast k) 0) => have qq97 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq96 qq93 :); have qq101 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ qq97)
                                    (Cash.L.negD _ _ _ qq55 (Cash.L.refute _ _ qq100)) :); (Cash.L.botD _ qq101 :)
                                  have qq103 := fun (qq87 : Cash.L.D (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 : Cash.Proof.Q } qq6) (nat_lit 6)) => have qq92 := (fun (qq89 : @LT.lt ℝ _ 0 ((Nat.cast k)⁻¹)) =>
                                    have qq90 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 ((Nat.cast k)⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                    (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) qq89 :); have qq91 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ qq90) qq87 :); (Cash.L.botD _ qq91 :) :);
                                    (Or.elim (And.left (And.right qq88)) qq92 qq102 :)
                                  have qq105 := fun (qq85 : Cash.L.D qq8 6) => Cash.L.Product.conflict _ _ _ qq15 1 _ _ (Cash.L.packD _ _ qq86) (Cash.L.refute _ _ qq103) qq85 rfl
                                  have qq106 := @Cash.L.weaken ℝ _ qq8 1 3 rfl (Cash.L.refute _ _ qq105)
                                  have qq107 := fun (qq68 : Cash.L.D qq75 3) => Cash.L.orClash _ _ _ _ qq84 qq106 qq68
                                  have qq108 := @Cash.L.unpackD ℝ qq3 qq75 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq107)
                                  have qq109 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq73) rfl
                                  have qq110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq9) (@Eq.refl Bool true)
                                  have qq111 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq69) rfl
                                  let qq112 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq9
                                  have qq113 := Cash.Proof.mulL _ _ _ _ _ _ qq110 qq111 (@Cash.Proof.aj ℝ qq3 qq112 qq79)
                                  let qq114 := Cash.Proof.node qq112 qq79
                                  have qq115 := Cash.Proof.mulL _ _ _ _ _ _ qq113 qq109 (@Cash.Proof.aj ℝ qq3 qq114 qq78)
                                  have qq116 := Cash.Proof.hadd _ _ _ _ _ qq67 (Cash.Proof.heqMul _ _ _ qq108 qq115) (@Cash.Proof.right1 ℝ _ qq114 qq78 qq48 _ _ (@Cash.Proof.aj ℝ _ qq48 qq78) (@Cash.Proof.aj ℝ _ qq114 _))
                                  have qq117 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq45 qq116 (@Cash.Proof.both ℝ _ _ _ qq114 _ _ _ _ (@Cash.Proof.aj ℝ _ _ qq114) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                  have qq118 := @Cash.Proof.hpos ℝ qq3 (⟨50000000, 0, 34657358⟩) rfl
                                  have qq119 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                  have qq120 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                  have qq121 := Cash.L.log2Lower _ _ qq32 (Cash.Proof.left0 _ _ _ _ _ qq119 qq120)
                                  have qq122 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have qq123 := Cash.Proof.both _ _ _ _ _ _ _ qq119 qq122 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                  have qq124 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                  have qq125 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) qq37 rfl
                                  have qq126 := Cash.Proof.mulL _ _ _ _ _ _ qq124 qq125 (@Cash.Proof.aj ℝ _ _ _)
                                  have qq127 := Cash.L.posScaleD _ _ _ 2 qq118 qq126 (Cash.L.negD _ _ 1 qq123 (Cash.L.packD _ _ qq121))
                                  have qq128 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                  have qq129 := Cash.Proof.both _ _ _ _ _ _ _ qq18 qq128 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                  have qq130 := @Cash.L.unpackD ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                    ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq129 qq127)
                                  have qq131 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨11090354880, 0, 0⟩) (⟨0, 11090354880, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                  have qq132 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨11090354880, 0, 0⟩) (⟨16000000000, 0, 0⟩) qq37 rfl
                                  have qq133 := Cash.Proof.mulL _ _ _ _ _ _ qq131 qq132 (@Cash.Proof.aj ℝ _ _ _)
                                  have qq134 := Cash.Proof.hmul _ _ _ _ _ qq130 (@Cash.Proof.hpos ℝ qq3 (⟨11090354880, 0, 0⟩) rfl) qq133
                                  have qq135 := And.right (And.right (Cash.L.Rules.inv (Nat.cast k)))
                                  have qq136 := @Cash.Proof.cLeaf ℝ qq3 qq69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have qq137 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 (log (Nat.cast k)⁻¹)) qq136
                                  have qq138 := @Cash.Proof.cLeaf ℝ qq3 qq47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have qq139 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 (log (Nat.cast k))) qq138
                                  have qq140 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq47) qq70
                                  have qq141 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq139 qq137 qq140) qq135
                                  have qq142 := @Cash.Proof.cLeaf ℝ qq3 qq47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have qq143 := Cash.Proof.both _ _ _ _ _ _ _ qq80 qq142 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                  have qq144 := @Cash.L.unpackD ℝ qq3 (Cash.Proof.node qq79 qq48) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 qq143 (Cash.L.packD _ _ qq141))
                                  have qq145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq69) rfl
                                  have qq146 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq47) rfl
                                  have qq147 := Cash.Proof.mulL _ _ _ _ _ _ qq145 qq146 (@Cash.Proof.aj ℝ _ qq70 _)
                                  let qq148 := Cash.Proof.pre t 1 Cash.Proof.eps
                                  have qq149 := @Cash.Proof.cLeaf ℝ qq3 qq148 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                                  have qq150 := Cash.Proof.both _ _ _ _ _ _ _ qq18 qq149 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                  have qq151 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                  have qq152 := @Cash.Proof.cLeaf ℝ qq3 qq148 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have qq153 := Cash.Proof.both _ _ _ _ _ _ _ qq151 qq152 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                  have qq154 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                  have qq155 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq3 32) qq154
                                  have qq156 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq148) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                  have qq157 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 t) qq155 qq156
                                  have qq158 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq157 ht
                                  have qq159 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                  have qq160 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ qq3 qq148) rfl
                                  have qq161 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 31⟩ qq148)
                                  have qq162 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq159 qq160 qq161) (Cash.L.negD _ _ 5 qq153 (Cash.L.packD _ _ qq158))
                                  have qq163 := @Cash.L.unpackD ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ qq148)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ qq150 qq162)
                                  have qq164 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨160, 0, 0⟩) (⟨0, 160, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                  have qq165 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨160, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq148) rfl
                                  have qq166 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 160, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨5, 0, 0⟩ qq148)
                                  have qq167 := Cash.Proof.hmul _ _ _ _ _ qq163 (@Cash.Proof.hpos ℝ qq3 (⟨160, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq164 qq165 qq166)
                                  have qq168 := @Cash.Proof.cLeaf ℝ qq3 qq148 (⟨0, 5, 0⟩) (⟨5, 0, 0⟩) rfl
                                  have qq169 := Cash.Proof.both _ _ _ _ _ _ _ qq168 qq82 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                  have qq170 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
                                  have qq171 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq3 5) qq170
                                  have qq172 := Cash.Proof.mLeaf _ _ _ (⟨0, 5, 0⟩) (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq148) rfl
                                  have qq173 := Cash.Proof.normMul _ _ _ _ _ qq171 (@Cash.Proof.normAtom ℝ qq3 t) qq172
                                  have qq174 := @Cash.Proof.cLeaf ℝ qq3 qq73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have qq175 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq72) qq174
                                  let qq176 := Cash.Proof.leaf ⟨0, 5, 0⟩ qq148
                                  let qq177 := Cash.Proof.node qq176 qq74
                                  have qq178 := @Cash.Proof.normSub ℝ _ (-5 * t) qq72 qq176 qq74 qq177 qq173 qq175 (@Cash.Proof.aj ℝ qq3 qq176 qq74)
                                  have qq179 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq178 (And.right (Cash.L.Rules.exp (-5 * t)))
                                  have qq180 := @Cash.L.negD ℝ _ qq177 (Cash.Proof.node (Cash.Proof.leaf ⟨5, 0, 0⟩ qq148) qq78) 4 qq169 (Cash.L.packD _ _ qq179)
                                  have qq181 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq148) rfl
                                  have qq182 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ qq3 qq73) rfl
                                  have qq183 := Cash.Proof.mulL _ _ _ _ _ _ qq181 qq182 (@Cash.Proof.aj ℝ _ _ _)
                                  have qq184 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 4⟩) rfl) qq183 qq180
                                  have qq185 := @Cash.L.unpackD ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq148) (Cash.Proof.leaf ⟨1, 0, 4⟩ qq73)) Cash.Proof.Kind.eq qq184
                                  have qq186 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) (⟨0, 5, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq148) rfl
                                  have qq187 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 4⟩) (⟨0, 5, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq73) rfl
                                  have qq188 := Cash.Proof.mulL _ _ _ _ _ _ qq186 qq187 (@Cash.Proof.aj ℝ qq3 qq176 qq74)
                                  have qq189 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq167 (Cash.Proof.heqMul _ _ _ qq185 qq188) (@Cash.Proof.left1 ℝ _ _ _ qq177 qq74 _ (@Cash.Proof.right0 ℝ _ qq176 qq74 _ _ qq74
                                    (@Cash.Proof.cLeaf ℝ _ qq148 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ qq74)) (@Cash.Proof.aj ℝ _ _ qq74))
                                  have qq190 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ qq144 qq147) qq189 (@Cash.Proof.both ℝ _ qq70 _ _ qq74 _ _ _ (@Cash.Proof.ajs ℝ _ qq70 _) (@Cash.Proof.aj ℝ _ _ qq74)
                                    (@Cash.Proof.aj ℝ _ _ _))
                                  have qq191 := @Cash.Proof.aLeaf ℝ qq3 Cash.Proof.eps (⟨0, 11090354880, 0⟩) (⟨0, 160, 0⟩) (⟨0, 11090355040, 0⟩) rfl
                                  have qq192 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 11090355040, 0⟩ Cash.Proof.eps) qq70
                                  let qq193 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 11090355040, 0⟩ Cash.Proof.eps) qq70
                                  have qq194 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 160, 0⟩ Cash.Proof.eps) qq70 (Cash.Proof.leaf ⟨0, 11090354880, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                    ⟨0, 11090355040, 0⟩ Cash.Proof.eps) qq193 qq191 qq192
                                  let qq195 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq47) qq74
                                  have qq196 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨16000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq195
                                  have qq197 := @Cash.Proof.aj ℝ qq3 qq193 (Cash.Proof.node (Cash.Proof.leaf ⟨16000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq195)
                                  have qq198 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq134 qq190 (Cash.Proof.both _ _ _ _ _ _ _ qq194 qq196 qq197)
                                  have qq199 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨11090355040, 0, 0⟩) (⟨0, 11090355040, 0⟩) rfl
                                  have qq200 := @Cash.Proof.left1 ℝ _ qq112 qq79 qq70 Cash.Proof.z qq112 qq136 (@Cash.Proof.azr ℝ qq3 qq112)
                                  have qq201 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨11090355040, 0, 0⟩ Cash.Proof.eps) qq114 (Cash.Proof.leaf ⟨0, 11090355040, 0⟩ Cash.Proof.eps) qq70 Cash.Proof.z qq112 qq112 qq199 qq200
                                    (@Cash.Proof.azl ℝ qq3 qq112)
                                  have qq202 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 16000000000, 0⟩) (⟨16000000000, 0, 0⟩) rfl
                                  have qq203 := Cash.Proof.both _ _ _ _ _ _ _ qq202 (@Cash.Proof.both ℝ _ qq48 qq78 _ qq74 _ _ _ qq138 qq174 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                  have qq204 := Cash.Proof.both _ _ _ _ _ _ _ qq201 qq203 (@Cash.Proof.azr ℝ qq3 qq112)
                                  have qq205 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq117 qq198 qq204
                                  have qq206 := @Cash.Proof.cLeaf ℝ qq3 qq9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have qq208 := fun (qq1 : ¬radius t k ≤ 1) => have qq21 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq17 qq19 qq20) (Cash.Proof.negLE _ _ _ qq1) :);
                                    have qq27 := (Cash.L.negD _ _ 2 qq26 (Cash.L.negD _ _ 1 qq24 (Cash.L.packD _ _ qq21)) :); have qq29 := (fun (qq2 : Cash.L.D qq10 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                    (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq8) (@Cash.L.linkOne ℝ qq3 Cash.L.Rules.realLaw) qq12 (@Cash.Proof.azr ℝ qq3 qq10) _ 1 1 _ (@Cash.L.topD ℝ qq3 qq8) qq13 qq27 qq2 rfl :);
                                    have qq30 := (@Cash.L.unpackD ℝ qq3 qq10 Cash.Proof.Kind.gt (Cash.L.refute _ _ qq29) :); have qq207 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq30 qq205 qq206 :); (Cash.Proof.hfalse qq207 :)
                                  exact Classical.byContradiction qq208)
  have hq' : s.val j / 2 ≤ q/r := by (set_option backward.isDefEq.respectTransparency false in
                                      let qq2 := s.val j
                                      have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      let qq4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                      have qq5 := @Cash.Proof.certify _ qq4 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ qq2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                        (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) hs
                                      let qq6 := Cash.Proof.pre (radius t k) 1 Cash.Proof.eps
                                      have qq7 := @Cash.Proof.cLeaf ℝ qq4 qq6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have qq8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 (radius t k)) qq7
                                      have qq9 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq6)
                                      have qq10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq4) qq8 qq9
                                      have qq11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq10 r1
                                      let qq12 := Cash.Proof.pre qq2 1 Cash.Proof.eps
                                      have qq13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq12) rfl
                                      have qq14 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq6)
                                      have qq15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq14 rfl
                                      let qq16 := Cash.Proof.pre qq2 1 qq6
                                      have qq17 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq12) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq16)
                                      have qq18 := Cash.Proof.hmul _ _ _ _ _ qq5 qq11 (Cash.Proof.mulR _ _ _ _ _ _ qq13 qq15 qq17)
                                      let qq19 := rexp (-precision t k)
                                      let qq20 := q / r - qq2
                                      let qq21 := Cash.Proof.pre |qq20| 1 Cash.Proof.eps
                                      have qq22 := @Cash.Proof.cLeaf ℝ qq4 qq21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have qq23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 (|qq20|)) qq22
                                      let qq24 := Cash.Proof.pre qq19 1 Cash.Proof.eps
                                      let qq25 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq24
                                      have qq26 := @Cash.Proof.aj ℝ qq4 qq25 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq21)
                                      have qq27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq19) qq23 qq26
                                      have qq28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq27 g
                                      have qq29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2000, 0, 0⟩) (⟨2000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq24) (@Eq.refl Bool true)
                                      have qq30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2000, 0, 0⟩) (⟨0, 2000, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq21) (@Eq.refl Bool true)
                                      have qq31 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨2000, 0, 0⟩ qq24) (Cash.Proof.leaf ⟨0, 2000, 0⟩ qq21)
                                      have qq32 := Cash.Proof.hmul _ _ _ _ _ qq28 (@Cash.Proof.hpos ℝ qq4 (⟨2000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq29 qq30 qq31)
                                      have qq33 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                                      have qq34 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                      have qq35 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ qq4 1000) qq34
                                      have qq36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsR ℝ qq4 qq6) rfl
                                      have qq37 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (radius t k)) qq35 qq36
                                      have qq38 := Eq.trans (@Cash.Rules.div_rule ℝ qq4 (radius t k) 1000) qq37
                                      have qq39 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                      have qq40 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ qq4 2) qq39
                                      have qq41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq12) rfl
                                      have qq42 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) qq40 qq41
                                      have qq43 := Cash.Proof.preR qq2 _ _ _ 1 (@Cash.Proof.epsR ℝ qq4 qq6)
                                      have qq44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1999⟩) qq43 rfl
                                      let qq45 := Cash.Proof.leaf ⟨1, 0, 1999⟩ qq16
                                      have qq46 := @Cash.Proof.normMul ℝ _ (radius t k / 1000) (qq2 / 2) (Cash.Proof.leaf ⟨1, 0, 999⟩ qq6) (Cash.Proof.leaf ⟨1, 0, 1⟩ qq12) qq45 qq38 (Eq.trans (@Cash.Rules.div_rule ℝ qq4 qq2 2) qq42) qq44
                                      have qq47 := @Cash.Proof.cLeaf ℝ qq4 qq24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      let qq48 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq24
                                      have qq49 := @Cash.Proof.normNeg ℝ _ qq19 qq25 qq48 (@Cash.Proof.normAtom ℝ qq4 qq19) qq47
                                      have qq50 := Cash.Proof.normSub _ _ _ _ _ qq46 qq49 (@Cash.Proof.ajs ℝ qq4 qq45 qq48)
                                      have qq51 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq50 e
                                      have qq52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2000, 0, 0⟩) (⟨0, 2000, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq24) rfl
                                      have qq53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1999⟩) (⟨2000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq16) (@Eq.refl Bool true)
                                      have qq54 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 2000, 0⟩ qq24) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq16)
                                      have qq55 := Cash.Proof.hmul _ _ _ _ _ qq51 (@Cash.Proof.hpos ℝ qq4 (⟨2000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq52 qq53 qq54)
                                      have qq56 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq32 qq55 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq24 _ _
                                        (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                      have qq57 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre r⁻¹ 1 Cash.Proof.eps)
                                      have qq58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q _ _ _ 1 qq57) rfl
                                      have qq59 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 q) (@Cash.Proof.normAtom ℝ qq4 (r⁻¹)) qq58
                                      have qq60 := @Cash.Proof.cLeaf ℝ qq4 qq12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have qq61 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) qq60
                                      let qq62 := Cash.Proof.pre q 1 (Cash.Proof.pre r⁻¹ 1 Cash.Proof.eps)
                                      have qq63 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq62) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12)
                                      have qq64 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq4 q r) qq59) qq61 qq63
                                      have qq65 := @Cash.Proof.cLeaf ℝ qq4 qq62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have qq66 := @Cash.Proof.cLeaf ℝ qq4 qq12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have qq67 := Cash.Proof.both _ _ _ _ _ _ _ qq65 qq66 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                      have qq68 := @Cash.Proof.cLeaf ℝ qq4 qq62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have qq69 := Cash.Proof.both _ _ _ _ _ _ _ qq68 qq60 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                      have qq70 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ qq64 qq67) qq69
                                      have qq71 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (|qq20|)) qq70 (@Cash.Proof.aj ℝ _ _ _)
                                      have qq72 := And.right (And.right (@Cash.Rules.abs_rule ℝ qq4 qq20))
                                      have qq73 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq71 (And.left qq72)
                                      have qq74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2000, 0, 0⟩) (⟨2000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq21) rfl
                                      have qq75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2000, 0, 0⟩) (⟨2000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq62) rfl
                                      have qq76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2000, 0, 0⟩) (⟨0, 2000, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq12) rfl
                                      have qq77 := Cash.Proof.mulL _ _ _ _ _ _ qq75 qq76 (@Cash.Proof.aj ℝ _ _ _)
                                      let qq78 := Cash.Proof.leaf ⟨2000, 0, 0⟩ qq21
                                      have qq79 := @Cash.Proof.aj ℝ qq4 qq78 (Cash.Proof.node (Cash.Proof.leaf ⟨2000, 0, 0⟩ qq62) (Cash.Proof.leaf ⟨0, 2000, 0⟩ qq12))
                                      have qq80 := Cash.Proof.hmul _ _ _ _ _ qq73 (@Cash.Proof.hpos ℝ qq4 (⟨2000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq74 qq77 qq79)
                                      have qq82 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3998, 0, 0⟩) (⟨0, 3998, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq62) rfl
                                      have qq83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨3998, 0, 0⟩) (⟨1999, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq12) rfl
                                      have qq84 := Cash.Proof.mulL _ _ _ _ _ _ qq82 qq83 (@Cash.Proof.aj ℝ _ _ _)
                                      have qq86 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                      have qq87 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q 1 Cash.Proof.eps))
                                      have qq88 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 q) qq86 qq87
                                      have qq89 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq88 hq
                                      have qq91 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                      have qq92 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r⁻¹ 1 Cash.Proof.eps))
                                      have qq93 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (r⁻¹)) qq91 qq92
                                      have qq95 := fun (qq90 : 0 < r⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq93 qq90
                                      let qq97 := Cash.Proof.pre r 1 Cash.Proof.eps
                                      have qq98 := @Cash.Proof.cLeaf ℝ qq4 qq97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have qq99 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 r) qq98
                                      have qq100 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq97)
                                      have qq101 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq4) qq99 qq100
                                      have qq103 := fun (qq96 : r ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq101 qq96
                                      have qq104 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq4 r))
                                      have qq106 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq97)
                                      have qq107 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 r) qq86 qq106
                                      have qq108 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq107 hr
                                      have qq109 := @Cash.Proof.cLeaf ℝ qq4 qq97 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have qq111 := fun (qq105 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ qq97)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq105 qq108 qq109)
                                      have qq112 := Or.resolve_right (Or.imp qq95 qq103 (And.left qq104)) qq111
                                      have qq113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1998, 0, 0⟩) (⟨1998, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq62) rfl
                                      have qq114 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq89 qq112 qq58) (@Cash.Proof.hpos ℝ qq4 (⟨1998, 0, 0⟩) rfl) qq113
                                      have qq115 := @Cash.Proof.aLeaf ℝ qq4 qq62 (⟨0, 3998, 0⟩) (⟨1998, 0, 0⟩) (⟨0, 2000, 0⟩) rfl
                                      have qq116 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 2000, 0⟩ qq62) (Cash.Proof.leaf ⟨1999, 0, 0⟩ qq12)
                                      have qq118 := @Cash.Proof.cLeaf ℝ qq4 qq62 (⟨2000, 0, 0⟩) (⟨0, 2000, 0⟩) rfl
                                      have qq119 := @Cash.Proof.aLeaf ℝ qq4 qq12 (⟨0, 2000, 0⟩) (⟨1999, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have qq120 := Cash.Proof.both _ _ _ _ _ _ _ qq118 qq119 (@Cash.Proof.azl ℝ _ _)
                                      have qq121 := @Cash.Proof.aj ℝ qq4 qq78 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12)
                                      have qq125 := fun (qq1 : ¬qq2 / 2 ≤ q / r) => have qq81 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq4 qq2 2) qq42)
                                        (@Cash.Proof.normNeg ℝ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq4 q r) qq59) qq65) (@Cash.Proof.ajs ℝ _ _ _)) (Cash.Proof.negLE _ _ _ qq1) :); have qq85 := (Cash.Proof.hmul _ _ _ _ _ qq81
                                        (@Cash.Proof.hpos ℝ qq4 (⟨3998, 0, 0⟩) rfl) qq84 :); have qq117 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq85 qq114 (Cash.Proof.left0 _ _ _ _ _ qq115 qq116) :);
                                        have qq122 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq80 qq117 (Cash.Proof.left1 _ _ _ _ _ qq120 qq121) :);
                                        have qq123 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq56 qq122 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ qq78 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq21 _ _
                                        (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have qq124 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq18 qq123 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                        (@Cash.Proof.cLeaf ℝ _ qq16 _ _ (@Eq.refl Bool true)) qq60 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) :); (Cash.Proof.hfalse qq124 :)
                                      exact Classical.byContradiction qq125)
  have b : |log (q/r) - log (s.val j)| ≤ radius t k / 1000 :=
    log_bound (div_pos hq hr) hs (by (set_option backward.isDefEq.respectTransparency false in
                                      have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                                      have qq3 := @Cash.Rules.abs_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (q / r - s.val j)
                                      have qq8 := fun (qq1 : ¬q / r - s.val j ≤ radius t k / 1000 * s.val j) => have qq4 : (0 : ℝ) ≤ (|q / r - s.val j|) := ((And.left qq3) :);
                                        have qq5 : ((q / r - s.val j) : ℝ) ≤ (|q / r - s.val j|) := ((And.left (And.right qq3)) :); have qq6 : ((radius t k / 1000 * s.val j) : ℝ) < (q / r - s.val j) := ((not_le.mp qq1) :);
                                        (lt_irrefl _ (by linear_combination qq4 + 2 * g + qq5 + 2 * e + qq6 : (0 : ℝ) < 0) :)
                                      exact Classical.byContradiction qq8)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                 have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                                                                                 have qq4 := @Cash.Rules.abs_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (q / r - s.val j)
                                                                                 have qq7 := fun (qq1 : ¬s.val j - q / r ≤ radius t k / 1000 * (q / r)) =>
                                                                                   have qq3 : ((radius t k / 1000 * (q / r)) : ℝ) < (s.val j - q / r) := ((not_le.mp qq1) :);
                                                                                   have qq5 : ((-(q / r - s.val j)) : ℝ) ≤ (|q / r - s.val j|) := ((And.left (And.right (And.right qq4))) :);
                                                                                   (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (sub_pos.mpr r0))
                                                                                                      (sub_nonneg.mpr hq')) + 1000 * qq3 + 1000 * g + 1000 * e + 1000 * qq5 : (0 : ℝ) < 0) :)
                                                                                 exact Classical.byContradiction qq7))
  rw [log_div hq.ne' hr.ne'] at b
  have e' : 1.002 * radius t k ≤ radius t (m.n j) := by
    (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
     let qq3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let qq4 := rexp (-5 * t)
     have qq5 := @Cash.Proof.normNeg _ qq3 _ _ _ (@Cash.Proof.normZero ℝ qq3) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     let qq6 := Cash.Proof.pre qq4 (nat_lit 1) Cash.Proof.eps
     let qq7 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq6
     have qq8 := @Cash.Proof.normSub _ qq3 _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq4) qq5 (@Cash.Proof.azr ℝ qq3 qq7)
     have qq9 := @Cash.Proof.certify _ qq3 Cash.Proof.Kind.gt _ _ _ qq8 (exp_pos (-5 * t))
     let qq11 : ℝ := Nat.cast (m.n j)
     let qq12 := qq11⁻¹
     have qq14 := fun (qq10 : 0 < qq12) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq12 _ _ _ _ (@Cash.Proof.normAtom ℝ _ qq12) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq3)
       (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) qq10
     let qq16 := Cash.Proof.pre qq11 (nat_lit 1) Cash.Proof.eps
     have qq17 := @Cash.Proof.cLeaf ℝ qq3 qq16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq18 := @Cash.Proof.normNeg _ qq3 _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq11) qq17
     let qq19 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq16
     have qq20 := @Cash.Proof.normSub _ qq3 _ _ _ _ _ (@Cash.Proof.normZero ℝ qq3) qq18 (@Cash.Proof.azl ℝ qq3 qq19)
     have qq22 := fun (qq15 : qq11 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq20 qq15
     have qq23 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq3 qq11))
     have qq25 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have qq26 := @Cash.Proof.normAdd _ qq3 _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ qq3) (@Cash.Proof.normOne ℝ qq3) qq25
     have qq27 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq28 := @Cash.Proof.normNeg _ qq3 (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ qq26 qq27
     have qq29 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq16) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have qq30 := @Cash.Proof.normSub _ qq3 _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq11) qq28 qq29
     have qq31 := @Cash.Proof.sendGap ℝ qq3 ℕ (Cash.embeddingNat ℝ) 0 (m.n j) rfl hj
     have qq32 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.certify _ qq3 _ _ _ _ qq30 qq31) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ qq27 (@Cash.Proof.azl ℝ _ _))
     have qq33 := @Cash.Proof.cLeaf ℝ qq3 qq16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq35 := fun (qq24 : Cash.Proof.Holds Cash.Proof.Kind.ge qq19) => have qq34 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq24 qq32 qq33 :); (Cash.Proof.hfalse qq34 :)
     have qq36 := Or.resolve_right (Or.imp qq14 qq22 (And.left qq23)) qq35
     let qq37 := Cash.Proof.pre qq12 (nat_lit 1) Cash.Proof.eps
     have qq38 := @Cash.Proof.preL _ qq3 qq4 _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq37)
     have qq39 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq38 rfl
     have qq40 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have qq41 := @Cash.Rules.div_rule ℝ qq3 (Nat.cast 99) (10 ^ 2)
     have qq42 := @Cash.Proof.normPowOne _ qq3 _ _ (@Cash.Proof.normNat ℝ qq3 10)
     have qq43 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq44 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq45 := @Cash.Proof.invConst _ qq3 _ _ _ (@Cash.Proof.powDouble _ qq3 _ _ _ _ qq42 qq43) qq44
     have qq46 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨99, 0, 0⟩) (⟨1, 0, 99⟩) (⟨99, 0, 99⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq47 := @Cash.Proof.normMul _ qq3 _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 99) qq45 qq46
     have qq48 := Eq.trans (@Cash.Rules.decimalNeg ℝ qq3 99 2) (Eq.trans qq41 qq47)
     let qq49 : ℝ := Cash.Proof.pre (Nat.cast k) (nat_lit 1) Cash.Proof.eps
     have qq50 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨99, 0, 99⟩) (⟨1, 0, 0⟩) (⟨99, 0, 99⟩) (@Cash.Proof.epsL ℝ qq3 qq49) rfl
     have qq51 := @Cash.Proof.normMul _ qq3 _ _ _ _ _ qq48 (@Cash.Proof.normAtom ℝ qq3 (Nat.cast k)) qq50
     have qq52 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨99, 0, 99⟩ qq49) qq19
     have qq53 := @Cash.Proof.normSub ℝ qq3 (0.99 * Nat.cast k) qq11 (Cash.Proof.leaf ⟨99, 0, 99⟩ qq49) qq19 (Cash.Proof.node qq19 (Cash.Proof.leaf ⟨99, 0, 99⟩ qq49)) qq51 qq18 qq52
     have qq54 := @Cash.Proof.certify _ qq3 Cash.Proof.Kind.ge _ _ _ qq53 (@shrinks k s m j)
     have qq55 := @Cash.Proof.preR _ qq3 qq11 _ _ _ 1 (@Cash.Proof.epsR ℝ qq3 qq37)
     have qq56 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL _ qq3 qq4 _ _ _ 1 qq55) (@Eq.refl Bool true)
     have qq57 := @Cash.Proof.preL _ qq3 qq12 _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq49)
     have qq58 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨99, 0, 99⟩) (⟨99, 0, 99⟩) (@Cash.Proof.preL _ qq3 qq4 _ _ _ 1 qq57) (@Eq.refl Bool true)
     let qq59 := Cash.Proof.pre qq11 (nat_lit 1) qq37
     let qq60 := Cash.Proof.pre qq4 (nat_lit 1) qq59
     let qq61 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq60
     let qq62 := Cash.Proof.pre qq4 (nat_lit 1) (Cash.Proof.pre qq12 (nat_lit 1) qq49)
     have qq63 := @Cash.Proof.ajs ℝ qq3 qq61 (Cash.Proof.leaf ⟨99, 0, 99⟩ qq62)
     have qq64 := @Cash.Proof.mulR _ qq3 _ _ _ _ _ _ qq56 qq58 qq63
     have qq65 := @Cash.Proof.hmul _ qq3 Cash.Proof.Kind.gt _ _ _ _ (@Cash.Proof.hmul _ qq3 _ _ _ _ _ qq9 qq36 qq39) qq54 qq64
     have qq66 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 98⟩) (⟨1, 0, 98⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq67 := @Cash.Proof.hmul _ qq3 _ _ _ _ _ (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 98⟩) rfl) qq66
     have qq68 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 98⟩) (⟨0, 100, 98⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq69 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 98⟩) (⟨100, 0, 98⟩) (@Cash.Proof.epsR ℝ qq3 qq16) rfl
     let qq70 := Cash.Proof.leaf { p := nat_lit 100, n := nat_lit 0, d := nat_lit 98 } qq16
     have qq71 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 100, 98⟩ Cash.Proof.eps) qq70
     have qq72 := @Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq68 qq69 qq71
     have qq73 := @Cash.Proof.hmul _ qq3 _ _ _ _ _ (@Cash.Proof.certify _ qq3 _ _ _ _ qq30 qq31) (@Cash.Proof.hpos ℝ qq3 (⟨100, 0, 98⟩) rfl) qq72
     have qq74 := @Cash.Proof.aLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 98⟩) (⟨0, 100, 98⟩) (⟨0, 1, 0⟩) rfl
     have qq75 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq70
     have qq76 := @Cash.Proof.right0 ℝ qq3 (Cash.Proof.leaf ⟨0, 100, 98⟩ Cash.Proof.eps) qq70 (Cash.Proof.leaf ⟨1, 0, 98⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
       ⟨0, 1, 0⟩ Cash.Proof.eps) qq70) qq74 qq75
     have qq77 := @Cash.Proof.hadd _ qq3 Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq67 qq73 qq76
     have qq78 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 98⟩) (⟨0, 100, 98⟩) (@Cash.Proof.epsR ℝ qq3 qq16) rfl
     have qq79 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨99, 0, 99⟩) (⟨100, 0, 98⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq49) rfl
     have qq80 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 100, 98⟩ qq16) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq49)
     have qq81 := @Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq78 qq79 qq80
     have qq82 := @Cash.Proof.hmul _ qq3 _ _ _ _ _ qq54 (@Cash.Proof.hpos ℝ qq3 (⟨100, 0, 98⟩) rfl) qq81
     have qq83 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq49)
     have qq84 := @Cash.Proof.cLeaf ℝ qq3 qq16 (⟨100, 0, 98⟩) (⟨0, 100, 98⟩) rfl
     have qq85 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have qq86 := @Cash.Proof.right0 _ qq3 _ _ _ _ _ (@Cash.Proof.left1 _ qq3 _ _ _ _ _ qq84 qq85) qq83
     have qq87 := @Cash.Proof.hadd _ qq3 Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq77 qq82 qq86
     have qq88 := @Cash.Rules.div_rule ℝ qq3 (Nat.cast 1002) (10 ^ 3)
     have qq89 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq90 := @Cash.Proof.powSucc _ qq3 _ _ _ _ _ (@Cash.Proof.powDouble _ qq3 _ _ _ _ qq42 qq43) (@Cash.Proof.normNat ℝ qq3 10) qq89
     have qq91 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq92 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1002, 0, 0⟩) (⟨1, 0, 999⟩) (⟨501, 0, 499⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq93 := @Cash.Proof.normMul _ qq3 _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 1002) (@Cash.Proof.invConst _ qq3 _ _ _ qq90 qq91) qq92
     have qq94 := Eq.trans (@Cash.Rules.decimalNeg ℝ qq3 1002 3) (Eq.trans qq88 qq93)
     let qq95 : ℝ := Cash.Proof.pre (Nat.cast k)⁻¹ (nat_lit 1) Cash.Proof.eps
     have qq96 := @Cash.Proof.preL _ qq3 qq4 _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq95)
     have qq97 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq96 rfl
     have qq98 := @Cash.Proof.normMul _ qq3 _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq4) (@Cash.Proof.normAtom ℝ qq3 ((Nat.cast k)⁻¹)) qq97
     have qq99 := Eq.trans (@Cash.Rules.div_rule ℝ qq3 qq4 (Nat.cast k)) qq98
     let qq100 := Cash.Proof.pre qq4 (nat_lit 1) qq95
     have qq101 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨501, 0, 499⟩) (⟨1, 0, 0⟩) (⟨501, 0, 499⟩) (@Cash.Proof.epsL ℝ qq3 qq100) (@Eq.refl Bool true)
     have qq102 := @Cash.Proof.normMul _ qq3 _ _ _ _ _ qq94 qq99 qq101
     have qq103 := @Cash.Proof.normMul _ qq3 _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq4) (@Cash.Proof.normAtom ℝ qq3 qq12) qq39
     have qq104 := Eq.trans (@Cash.Rules.div_rule ℝ qq3 qq4 qq11) qq103
     let qq105 := Cash.Proof.pre qq4 (nat_lit 1) qq37
     have qq106 := @Cash.Proof.cLeaf ℝ qq3 qq105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq107 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq105
     have qq108 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨501, 0, 499⟩ qq100) qq107
     have qq109 := @Cash.Proof.normSub _ qq3 _ _ _ _ _ qq102 (@Cash.Proof.normNeg _ qq3 _ _ _ qq104 qq106) qq108
     have qq111 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨501, 0, 499⟩) (⟨500, 0, 500⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq100) (@Eq.refl Bool true)
     have qq112 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 1, 0⟩) (⟨500, 0, 500⟩) (⟨0, 500, 500⟩) (@Cash.Proof.epsR ℝ qq3 qq105) (@Eq.refl Bool true)
     have qq113 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq100) (Cash.Proof.leaf ⟨0, 500, 500⟩ qq105)
     have qq114 := @Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq111 qq112 qq113
     have qq116 := @Cash.Proof.preR _ qq3 qq12 _ _ _ 1 (@Cash.Proof.epsR ℝ qq3 qq49)
     have qq117 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨0, 500, 500⟩) (⟨0, 500, 500⟩) (@Cash.Proof.preR _ qq3 qq4 _ _ _ 1 qq116) (@Eq.refl Bool true)
     have qq118 := @Cash.Proof.preL _ qq3 (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq95)
     have qq119 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR _ qq3 qq4 _ _ _ 1 qq118) (@Eq.refl Bool true)
     let qq120 := Cash.Proof.pre (Nat.cast k) (nat_lit 1) qq95
     let qq121 := Cash.Proof.pre qq4 (nat_lit 1) qq120
     let qq122 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq121
     let qq123 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 500, d := nat_lit 500 } qq62
     have qq124 := @Cash.Proof.mulR _ qq3 _ _ _ _ _ _ qq119 qq117 (@Cash.Proof.ajs ℝ qq3 qq122 qq123)
     have qq125 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq100) rfl
     have qq126 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 1, 0⟩) (⟨0, 500, 500⟩) (⟨500, 0, 500⟩) (@Cash.Proof.epsL ℝ qq3 qq105) (@Eq.refl Bool true)
     let qq127 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq100
     let qq128 := Cash.Proof.leaf { p := nat_lit 500, n := nat_lit 0, d := nat_lit 500 } qq105
     have qq129 := @Cash.Proof.mulR _ qq3 _ _ _ _ _ _ qq125 qq126 (@Cash.Proof.aj ℝ qq3 qq127 qq128)
     have qq130 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node qq123 qq127) (Cash.Proof.node qq122 qq128)
     have qq131 := @Cash.Proof.both _ qq3 _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq3 qq127 qq123) (@Cash.Proof.ajs ℝ qq3 qq128 qq122) qq130
     have qq132 := @Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq129 qq124 qq131
     have qq134 := @Cash.Proof.cLeaf ℝ qq3 qq100 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq135 := @Cash.Proof.left1 ℝ qq3 qq123 qq127 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq100) Cash.Proof.z qq123 qq134 (@Cash.Proof.azr ℝ qq3 qq123)
     have qq136 := @Cash.Proof.cLeaf ℝ qq3 qq105 (⟨500, 0, 500⟩) (⟨0, 500, 500⟩) rfl
     have qq137 := @Cash.Proof.left1 ℝ qq3 qq122 qq128 (Cash.Proof.leaf ⟨0, 500, 500⟩ qq105) Cash.Proof.z qq122 qq136 (@Cash.Proof.azr ℝ qq3 qq122)
     have qq138 := @Cash.Proof.both _ qq3 _ _ _ _ _ _ _ qq135 qq137 (@Cash.Proof.aj ℝ qq3 qq123 qq122)
     have qq142 := fun (qq140 : qq11 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq20 qq140
     have qq144 := @Cash.Proof.cLeaf ℝ qq3 qq59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq145 := @Cash.Proof.preL _ qq3 qq11 _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq37)
     have qq146 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq145 rfl
     have qq147 := @Cash.Proof.normMul ℝ qq3 qq11 qq12 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq16) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq37) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq59) (@Cash.Proof.normAtom ℝ qq3 qq11) (@Cash.Proof.normAtom ℝ qq3 qq12) qq146
     have qq148 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq59)
     have qq149 := @Cash.Proof.normSub _ qq3 _ _ _ _ _ (@Cash.Proof.normOne ℝ qq3) (@Cash.Proof.normNeg _ qq3 _ _ _ qq147 qq144) qq148
     have qq151 := fun (qq143 : qq11 * qq12 = OfNat.ofNat (nat_lit 1)) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq149 qq143
     have qq154 := fun (qq152 : Cash.Proof.Holds Cash.Proof.Kind.eq qq19) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ qq19 _ _ qq152 qq32 qq33)
     have qq155 := Or.resolve_left (Or.imp qq142 qq151 (And.right (And.right qq23))) qq154
     have qq156 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq6) (@Eq.refl Bool true)
     have qq157 := @Cash.Proof.preR ℝ qq3 qq4 qq59 Cash.Proof.eps qq59 1 (@Cash.Proof.epsR ℝ qq3 qq59)
     have qq158 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq157 (@Eq.refl Bool true)
     have qq159 := @Cash.Proof.mulL ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq59) qq7 qq7 qq61 (Cash.Proof.node qq61 qq7) qq156 qq158 (@Cash.Proof.ajs ℝ qq3 qq7 qq61)
     have qq160 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq60) (@Eq.refl Bool true)
     have qq161 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq6) (@Eq.refl Bool true)
     let qq162 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq60
     have qq163 := @Cash.Proof.aj ℝ qq3 qq162 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq6)
     have qq164 := @Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq160 qq161 qq163
     have qq165 := @Cash.Proof.heqMul _ qq3 _ _ _ (@Cash.Proof.heqMul _ qq3 _ _ _ qq155 qq159) qq164
     have qq167 := @Cash.Proof.cLeaf ℝ qq3 qq49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq168 := @Cash.Proof.normNeg _ qq3 _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Nat.cast k)) qq167
     have qq169 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq49)
     have qq170 := @Cash.Proof.normSub _ qq3 _ _ _ _ _ (@Cash.Proof.normZero ℝ qq3) qq168 qq169
     have qq172 := fun (qq166 : @Eq ℝ (Nat.cast k) 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq170 qq166
     have qq174 := @Cash.Proof.cLeaf ℝ qq3 qq120 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq175 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq118 rfl
     have qq176 := @Cash.Proof.normMul ℝ qq3 (Nat.cast k) ((Nat.cast k)⁻¹) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq49) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq95) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq120) (@Cash.Proof.normAtom ℝ qq3 (Nat.cast k))
       (@Cash.Proof.normAtom ℝ qq3 ((Nat.cast k)⁻¹)) qq175
     have qq177 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq120)
     have qq178 := @Cash.Proof.normSub _ qq3 _ _ _ _ _ (@Cash.Proof.normOne ℝ qq3) (@Cash.Proof.normNeg _ qq3 _ _ _ qq176 qq174) qq177
     have qq180 := fun (qq173 : HMul.hMul (α := ℝ) (Nat.cast k) (Nat.cast k)⁻¹ = OfNat.ofNat (nat_lit 1)) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq178 qq173
     have qq181 := And.right (@Cash.Rules.inv_rule ℝ qq3 (Nat.cast k))
     have qq182 := Or.imp qq172 qq180 (And.right (And.right (And.right qq181)))
     have qq184 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 98⟩) (⟨100, 0, 98⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq185 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq3 (⟨100, 0, 98⟩) rfl) qq184
     have qq186 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨100, 0, 98⟩) (⟨0, 100, 98⟩) rfl
     have qq187 := Cash.Proof.right0 _ _ _ _ _ qq186 (@Cash.Proof.azl ℝ qq3 qq70)
     have qq188 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq185 qq73 qq187
     have qq189 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq49)
     have qq190 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq188 qq82 (Cash.Proof.right0 _ _ _ _ _ qq84 qq189)
     have qq191 := @Cash.Proof.cLeaf ℝ qq3 qq49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq193 := fun (qq183 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ qq49)) => have qq192 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq183 qq190 qq191 :); (Cash.Proof.hfalse qq192 :)
     have qq194 := @Cash.Proof.preR ℝ qq3 qq4 qq120 Cash.Proof.eps qq120 1 (@Cash.Proof.epsR ℝ qq3 qq120)
     have qq195 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq194 (@Eq.refl Bool true)
     let qq196 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq121
     have qq197 := @Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq156 qq195 (@Cash.Proof.ajs ℝ qq3 qq7 qq196)
     have qq198 := @Cash.Proof.heqMul _ qq3 _ _ _ (Or.resolve_left qq182 qq193) qq197
     have qq199 := @Cash.Proof.cLeaf ℝ qq3 qq6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let qq200 := Cash.Proof.node qq162 qq196
     have qq201 := @Cash.Proof.both _ qq3 _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq3 qq162 qq196) qq199 (@Cash.Proof.azr ℝ qq3 qq200)
     have qq202 := @Cash.Proof.hadd _ qq3 _ _ _ _ _ qq165 qq198 qq201
     have qq203 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq105) rfl
     have qq204 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL _ qq3 qq4 _ _ _ 1 qq57) rfl
     have qq205 := @Cash.Proof.ajs ℝ qq3 qq107 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq62)
     have qq206 := @Cash.Proof.mulR _ qq3 _ _ _ _ _ _ qq203 qq204 qq205
     have qq207 := @Cash.Proof.hmul _ qq3 Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hmul _ qq3 _ _ _ _ _ qq9 qq36 qq39) qq87 qq206
     have qq208 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨401, 0, 50099⟩) (⟨401, 0, 50099⟩) (@Cash.Proof.epsR ℝ qq3 qq62) (@Eq.refl Bool true)
     have qq209 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 1, 0⟩) (⟨401, 0, 50099⟩) (⟨0, 401, 50099⟩) (@Cash.Proof.epsR ℝ qq3 qq105) rfl
     let qq210 := Cash.Proof.leaf { p := nat_lit 401, n := nat_lit 0, d := nat_lit 50099 } qq62
     have qq211 := @Cash.Proof.aj ℝ qq3 qq210 (Cash.Proof.leaf ⟨0, 401, 50099⟩ qq105)
     have qq212 := @Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq208 qq209 qq211
     have qq213 := @Cash.Proof.hmul _ qq3 Cash.Proof.Kind.gt _ _ _ _ qq207 (@Cash.Proof.hpos ℝ qq3 (⟨401, 0, 50099⟩) rfl) qq212
     have qq214 := @Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨401, 0, 50099⟩) (⟨401, 0, 50099⟩) (@Cash.Proof.epsR ℝ qq3 qq105) rfl
     have qq215 := @Cash.Proof.hmul ℝ qq3 Cash.Proof.Kind.gt Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ qq105) (Cash.Proof.leaf ⟨401, 0, 50099⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨401, 0, 50099⟩ qq105)
       (@Cash.Proof.hmul _ qq3 _ _ _ _ _ qq9 qq36 qq39) (@Cash.Proof.hpos ℝ qq3 (⟨401, 0, 50099⟩) rfl) qq214
     have qq216 := @Cash.Proof.cLeaf ℝ qq3 qq105 (⟨401, 0, 50099⟩) (⟨0, 401, 50099⟩) rfl
     have qq217 := @Cash.Proof.right1 ℝ qq3 qq210 (Cash.Proof.leaf ⟨0, 401, 50099⟩ qq105) (Cash.Proof.leaf ⟨401, 0, 50099⟩ qq105) Cash.Proof.z qq210 qq216 (@Cash.Proof.azr ℝ qq3 qq210)
     have qq218 := @Cash.Proof.hadd _ qq3 Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq215 qq213 qq217
     have qq219 := @Cash.Proof.hadd ℝ qq3 Cash.Proof.Kind.eq Cash.Proof.Kind.gt qq200 qq210 (Cash.Proof.node qq210 qq200) qq202 qq218 (@Cash.Proof.ajs ℝ qq3 qq200 qq210)
     have qq220 := @Cash.Proof.aLeaf ℝ qq3 qq62 (⟨0, 500, 500⟩) (⟨401, 0, 50099⟩) (⟨0, 99, 99⟩) rfl
     have qq221 := @Cash.Proof.cLeaf ℝ qq3 qq121 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq222 := @Cash.Proof.right1 ℝ qq3 qq162 qq196 qq122 Cash.Proof.z qq162 qq221 (@Cash.Proof.azr ℝ qq3 qq162)
     have qq223 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 99, 99⟩ qq62) qq162
     have qq224 := @Cash.Proof.both _ qq3 _ _ _ _ _ _ _ qq220 qq222 qq223
     have qq226 := @Cash.Proof.cLeaf ℝ qq3 qq62 (⟨99, 0, 99⟩) (⟨0, 99, 99⟩) rfl
     have qq227 := @Cash.Proof.cLeaf ℝ qq3 qq60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq228 := @Cash.Proof.both ℝ qq3 (Cash.Proof.leaf ⟨99, 0, 99⟩ qq62) qq61 (Cash.Proof.leaf ⟨0, 99, 99⟩ qq62) qq162 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq226 qq227 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq230 := fun (qq1 : ¬1.002 * radius t k ≤ radius t (m.n j)) => have qq110 := (@Cash.Proof.certify _ qq3 Cash.Proof.Kind.gt _ _ _ qq109 (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq115 := (@Cash.Proof.hmul _ qq3 _ _ _ _ _ qq110
       (@Cash.Proof.hpos ℝ qq3 (⟨500, 0, 500⟩) rfl) qq114 :); have qq133 := (@Cash.Proof.hmul _ qq3 Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq87 qq115 qq132 :);
       have qq139 := (@Cash.Proof.hadd _ qq3 Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq133 qq115 qq138 :); have qq225 := (@Cash.Proof.hadd _ qq3 Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq139 qq219 qq224 :);
       have qq229 := (@Cash.Proof.hadd _ qq3 Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq65 qq225 qq228 :); (@Cash.Proof.hfalse _ qq3 qq229 :)
     exact Classical.byContradiction qq230)
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := log (s.val j)
   let qq3 := log q - (z + (a + qq2))
   let qq4 := |qq3|
   let qq5 := radius t (m.n j)
   let qq7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let qq8 := |qq3|
   have qq9 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 a) (@Cash.Proof.normAtom ℝ qq7 qq2) (@Cash.Proof.aj ℝ _ _ _)
   let qq10 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre z 1 Cash.Proof.eps)
   let qq11 := Cash.Proof.pre a 1 Cash.Proof.eps
   let qq12 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq11
   let qq13 := Cash.Proof.pre qq2 1 Cash.Proof.eps
   let qq14 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq13
   let qq15 := Cash.Proof.node qq12 qq14
   have qq16 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 z) qq9 (@Cash.Proof.ajs ℝ qq7 qq10 qq15)
   have qq17 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre z 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq18 := @Cash.Proof.cLeaf ℝ qq7 qq11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq19 := @Cash.Proof.cLeaf ℝ qq7 qq13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq20 := Cash.Proof.both _ _ _ _ _ _ _ qq18 qq19 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq21 := Cash.Proof.both _ _ _ _ _ _ _ qq20 qq17 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 (log q)) (Cash.Proof.normNeg _ _ _ qq16 qq21) (@Cash.Proof.aj ℝ _ _ _)
   let qq23 := Cash.Proof.pre qq4 1 Cash.Proof.eps
   have qq24 := @Cash.Proof.cLeaf ℝ qq7 qq23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq4) qq24
   let qq26 := Cash.Proof.pre (log q) 1 Cash.Proof.eps
   let qq27 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq23
   have qq28 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq26) qq27
   let qq29 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq26) qq27
   let qq30 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre z 1 Cash.Proof.eps)
   let qq31 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq11) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq13)) qq30
   have qq32 := Cash.Proof.left0 _ _ _ _ _ qq28 (@Cash.Proof.aj ℝ qq7 qq29 qq31)
   have qq34 := fun (qq6 : qq8 = qq3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq22 qq25 qq32) qq6
   have qq36 := @Cash.Proof.cLeaf ℝ qq7 qq26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq37 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre z 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq38 := @Cash.Proof.cLeaf ℝ qq7 qq11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq39 := @Cash.Proof.cLeaf ℝ qq7 qq13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq40 := Cash.Proof.both _ _ _ _ _ _ _ qq38 qq39 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq41 := Cash.Proof.both _ _ _ _ _ _ _ qq40 qq37 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq42 := Cash.Proof.both _ _ _ _ _ _ _ qq36 qq41 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq43 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ qq22 qq42) qq25 (@Cash.Proof.left0 ℝ _ _ _ qq27 _ _ (@Cash.Proof.aj ℝ _ _ qq27) (@Cash.Proof.aj ℝ _ _ _))
   have qq45 := fun (qq35 : qq8 = -qq3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq43 qq35
   have qq46 := And.right (And.right (@Cash.Rules.abs_rule ℝ qq7 qq3))
   let qq48 := |log r - (z + a)|
   have qq49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 (log r)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ z a qq10 qq12 _ (@Cash.Proof.normAtom ℝ qq7 z) (@Cash.Proof.normAtom ℝ qq7 a)
     (@Cash.Proof.ajs ℝ _ qq10 qq12)) (@Cash.Proof.both ℝ _ qq12 qq10 _ qq30 _ _ _ qq18 qq17 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z))) (@Cash.Proof.aj ℝ _ _ _)
   let qq50 := Cash.Proof.pre (log r) 1 Cash.Proof.eps
   have qq51 := @Cash.Proof.cLeaf ℝ qq7 qq50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq52 := Cash.Proof.both _ _ _ _ _ _ _ qq38 qq37 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq53 := Cash.Proof.both _ _ _ _ _ _ _ qq51 qq52 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq48) (Cash.Proof.normNeg _ _ _ qq49 qq53) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have qq55 := And.right (@Cash.Rules.abs_rule ℝ qq7 (log r - (z + a)))
   have qq56 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq54 (And.left qq55)
   have qq57 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have qq58 := @Cash.Rules.div_rule ℝ qq7 (Nat.cast 1001) (10 ^ 3)
   have qq59 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ qq7 10)
   have qq60 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq61 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq62 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq59 qq60) (@Cash.Proof.normNat ℝ qq7 10) qq61
   have qq63 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq64 := Cash.Proof.mLeaf _ _ _ (⟨1001, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1001, 0, 999⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq65 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq7 1001) (Cash.Proof.invConst _ _ _ qq62 qq63) qq64
   have qq66 := Eq.trans (@Cash.Rules.decimalNeg ℝ qq7 1001 3) (Eq.trans qq58 qq65)
   let qq67 := Cash.Proof.pre (radius t k) 1 Cash.Proof.eps
   have qq68 := Cash.Proof.mLeaf _ _ _ (⟨1001, 0, 999⟩) (⟨1, 0, 0⟩) (⟨1001, 0, 999⟩) (@Cash.Proof.epsL ℝ qq7 qq67) rfl
   have qq69 := Cash.Proof.normMul _ _ _ _ _ qq66 (@Cash.Proof.normAtom ℝ qq7 (radius t k)) qq68
   have qq70 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre qq48 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq71 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq48) qq70
   let qq72 := Cash.Proof.leaf ⟨1001, 0, 999⟩ qq67
   let qq73 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq48 1 Cash.Proof.eps)
   have qq74 := Cash.Proof.normSub _ _ _ _ _ qq69 qq71 (@Cash.Proof.ajs ℝ qq7 qq72 qq73)
   have qq75 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq74 h
   have qq76 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 (log q)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 (log r)) qq51) (@Cash.Proof.ajs ℝ _ _ _))
     (@Cash.Proof.normNeg ℝ _ qq2 qq14 _ (@Cash.Proof.normAtom ℝ qq7 qq2) qq19) (@Cash.Proof.aj ℝ _ _ _)
   have qq77 := @Cash.Proof.cLeaf ℝ qq7 qq50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq78 := Cash.Proof.both _ _ _ _ _ _ _ qq77 qq36 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq79 := Cash.Proof.both _ _ _ _ _ _ _ qq78 qq39 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   let qq80 := log q - log r - qq2
   let qq81 := |qq80|
   let qq82 := Cash.Proof.pre qq81 1 Cash.Proof.eps
   let qq83 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq82
   let qq84 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq50
   let qq85 := Cash.Proof.node qq84 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq26)
   have qq86 := @Cash.Proof.aj ℝ qq7 qq85 (Cash.Proof.node qq14 qq83)
   have qq87 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq83 qq14) qq86
   have qq88 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq81) (Cash.Proof.normNeg _ _ _ qq76 qq79) qq87
   have qq89 := @And.right (0 ≤ |qq80|) (qq80 ≤ |qq80| ∧ -qq80 ≤ |qq80| ∧ (|qq80| = qq80 ∨ |qq80| = -qq80)) (@Cash.Rules.abs_rule ℝ qq7 qq80)
   have qq90 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq88 (And.left qq89)
   let qq91 := Cash.Proof.pre qq5 1 Cash.Proof.eps
   have qq92 := @Cash.Proof.cLeaf ℝ qq7 qq91 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq93 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq5) qq92
   let qq94 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq23
   let qq95 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq91
   have qq96 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq4) qq93 (@Cash.Proof.aj ℝ qq7 qq94 qq95)
   let qq99 := Cash.Proof.node qq85 qq94
   let qq100 := Cash.Proof.node qq72 qq83
   have qq101 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq72 qq83) (@Cash.Proof.aj ℝ qq7 qq95 qq100)
   let qq102 := Cash.Proof.node qq95 qq100
   have qq103 := Cash.Proof.right1 _ _ _ _ _ qq101 (@Cash.Proof.aj ℝ qq7 qq14 qq102)
   have qq104 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq73 qq99) (Cash.Proof.node qq14 qq102)
   have qq105 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq73 qq99) qq103 qq104
   have qq107 := @Cash.Rules.div_rule ℝ qq7 (Nat.cast 1002) (10 ^ 3)
   have qq108 := Cash.Proof.mLeaf _ _ _ (⟨1002, 0, 0⟩) (⟨1, 0, 999⟩) (⟨501, 0, 499⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq109 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq7 1002) (Cash.Proof.invConst _ _ _ qq62 qq63) qq108
   have qq110 := Eq.trans (@Cash.Rules.decimalNeg ℝ qq7 1002 3) (Eq.trans qq107 qq109)
   have qq111 := Cash.Proof.mLeaf _ _ _ (⟨501, 0, 499⟩) (⟨1, 0, 0⟩) (⟨501, 0, 499⟩) (@Cash.Proof.epsL ℝ qq7 qq67) rfl
   have qq112 := Cash.Proof.normMul _ _ _ _ _ qq110 (@Cash.Proof.normAtom ℝ qq7 (radius t k)) qq111
   have qq113 := @Cash.Proof.cLeaf ℝ qq7 qq67 (⟨501, 0, 499⟩) (⟨0, 501, 499⟩) rfl
   have qq114 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq5) (Cash.Proof.normNeg _ _ _ qq112 qq113) (@Cash.Proof.aj ℝ _ _ _)
   have qq115 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq114 e'
   have qq116 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
   have qq117 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ qq7 1000) qq63
   have qq118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsR ℝ qq7 qq67) rfl
   have qq119 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 (radius t k)) qq117 qq118
   have qq120 := Eq.trans (@Cash.Rules.div_rule ℝ qq7 (radius t k) 1000) qq119
   have qq121 := @Cash.Proof.cLeaf ℝ qq7 qq82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq122 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq82
   have qq123 := @Cash.Proof.normNeg ℝ _ qq81 qq83 qq122 (@Cash.Proof.normAtom ℝ qq7 qq81) qq121
   have qq124 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 999⟩ qq67) qq122
   have qq125 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq120 qq123 qq124) b
   have qq126 := @Cash.Proof.aLeaf ℝ qq7 qq67 (⟨0, 501, 499⟩) (⟨1, 0, 999⟩) (⟨0, 1001, 999⟩) rfl
   let qq127 := Cash.Proof.leaf ⟨0, 1001, 999⟩ qq67
   have qq128 := Cash.Proof.right0 _ _ _ _ _ qq126 (@Cash.Proof.aj ℝ qq7 qq127 qq122)
   have qq129 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq91) (Cash.Proof.node qq127 qq122)
   have qq130 := Cash.Proof.hadd _ _ _ _ _ qq115 qq125 (Cash.Proof.left1 _ _ _ _ _ qq128 qq129)
   have qq132 := @Cash.Proof.cLeaf ℝ qq7 qq26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq133 := Cash.Proof.left1 _ _ _ _ _ qq132 (@Cash.Proof.azr ℝ qq7 qq84)
   have qq134 := Cash.Proof.both _ _ _ _ _ _ _ qq133 qq24 (@Cash.Proof.azr ℝ qq7 qq84)
   have qq135 := @Cash.Proof.left1 ℝ _ qq73 qq99 qq29 qq84 (Cash.Proof.node qq73 qq84) qq134 (@Cash.Proof.aj ℝ qq7 qq73 qq84)
   have qq136 := @Cash.Proof.cLeaf ℝ qq7 qq91 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq137 := @Cash.Proof.cLeaf ℝ qq7 qq67 (⟨1001, 0, 999⟩) (⟨0, 1001, 999⟩) rfl
   have qq138 := Cash.Proof.both _ _ _ _ _ _ _ qq137 qq121 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq139 := @Cash.Proof.both ℝ _ qq95 qq100 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq91) (Cash.Proof.node qq127 qq122) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq136 qq138 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq140 := Cash.Proof.right1 _ _ _ _ _ qq139 (@Cash.Proof.azr ℝ qq7 qq30)
   have qq141 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq11) qq30
   have qq142 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ qq14 _ _ qq19 (@Cash.Proof.azr ℝ _ _)) qq140 qq141
   have qq143 := Cash.Proof.both _ _ _ _ _ _ _ qq135 qq142 (@Cash.Proof.aj ℝ _ _ _)
   have qq148 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq48) (@Cash.Proof.normNeg ℝ _ _ _ _ (Cash.Proof.normNeg _ _ _ qq49 qq53) (@Cash.Proof.both ℝ _ _ _ qq84 _ _ _ _ qq77
     (@Cash.Proof.both ℝ _ qq12 qq10 _ qq30 _ _ _ qq18 qq17 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) (@Cash.Proof.azl ℝ qq7 Cash.Proof.z))) (@Cash.Proof.right0 ℝ _ qq84 _ _ _ _ (@Cash.Proof.aj ℝ _ _ qq84) (@Cash.Proof.aj ℝ _ _ _))
   have qq149 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq148 (And.left (And.right qq55))
   have qq150 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq81) (@Cash.Proof.normNeg ℝ _ _ _ _ (Cash.Proof.normNeg _ _ _ qq76 qq79) (@Cash.Proof.both ℝ _ qq85 qq14 _ _ _ _ _ (@Cash.Proof.both ℝ _ qq84 _ _ _ _ _ _ qq51 qq132
     (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) qq19 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z))) (@Cash.Proof.right1 ℝ _ _ _ qq83 _ _ (@Cash.Proof.ajs ℝ _ qq83 _) (@Cash.Proof.aj ℝ _ _ _))
   have qq151 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq150 (And.left (And.right qq89))
   let qq155 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq50
   have qq156 := Cash.Proof.left1 _ _ _ _ _ qq36 (@Cash.Proof.azr ℝ qq7 qq155)
   have qq157 := Cash.Proof.both _ _ _ _ _ _ _ qq156 qq24 (@Cash.Proof.azr ℝ qq7 qq155)
   have qq158 := Cash.Proof.left1 _ _ _ _ _ qq157 (@Cash.Proof.aj ℝ qq7 qq73 qq155)
   have qq159 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ qq12 qq14 _ _ qq12 qq39 (@Cash.Proof.azr ℝ _ qq12)) (@Cash.Proof.right1 ℝ _ qq10 _ qq102 _ qq10 qq139 (@Cash.Proof.azr ℝ _ qq10)) (@Cash.Proof.aj ℝ qq7 qq12 qq10)
   have qq160 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq73 qq155) (Cash.Proof.node qq12 qq10)
   have qq165 := fun (qq1 : ¬qq4 ≤ qq5) => have qq97 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq96 (Cash.Proof.negLE _ _ _ qq1) :); have qq98 := (Cash.Proof.hadd _ _ _ _ _ qq90 qq97 (@Cash.Proof.both ℝ _ qq85 _ qq94 qq95 _ _ _
     (@Cash.Proof.aj ℝ _ qq85 qq94) (@Cash.Proof.left1 ℝ _ qq14 qq83 qq95 _ _ (@Cash.Proof.ajs ℝ _ qq83 qq95) (@Cash.Proof.aj ℝ _ qq14 _)) (@Cash.Proof.aj ℝ _ _ _)) :);
     have qq106 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq75 qq98 qq105 :); have qq146 := (fun (qq47 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node qq29 qq31)) =>
     have qq131 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq47 qq130 (@Cash.Proof.left1 ℝ _ qq29 qq31 _ _ _ (@Cash.Proof.left1 ℝ _ _ qq30 _ _ _ (@Cash.Proof.aj ℝ _ qq30 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ qq29 _)) :);
     have qq144 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq106 qq131 qq143 :); have qq145 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq56 qq144 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@Cash.Proof.both ℝ _ _ _ qq73 qq84 _ _ _ qq70 qq77 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) (@Cash.Proof.both ℝ _ qq12 qq10 _ qq30 _ _ _ qq18 qq17 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) :);
     (Cash.Proof.hfalse qq145 :) :); have qq152 := (Cash.Proof.hadd _ _ _ _ _ qq151 qq97 (@Cash.Proof.both ℝ _ _ _ qq94 qq95 _ _ _ (@Cash.Proof.aj ℝ _ _ qq94) (@Cash.Proof.left1 ℝ _ _ qq83 qq95 _ _ (@Cash.Proof.ajs ℝ _ qq83 qq95)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have qq153 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq75 qq152 (@Cash.Proof.both ℝ _ qq73 qq72 _ _ _ _ _ (@Cash.Proof.aj ℝ _ qq73 _)
     (@Cash.Proof.right1 ℝ _ _ _ qq72 qq102 _ qq101 (@Cash.Proof.aj ℝ _ _ qq102)) (@Cash.Proof.aj ℝ _ _ _)) :); have qq163 := (fun (qq147 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq26) qq27) (Cash.Proof.node qq15 qq10))) => have qq154 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq147 qq130 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ qq15 qq10 _ _ _ (@Cash.Proof.aj ℝ _ qq10 _)
     (@Cash.Proof.aj ℝ _ qq15 _)) (@Cash.Proof.aj ℝ _ _ _)) :); have qq161 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq153 qq154 (Cash.Proof.both _ _ _ _ _ _ _ qq158 qq159 qq160) :);
     have qq162 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq149 qq161 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ qq84 qq73 qq155 _ _ _ qq70 qq51 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) qq52
     (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) :); (Cash.Proof.hfalse qq162 :) :); (Or.elim (Or.imp qq34 qq45 (And.right qq46)) qq146 qq163 :)
   exact Classical.byContradiction qq165)

end Allocation
end Token

end OAI.NumberTheory.RankCircuits.Sharp
