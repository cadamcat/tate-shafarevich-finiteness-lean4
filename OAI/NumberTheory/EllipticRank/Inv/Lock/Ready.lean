-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Lock.State
public import OAI.NumberTheory.EllipticRank.Inv.Book

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

/-- Precision allowing error compounding over tree depth. -/
def precision (P : Palette) (n : ℕ) : ℝ :=
  ((P.s.M : ℝ)^n)^4 / P.s.F

theorem prec_mono {m n : ℕ} (h : m ≤ n) : P.precision m ≤ P.precision n := by
  unfold precision
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀
    (pow_nonneg (Nat.cast_nonneg _) _) (pow_le_pow_right₀ (by (set_option backward.isDefEq.respectTransparency false in
                                                               let q2 : ℝ := Nat.cast P.s.M
                                                               let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                               let q4 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                                               have q5 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q6 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q5
                                                               have q7 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                                               have q8 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q6 q7
                                                               have q10 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                               have q11 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q10
                                                               have q12 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                               have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                               have q14 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                               have q15 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                               have q16 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.head _ _ _ _ q15) 0 1 _ 1 _ _ (Grains.Proof.nil q2) rfl
                                                               have q17 := Grains.Proof.step _ _ _ q13 q14 0 0 _ 64 RankCircuits.Cash.Proof.eps q4 q16 rfl
                                                               have q18 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                 (Scale.grain P.s))))) 0 0 _ 2048 RankCircuits.Cash.Proof.eps q4 q17 rfl
                                                               have q19 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                 (Scale.grain P.s)))) 0 0 _ 65536 RankCircuits.Cash.Proof.eps q4 q18 rfl
                                                               have q20 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _
                                                                 (@Scale.grain _))) 0 0 _ 65536 RankCircuits.Cash.Proof.eps q4 q19 rfl
                                                               let q21 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                                                               have q22 := Grains.Proof.repay 1000000 65536 13 RankCircuits.Cash.Proof.eps q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                 ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q21) (Grains.Proof.b_one 1000000 rfl) q20 rfl
                                                                 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                               have q23 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                               have q24 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                                               have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q24 rfl
                                                               have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q4) rfl
                                                               have q27 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                                 ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q4)
                                                               have q28 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q25 q26 q27
                                                               have q29 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q22 q23 q28
                                                               have q30 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.head _ _ _ _ q15)
                                                               have q31 := Grains.Proof.pre_pos _ 1 _ q30 Grains.Proof.eps_pos
                                                               have q32 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q31 rfl
                                                               have q33 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q21
                                                               have q34 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                 (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                 (⟨1, 0, 0⟩) rfl
                                                               have q35 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q29 q32 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q34 q33)
                                                               have q37 := fun (q1 : ¬1 ≤ q2) => have q9 := (@RankCircuits.Cash.Proof.certify _ q3 RankCircuits.Cash.Proof.Kind.gt _ _ _ q8 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                                 have q36 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q9 q35 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q21 _ _ _
                                                                 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q4 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q36 :)
                                                               exact Classical.byContradiction q37)) h) 4) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                have q2 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                                                                have q3 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q2
                                                                                                                have q4 := Grains.Proof.lower _ _ _ q3 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                                                  (Scale.grain P.s))))
                                                                                                                have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _
                                                                                                                  (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                                                                have q6 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _
                                                                                                                  (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                                                                have q7 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _
                                                                                                                  (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                                                                have q8 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q5 q6) (Grains.Proof.head _ _ _ _ q7)
                                                                                                                have q9 := Grains.Proof.lower _ _ _ q8 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q7))
                                                                                                                have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _
                                                                                                                  (@Grains.Proof.tail _ _ 64 _ q7)))
                                                                                                                have q11 := Grains.Proof.pre_pos _ 1 _ q10 Grains.Proof.eps_pos
                                                                                                                let q12 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                                                have q13 := @RankCircuits.Cash.Proof.normAtom ℝ q12 (Nat.cast (Scale.F P.s))
                                                                                                                have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 (RankCircuits.Cash.Proof.pre (Nat.cast
                                                                                                                  (Scale.F P.s)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                have q15 := @RankCircuits.Cash.Proof.azl ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast
                                                                                                                  (Scale.F P.s)) 1 RankCircuits.Cash.Proof.eps))
                                                                                                                have q16 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q12)
                                                                                                                  (RankCircuits.Cash.Proof.normNeg _ _ _ q13 q14) q15
                                                                                                                have q18 := @RankCircuits.Cash.Proof.epsR ℝ q12 (RankCircuits.Cash.Proof.pre (Nat.cast
                                                                                                                  (Scale.F P.s)) 1 RankCircuits.Cash.Proof.eps)
                                                                                                                have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q18 rfl
                                                                                                                have q21 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                                                                                                have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                have q24 := fun (q1 : @Not (@LE.le ℝ _ 0 (Nat.cast (Scale.F P.s)))) =>
                                                                                                                  have q17 := (@RankCircuits.Cash.Proof.certify _ q12 RankCircuits.Cash.Proof.Kind.gt _ _ _ q16
                                                                                                                  (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q20 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos
                                                                                                                  (⟨1, 0, 0⟩) _ q11 rfl) q17 q19 :); have q23 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q20 q21 q22 :);
                                                                                                                  (RankCircuits.Cash.Proof.hfalse q23 :)
                                                                                                                exact Classical.byContradiction q24))

theorem prec_low (P : Palette) (n : ℕ) : (P.s.F : ℝ)⁻¹ ≤ P.precision n := by
  refine le_trans ?_ (prec_mono (Nat.zero_le n))
  unfold precision; rw [pow_zero,one_pow,one_div]

theorem prec_high {n : ℕ} (h : n ≤ P.s.J) :
    P.precision n ≤ 1 / (P.s.T : ℝ)^500 := by
  refine (prec_mono h).trans ?_
  unfold precision; rw [← Nat.cast_pow]
  change (P.s.T : ℝ)^4 / P.s.F ≤ _
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (Scale.T P.s)
   let q3 : ℝ := Nat.cast (Scale.F P.s)
   let q4 := q2 ^ 500
   let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q6 := @RankCircuits.Cash.Rules.div_rule ℝ q5 (q2 ^ 4) q3
   have q7 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
   have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q7) rfl
   have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q8
   have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q7) rfl
   let q11 := RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q12 := RankCircuits.Cash.Proof.preL q2 _ _ _ 4 (@RankCircuits.Cash.Proof.epsL ℝ q5 q11)
   have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
   have q14 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q9 q10) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q3⁻¹)) q13
   let q15 := RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q15) (@Eq.refl Bool true)
   have q17 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q4⁻¹)) q16
   have q18 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 q4) q17
   have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q20 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q4) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q15) q18 q19
   have q21 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q6 q14) q20 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q23 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q24 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q23
   have q25 := Grains.Proof.lower _ _ _ q24 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q26 := Grains.Proof.lower _ _ _ q25 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q27 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q28 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q29 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q26 q27) (Grains.Proof.head _ _ _ _ q28)
   have q30 := Grains.Proof.lower _ _ _ q29 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q28))
   have q31 := Grains.Proof.lower _ _ _ q30 (@Grains.Proof.head q2 q3 1000000 _ (@Grains.Proof.tail _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q28)))
   have q32 := Grains.Proof.pre_pos _ 1 _ q31 Grains.Proof.eps_pos
   have q33 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q11)
   have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 4 q33) (@Eq.refl Bool true)
   have q35 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q15 RankCircuits.Cash.Proof.eps q15 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q15)
   have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q35 (@Eq.refl Bool true)
   let q37 := RankCircuits.Cash.Proof.pre q3 1 q15
   let q38 := RankCircuits.Cash.Proof.pre q3 1 q11
   let q39 := RankCircuits.Cash.Proof.pre q2 4 q38
   have q40 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q37) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q39)
   have q41 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q36 q34 q40
   have q43 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre q2 4 RankCircuits.Cash.Proof.eps)
   have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q43 rfl
   have q45 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q38 RankCircuits.Cash.Proof.eps q38 4 (@RankCircuits.Cash.Proof.epsR ℝ q5 q38)
   have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q45 (@Eq.refl Bool true)
   have q47 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 4 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
   have q48 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q44 q46 q47
   have q49 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q11)
   have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
   have q51 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q38) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q52 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q3⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q32 rfl) q50 q51
   have q54 := Grains.Proof.pre_pos _ 500 _ q30 Grains.Proof.eps_pos
   have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 500 q7) rfl
   have q56 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q37 RankCircuits.Cash.Proof.eps q37 500 (@RankCircuits.Cash.Proof.epsR ℝ q5 q37)
   have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q56 (@Eq.refl Bool true)
   let q58 := RankCircuits.Cash.Proof.pre q2 504 RankCircuits.Cash.Proof.eps
   let q59 := RankCircuits.Cash.Proof.pre q2 500 q37
   have q60 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q58) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q59)
   have q61 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q55 q57 q60
   have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q7) rfl
   have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q7) rfl
   have q65 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q9 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q64
   have q66 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q65 q63
   have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 1 q7) rfl
   have q68 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q66 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q67
   have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 7 7 q7) rfl
   have q70 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q68 q69
   have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 14 1 q7) rfl
   have q72 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q70 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q71
   have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 15 15 q7) rfl
   have q74 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q72 q73
   have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 30 1 q7) rfl
   have q76 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q74 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q75
   have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 31 31 q7) rfl
   have q78 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q76 q77
   have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 62 62 q7) rfl
   have q80 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q78 q79
   have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 124 1 q7) rfl
   have q82 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q80 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q81
   have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 125 125 q7) rfl
   have q84 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q82 q83
   have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 250 250 q7) rfl
   have q86 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q84 q85
   have q87 := RankCircuits.Cash.Proof.preL q2 _ _ _ 500 (@RankCircuits.Cash.Proof.epsL ℝ q5 q15)
   have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q87 rfl
   have q89 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 500 q15)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q90 := Grains.Proof.invert _ _ _ _ _ q86 (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q4⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q54 rfl) q88 q89
   let q91 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q91) rfl
   have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 500 q35) rfl
   have q94 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q91) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q59)
   have q95 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q92 q93 q94
   have q97 := Grains.Proof.step _ _ _ q30 (@Grains.Proof.head q2 q3 1000000 _ (@Grains.Proof.tail _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q28))) 0 1 _ 1 _ _ (Grains.Proof.nil q3) rfl
   have q98 := Grains.Proof.step _ _ _ q29 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q28)) 504 0 _ 999496 RankCircuits.Cash.Proof.eps q91 q97 rfl
   have q99 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q26 q27) (Grains.Proof.head _ _ _ _ q28) 0 0 _ 999496000000 q58 q91 q98 rfl
   have q100 := Grains.Proof.step _ _ _ q26 q27 0 0 _ 63967744000000 q58 q91 q99 rfl
   have q101 := Grains.Proof.step _ _ _ q25 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2046967808000000 q58 q91 q100 rfl
   have q102 := Grains.Proof.step _ _ _ q24 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65502969856000000 q58 q91 q101 rfl
   have q103 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q23 0 0 _ 65502969856000000 q58 q91 q102 rfl
   let q104 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q91
   have q105 := Grains.Proof.repay 1000000 65502969856000000 13 q58 q91 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q58) q104)
     (Grains.Proof.b_one 1000000 rfl) q103 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q106 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q58) rfl
   have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q91) rfl
   let q109 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q58
   have q110 := @RankCircuits.Cash.Proof.aj ℝ q5 q109 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q91)
   have q111 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q107 q108 q110
   have q112 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q105 q106 q111
   have q113 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q32 rfl
   have q114 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q91 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q115 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q114 (@RankCircuits.Cash.Proof.aj ℝ q5 q109 q104)
   have q116 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q112 q113 q115
   have q118 := fun (q1 : ¬q2 ^ 4 / q3 ≤ 1 / q4) => have q22 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q21 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q42 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q22 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q32 rfl) q41 :); have q53 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q42
     (RankCircuits.Cash.Proof.heqMul _ _ _ q52 q48) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q39 _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q62 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q53 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q54 rfl) q61 :);
     have q96 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q62 (RankCircuits.Cash.Proof.heqMul _ _ _ q90 q95) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q59 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q117 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q96 q116 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q109 q104 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q58 _ _
     (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q91 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q117 :)
   exact Classical.byContradiction q118)

theorem prec_succ (P : Palette) (n : ℕ) :
    P.precision (n+1) = P.precision n * (P.s.M : ℝ)^4 := by
  unfold precision
  rw [pow_succ (P.s.M : ℝ) n,mul_pow,mul_div_right_comm]

/-- Split correlation for one output. Derived in the construction from
production at an earlier state. Rate tracked via stabilized projection prices;
one-sided mixed entropy and wire bounds persist by monotonicity. -/
structure Witness (w : P.Wallet) {K I : Shape P.g} (x : Bundle P.W (K.prod I))
    (img : Bool) (s : P.Stamp) : Prop where

  rate : |s.rate - (if img then w.q.proj x else wr x - w.q.proj x)| ≤
    1 / (P.s.T : ℝ)^400
  kernel (h : img = false) :
    w.q.minusK x (s.one K) ≤ wr x +
      (K.prod I).vol / (P.s.G : ℝ)^60 + 1 / (P.s.T : ℝ)^400
  image (h : img = true) :
    w.q.minusI (s.one I) x ≤ s.rate +
      (K.prod I).vol / (P.s.G : ℝ)^60 + 1 / (P.s.T : ℝ)^400
  wire (h : img = true) :
    w.wire x (s.one I) ≤ s.rate +
      (K.prod I).vol / (P.s.G : ℝ)^60 + 1 / (P.s.T : ℝ)^400

/-- Reference stocks ready to use in this state: visible tokens realized
by abundant ordinary ports with small rate errors and split correlations. -/
structure Ready (C : P.Cabinet) (μ : P.Mask) (x : State W) (d : ℝ) : Prop where
  deep : (P.s.T : ℝ)^300 ≤ d
  plenty {t} : C.Visible t → x.w.Plenty d (μ.port t)
  sharp {t} : C.Visible t → (μ.tag t).err ≤ P.precision t.depth
  witness {f} : C.Knows f → ∀ b, Witness x.w (μ.portfolio f.input) b (μ.tag (f.child b))

namespace Ready

variable {C : P.Cabinet} {μ : P.Mask} {x : State W} {d : ℝ}
variable (r : Ready C μ x d)
include r

theorem mono {e : ℝ} (low : (P.s.T : ℝ)^300 ≤ e) (le : e ≤ d) :
    Ready C μ x e :=
  ⟨low, fun h => (r.plenty h).mono le, r.sharp, r.witness⟩

variable {t : P.C.Tok} {l : SlotList P.C.tokens.Slot}

theorem rich (h : C.Fits l) :
    x.w.Rich d (l.map μ.play.slot) := by
  rw [Rich, SlotList.all_map]
  refine SlotList.All.imp h ?_
  rintro (_|_)
  · exact r.plenty
  · exact id

theorem has (h : C.Fits l) (size : (l.size : ℝ) ≤ d) :
    x.w.Has (l.map μ.play.slot) :=
  (r.rich h).has size

theorem port (ht : C.Visible t) : x.w.Has (.single (.key (μ.port t))) :=
  (r.plenty ht).has (by (set_option backward.isDefEq.respectTransparency false in
                         let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                         have q3 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                         let q4 : ℝ := Nat.cast (Scale.T P.s)
                         have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q3) rfl
                         have q6 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q5
                         have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 2 q3) rfl
                         have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 4 4 q3) rfl
                         have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q6 q7) q8
                         have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 8 1 q3) rfl
                         have q11 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q9 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) q10
                         have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 9 9 q3) rfl
                         have q13 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q11 q12
                         have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 18 18 q3) rfl
                         have q15 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q13 q14
                         have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 36 1 q3) rfl
                         have q17 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q15 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) q16
                         have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 37 37 q3) rfl
                         have q19 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q17 q18
                         have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 74 1 q3) rfl
                         have q21 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q19 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) q20
                         have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 75 75 q3) rfl
                         have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q21 q22
                         have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 150 150 q3) rfl
                         have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
                         let q26 := RankCircuits.Cash.Proof.pre q4 300 RankCircuits.Cash.Proof.eps
                         have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 d) (RankCircuits.Cash.Proof.normNeg _ _ _ q25 q27) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                         have q29 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q28 (deep r)
                         have q30 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q31 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 d) q30
                         have q32 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                           (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps))
                         have q33 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q31 q32
                         have q36 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                         have q37 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q36
                         have q38 := Grains.Proof.lower _ _ _ q37 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                         have q39 := Grains.Proof.lower _ _ _ q38 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                         have q40 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                         have q41 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                         have q42 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q39 q40) (Grains.Proof.head _ _ _ _ q41)
                         have q43 := Grains.Proof.step _ _ _ q42 (@Grains.Proof.head _ q4 1000000 _ (@Grains.Proof.tail _ _ 64 _ q41)) 0 300 _ 300 _ _ (Grains.Proof.nil q4) rfl
                         have q44 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q39 q40) (Grains.Proof.head _ _ _ _ q41) 0 0 _ 300000000 RankCircuits.Cash.Proof.eps q26 q43 rfl
                         have q45 := Grains.Proof.step _ _ _ q39 q40 0 0 _ 19200000000 RankCircuits.Cash.Proof.eps q26 q44 rfl
                         have q46 := Grains.Proof.step _ _ _ q38 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                           (Scale.grain P.s))))) 0 0 _ 614400000000 RankCircuits.Cash.Proof.eps q26 q45 rfl
                         have q47 := Grains.Proof.step _ _ _ q37 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 19660800000000 RankCircuits.Cash.Proof.eps q26 q46 rfl
                         have q48 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 19660800000000 RankCircuits.Cash.Proof.eps q26 q47 rfl
                         let q49 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26
                         have q50 := Grains.Proof.repay 1000000 19660800000000 13 RankCircuits.Cash.Proof.eps q26 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                           ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q49) (Grains.Proof.b_one 1000000 rfl) q48 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         have q51 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                         have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                           (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q3 rfl
                         have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                           (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q26) rfl
                         have q54 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                           ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q26)
                         have q55 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q52 q53 q54
                         have q56 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q50 q51 q55
                         have q57 := Grains.Proof.lower _ _ _ q42 (@Grains.Proof.head _ q4 1000000 _ (@Grains.Proof.tail _ _ 64 _ q41))
                         have q58 := Grains.Proof.pre_pos _ 300 _ q57 Grains.Proof.eps_pos
                         have q59 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q58 rfl
                         have q60 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q49
                         have q61 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q26 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                           (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                         have q62 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q56 q59 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q61 q60)
                         have q64 := fun (q1 : ¬1 ≤ d) => have q34 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q33 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                           have q35 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q29 q34 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) q30 (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
                           have q63 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q35 q62 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q49 _ _ _
                           (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q26 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q63 :)
                         exact Classical.byContradiction q64))

theorem err (ht : C.Visible t) : (μ.tag t).err ≤ 1 / (P.s.T : ℝ)^500 :=
  (r.sharp ht).trans (prec_high ht.good.2)

theorem slot_err (a : P.C.tokens.Slot) (ha : a.All C.Visible) :
    werr (μ.play.slot a) ≤ 1 / (P.s.T : ℝ)^500 := by
  cases a with
  | key t => exact r.err ha
  | aux _ => change P.s.dust ≤ _; (set_option backward.isDefEq.respectTransparency false in
                                   let q2 : ℝ := Nat.cast (Scale.T P.s)
                                   let q3 := q2 ^ 500
                                   let q4 := 1 / q3
                                   let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                   let q6 := Scale.H P.s
                                   let q7 := RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps
                                   have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q7) (@Eq.refl Bool true)
                                   have q9 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q3⁻¹)) q8
                                   have q10 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 q3) q9
                                   have q11 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q12 := @RankCircuits.Cash.Proof.normNeg ℝ _ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7) q10 q11
                                   have q13 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q6⁻¹)) q12 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                   have q15 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                   have q16 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q15
                                   have q17 := Grains.Proof.lower _ _ _ q16 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                   have q18 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                   have q19 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                   have q20 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                   have q21 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q18 q19) (Grains.Proof.head _ _ _ _ q20)
                                   have q22 := Grains.Proof.lower _ _ _ q21 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q20))
                                   have q23 := Grains.Proof.lower _ _ _ q22 (@Grains.Proof.head q2 _ 1000000 _ (@Grains.Proof.tail _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q20)))
                                   have q24 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail q2 _ 1000000 _ (@Grains.Proof.tail _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q20)))
                                   have q25 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail q2 _ 1000000 _ (@Grains.Proof.tail _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q20)))
                                   have q26 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q23 q24) (Grains.Proof.head _ _ _ _ q25)
                                   have q27 := Grains.Proof.pre_pos _ 1 _ q26 Grains.Proof.eps_pos
                                   have q28 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q7 RankCircuits.Cash.Proof.eps q7 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q7)
                                   have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q28 (@Eq.refl Bool true)
                                   let q30 := RankCircuits.Cash.Proof.pre q6⁻¹ 1 RankCircuits.Cash.Proof.eps
                                   have q31 := RankCircuits.Cash.Proof.preR q6 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q30)
                                   have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                                   let q33 := RankCircuits.Cash.Proof.pre q6 1 q7
                                   let q34 := RankCircuits.Cash.Proof.pre q6 1 q30
                                   let q35 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q34
                                   have q36 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q33) q35
                                   have q37 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q29 q32 q36
                                   have q39 := RankCircuits.Cash.Proof.preL q6 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q30)
                                   have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
                                   have q41 := @RankCircuits.Cash.Proof.ajs ℝ q5 q35 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                   let q42 := RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps
                                   let q43 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q42
                                   have q44 := Grains.Proof.invert q6 q43 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q30) q35 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q35)
                                     (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q6⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q27 rfl) q40 q41
                                   have q45 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                                   have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q45 rfl
                                   have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q34) (@Eq.refl Bool true)
                                   have q48 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
                                   have q49 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q46 q47 q48
                                   have q51 := Grains.Proof.pre_pos _ 500 _ q22 Grains.Proof.eps_pos
                                   let q52 := RankCircuits.Cash.Proof.pre q2 500 RankCircuits.Cash.Proof.eps
                                   have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q52) rfl
                                   have q54 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q33 RankCircuits.Cash.Proof.eps q33 500 (@RankCircuits.Cash.Proof.epsR ℝ q5 q33)
                                   have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q54 (@Eq.refl Bool true)
                                   let q56 := RankCircuits.Cash.Proof.pre q2 500 q33
                                   have q57 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q52) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q56)
                                   have q58 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q53 q55 q57
                                   have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q45) rfl
                                   have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q45) rfl
                                   have q62 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2)) q61
                                   have q63 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q62 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q60
                                   have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q45) rfl
                                   have q65 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q63 q64
                                   have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 1 q45) rfl
                                   have q67 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q65 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q66
                                   have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 7 7 q45) rfl
                                   have q69 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q67 q68
                                   have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 14 1 q45) rfl
                                   have q71 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q69 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q70
                                   have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 15 15 q45) rfl
                                   have q73 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q71 q72
                                   have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 30 1 q45) rfl
                                   have q75 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q73 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q74
                                   have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 31 31 q45) rfl
                                   have q77 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q75 q76
                                   have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 62 62 q45) rfl
                                   have q79 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q77 q78
                                   have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 124 1 q45) rfl
                                   have q81 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q79 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q80
                                   have q82 := RankCircuits.Cash.Proof.preB q2 _ _ _ 125 125 q45
                                   have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q82 rfl
                                   have q84 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q81 q83
                                   have q85 := RankCircuits.Cash.Proof.preB q2 _ _ _ 250 250 q45
                                   have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 rfl
                                   have q87 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q84 q86
                                   have q88 := RankCircuits.Cash.Proof.preL q2 _ _ _ 500 (@RankCircuits.Cash.Proof.epsL ℝ q5 q7)
                                   have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q88 rfl
                                   have q90 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 500 q7)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                   have q91 := Grains.Proof.invert _ _ _ _ _ q87 (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q3⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q51 rfl) q89 q90
                                   have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q42) rfl
                                   have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 500 q28) rfl
                                   have q94 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q42) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q56)
                                   have q95 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q92 q93 q94
                                   have q97 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q23 q24) (Grains.Proof.head _ _ _ _ q25) 0 1 _ 1 _ _ (Grains.Proof.nil q6) rfl
                                   have q98 := Grains.Proof.step _ _ _ q23 q24 0 0 _ 1000000 RankCircuits.Cash.Proof.eps q42 q97 rfl
                                   have q99 := Grains.Proof.step _ _ _ q22 (@Grains.Proof.head q2 _ 1000000 _ (@Grains.Proof.tail _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q20))) 0 0 _ 1000000000000 RankCircuits.Cash.Proof.eps q42 q98 rfl
                                   have q100 := Grains.Proof.step _ _ _ q21 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q20)) 500 0 _ 999999999999999500 RankCircuits.Cash.Proof.eps q42 q99 rfl
                                   have q101 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q18 q19) (Grains.Proof.head _ _ _ _ q20) 0 0 _ 999999999999999500000000 q52 q42 q100 rfl
                                   have q102 := Grains.Proof.step _ _ _ q18 q19 0 0 _ 63999999999999968000000000 q52 q42 q101 rfl
                                   have q103 := Grains.Proof.step _ _ _ q17 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                     (Scale.grain P.s))))) 0 0 _ 2047999999999998976000000000 q52 q42 q102 rfl
                                   have q104 := Grains.Proof.step _ _ _ q16 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535999999999967232000000000 q52 q42 q103 rfl
                                   have q105 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q15 0 0 _ 65535999999999967232000000000 q52 q42 q104 rfl
                                   have q106 := Grains.Proof.repay 1000000 65535999999999967232000000000 13 q52 q42 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                     ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q52) q43) (Grains.Proof.b_one 1000000 rfl) q105 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q43)
                                   have q107 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                   have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q52) rfl
                                   have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q42) rfl
                                   let q110 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q52
                                   have q111 := @RankCircuits.Cash.Proof.aj ℝ q5 q110 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q42)
                                   have q112 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q108 q109 q111
                                   have q113 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q106 q107 q112
                                   have q114 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q27 rfl
                                   have q115 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q42 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                   have q116 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q115 (@RankCircuits.Cash.Proof.aj ℝ q5 q110 q43)
                                   have q117 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q113 q114 q116
                                   have q119 := fun (q1 : ¬Scale.dust P.s ≤ q4) => have q14 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q13 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                     have q38 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q14 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q27 rfl) q37 :); have q50 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q38
                                     (RankCircuits.Cash.Proof.heqMul _ _ _ q44 q49) (@RankCircuits.Cash.Proof.left0 ℝ _ q35 _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q35 _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q34 _ _
                                     (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q59 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q50
                                     (Grains.Proof.pos (⟨1, 0, 0⟩) _ q51 rfl) q58 :); have q96 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q59 (RankCircuits.Cash.Proof.heqMul _ _ _ q91 q95)
                                     (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q56 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q118 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q96 q117
                                     (@RankCircuits.Cash.Proof.both ℝ _ _ _ q110 q43 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q52 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q42 _ _ (@Eq.refl Bool true))
                                     (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q118 :)
                                   exact Classical.byContradiction q119)

theorem total_err (h : C.Fits l) :
    (l.map μ.play.slot).total werr ≤ l.size * (1 / (P.s.T : ℝ)^500) :=
  SlotList.total_bound fun i => r.slot_err _ (h i)

theorem cap (ht : C.Visible t) : x.w.q.rkey (μ.port t) ≤ t.shape.vol :=
  x.sound.cap _ (r.port ht)

theorem rate (ht : C.Visible t) :
    |x.w.q.rkey (μ.port t) - (μ.tag t).rate| ≤ 1 / (P.s.T : ℝ)^500 :=
  (x.sound.rate_range _ (r.port ht)).trans (r.err ht)

theorem rate_low (ht : C.Visible t) :
    -(1 / (P.s.T : ℝ)^500) ≤ (μ.tag t).rate := by
  have nn : 0 ≤ x.w.q.rkey (μ.port t) := x.sound.rate_nn _ (r.port ht)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (Scale.T P.s)
   let q3 := q2 ^ 500
   let q4 := (μ.tag t).rate
   let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q6 := @RankCircuits.Cash.Proof.certify _ q5 RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) nn
   have q7 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q8 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q7
   have q9 := Grains.Proof.lower _ _ _ q8 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q11 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q12 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q13 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q10 q11) (Grains.Proof.head _ _ _ _ q12)
   have q14 := Grains.Proof.lower _ _ _ q13 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q12))
   have q15 := Grains.Proof.pre_pos _ 500 _ q14 Grains.Proof.eps_pos
   let q16 := Db.rkey x.w.q (Mask.port μ t)
   let q17 := RankCircuits.Cash.Proof.pre q16 1 RankCircuits.Cash.Proof.eps
   have q18 := RankCircuits.Cash.Proof.preR q2 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q5 q17)
   have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 (@Eq.refl Bool true)
   have q20 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q6 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q19
   let q21 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
   have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q4) q22
   have q24 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q21)
   have q25 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q16) q23 q24
   have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
   have q29 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q21) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q17) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q26 q27 q28
   let q30 := q16 - q4
   let q31 := |q30|
   let q32 := RankCircuits.Cash.Proof.pre q31 1 RankCircuits.Cash.Proof.eps
   have q33 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17))
   have q34 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q31) (RankCircuits.Cash.Proof.normNeg _ _ _ q25 q29) q33
   have q35 := @And.right (0 ≤ |q30|) (q30 ≤ |q30| ∧ -q30 ≤ |q30| ∧ (|q30| = q30 ∨ |q30| = -q30)) (@RankCircuits.Cash.Rules.abs_rule ℝ q5 q30)
   have q36 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q34 (And.left q35)
   have q37 := RankCircuits.Cash.Proof.preR q2 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q5 q21)
   have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
   have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q18 rfl
   let q40 := RankCircuits.Cash.Proof.pre q2 500 q21
   let q41 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q40
   let q42 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 500 q17)
   have q43 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q38 q39 (@RankCircuits.Cash.Proof.aj ℝ q5 q41 q42)
   have q44 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q32 RankCircuits.Cash.Proof.eps q32 500 (@RankCircuits.Cash.Proof.epsR ℝ q5 q32)
   have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 (@Eq.refl Bool true)
   let q46 := RankCircuits.Cash.Proof.pre q2 500 q32
   let q47 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q46
   have q48 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q41 q42) q47
   have q49 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q43 q45 q48
   have q50 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q36 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q49
   let q51 := RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q51) (@Eq.refl Bool true)
   have q53 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q3⁻¹)) q52
   have q54 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 q3) q53
   have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q56 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q3) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q51) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q51) q54 q55
   have q57 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q56 q23 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q37 rfl
   have q60 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q51 RankCircuits.Cash.Proof.eps q51 500 (@RankCircuits.Cash.Proof.epsR ℝ q5 q51)
   have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q60 (@Eq.refl Bool true)
   let q62 := RankCircuits.Cash.Proof.pre q2 500 q51
   let q63 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q62
   have q64 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q40) q63
   have q65 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q59 q61 q64
   have q67 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
   have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q67) rfl
   have q69 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q68
   have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q67) rfl
   have q71 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q69 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q70
   have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q67) rfl
   have q73 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q71 q72
   have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 1 q67) rfl
   have q75 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q73 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q74
   have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 7 7 q67) rfl
   have q77 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q75 q76
   have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 14 1 q67) rfl
   have q79 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q77 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q78
   have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 15 15 q67) rfl
   have q81 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q79 q80
   have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 30 1 q67) rfl
   have q83 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q81 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q82
   have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 31 31 q67) rfl
   have q85 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q83 q84
   have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 62 62 q67) rfl
   have q87 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q85 q86
   have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 124 1 q67) rfl
   have q89 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q87 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q88
   have q90 := RankCircuits.Cash.Proof.preB q2 _ _ _ 125 125 q67
   have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q90 rfl
   have q92 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q89 q91
   have q93 := RankCircuits.Cash.Proof.preB q2 _ _ _ 250 250 q67
   have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q93 rfl
   have q95 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q92 q94
   have q96 := RankCircuits.Cash.Proof.preL q2 _ _ _ 500 (@RankCircuits.Cash.Proof.epsL ℝ q5 q51)
   have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q96 rfl
   let q98 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q62
   have q99 := @RankCircuits.Cash.Proof.ajs ℝ q5 q98 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q100 := Grains.Proof.invert _ _ _ _ _ q95 (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q3⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q97 q99
   have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q67 rfl
   have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q62) (@Eq.refl Bool true)
   have q103 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q98
   have q104 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q98 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q98 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q98) q101 q102 q103
   have q106 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q42
   have q107 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q108 := @RankCircuits.Cash.Proof.left0 ℝ _ q41 q42 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q40) RankCircuits.Cash.Proof.z q42 q107 (@RankCircuits.Cash.Proof.azl ℝ q5 q42)
   have q109 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q108 q106
   have q110 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q42) q47
   have q111 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q109 q110
   have q114 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q115 := @RankCircuits.Cash.Proof.normNeg ℝ _ q31 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q31) q114
   have q116 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q51) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32)
   have q117 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q54 q115 q116
   have q118 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q117 (rate r ht)
   have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
   have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q44 rfl
   let q121 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q46
   have q122 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q119 q120 (@RankCircuits.Cash.Proof.aj ℝ q5 q98 q121)
   have q123 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q118 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q122
   have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q67 rfl
   have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q62) rfl
   have q126 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q63
   have q127 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q98 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q63 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q63) q124 q125 q126
   have q128 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q129 := @RankCircuits.Cash.Proof.left0 ℝ _ q98 q121 q63 RankCircuits.Cash.Proof.z q121 q128 (@RankCircuits.Cash.Proof.azl ℝ q5 q121)
   have q130 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q121
   have q131 := @RankCircuits.Cash.Proof.right1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q63 (RankCircuits.Cash.Proof.node q98 q121) q121 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q121) q129 q130
   have q132 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q123 (RankCircuits.Cash.Proof.heqMul _ _ _ q100 q127) q131
   have q133 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q134 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q135 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q133 q134 q28
   have q137 := fun (q1 : ¬-(1 / q3) ≤ q4) => have q58 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q57 (@RankCircuits.Cash.Proof.negLE ℝ _ _ q4 q1) :); have q66 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q58
     (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q65 :); have q105 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q66 (RankCircuits.Cash.Proof.heqMul _ _ _ q100 q104)
     (@RankCircuits.Cash.Proof.both ℝ _ _ q63 _ q98 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q62 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
     have q112 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q50 q105 q111 :);
     have q113 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q20 q112 (@RankCircuits.Cash.Proof.right0 ℝ _ _ q47 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ q42 _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q47)) :);
     have q136 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q113 q132 q135 :); (RankCircuits.Cash.Proof.hfalse q136 :)
   exact Classical.byContradiction q137)

theorem rate_high (ht : C.Visible t) :
    (μ.tag t).rate ≤ t.shape.vol + 1 / (P.s.T : ℝ)^500 := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := (μ.tag t).rate
   let q3 : ℝ := Nat.cast (Scale.T P.s)
   let q4 := q3 ^ 500
   let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q6 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Shape.vol (Catalog.Tok.shape t))
   let q7 := Db.rkey x.w.q (Mask.port μ t)
   let q8 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
   have q9 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q10 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q9
   let q11 := RankCircuits.Cash.Proof.pre (Shape.vol (Catalog.Tok.shape t)) 1 RankCircuits.Cash.Proof.eps
   have q12 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
   have q13 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q6 q10 q12
   have q14 := @RankCircuits.Cash.Proof.certify _ q5 RankCircuits.Cash.Proof.Kind.ge _ _ _ q13 (cap r ht)
   have q15 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q16 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q15
   have q17 := Grains.Proof.lower _ _ _ q16 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q18 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q19 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q20 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q21 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q18 q19) (Grains.Proof.head _ _ _ _ q20)
   have q22 := Grains.Proof.lower _ _ _ q21 (@Grains.Proof.head _ q3 1000000 _ (@Grains.Proof.tail _ _ 64 _ q20))
   have q23 := Grains.Proof.pre_pos _ 500 _ q22 Grains.Proof.eps_pos
   have q24 := RankCircuits.Cash.Proof.preR q3 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q5 q11)
   have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
   have q26 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q8 RankCircuits.Cash.Proof.eps q8 500 (@RankCircuits.Cash.Proof.epsR ℝ q5 q8)
   have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q26 (@Eq.refl Bool true)
   let q28 := RankCircuits.Cash.Proof.pre q3 500 q11
   let q29 := RankCircuits.Cash.Proof.pre q3 500 q8
   let q30 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q29
   have q31 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q28) q30
   have q32 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q25 q27 q31
   have q33 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q14 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q23 rfl) q32
   let q34 := RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q34) (@Eq.refl Bool true)
   have q36 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q4⁻¹)) q35
   have q37 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 q4) q36
   have q38 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q6 q37 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q41 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
   have q42 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q34) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q34) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q39 q40 q41
   have q43 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q38 q42) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q24 rfl
   let q46 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   have q47 := RankCircuits.Cash.Proof.preR q3 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q5 q46)
   have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
   let q49 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q28
   let q50 := RankCircuits.Cash.Proof.pre q3 500 q46
   let q51 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q50
   have q52 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q45 q48 (@RankCircuits.Cash.Proof.aj ℝ q5 q49 q51)
   have q53 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q34 RankCircuits.Cash.Proof.eps q34 500 (@RankCircuits.Cash.Proof.epsR ℝ q5 q34)
   have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q53 (@Eq.refl Bool true)
   let q55 := RankCircuits.Cash.Proof.pre q3 500 q34
   let q56 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q55
   have q57 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q49 q51) q56
   have q58 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q52 q54 q57
   have q60 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
   have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q60) rfl
   have q62 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q61
   have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q60) rfl
   have q64 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q62 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q63
   have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 3 q60) rfl
   have q66 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q64 q65
   have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 1 q60) rfl
   have q68 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q66 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q67
   have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 7 7 q60) rfl
   have q70 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q68 q69
   have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 14 1 q60) rfl
   have q72 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q70 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q71
   have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 15 15 q60) rfl
   have q74 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q72 q73
   have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 30 1 q60) rfl
   have q76 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q74 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q75
   have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 31 31 q60) rfl
   have q78 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q76 q77
   have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 62 62 q60) rfl
   have q80 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q78 q79
   have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 124 1 q60) rfl
   have q82 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q80 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q81
   have q83 := RankCircuits.Cash.Proof.preB q3 _ _ _ 125 125 q60
   have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 rfl
   have q85 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q82 q84
   have q86 := RankCircuits.Cash.Proof.preB q3 _ _ _ 250 250 q60
   have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 rfl
   have q88 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q85 q87
   have q89 := RankCircuits.Cash.Proof.preL q3 _ _ _ 500 (@RankCircuits.Cash.Proof.epsL ℝ q5 q34)
   have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q89 rfl
   let q91 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q55
   have q92 := @RankCircuits.Cash.Proof.ajs ℝ q5 q91 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q93 := Grains.Proof.invert _ _ _ _ _ q88 (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q4⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q23 rfl) q90 q92
   have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q60 rfl
   have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q55) (@Eq.refl Bool true)
   have q96 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q91
   have q97 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q91 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q91 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q91) q94 q95 q96
   have q99 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q51
   have q100 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q101 := @RankCircuits.Cash.Proof.right0 ℝ _ q49 q51 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q28) RankCircuits.Cash.Proof.z q51 q100 (@RankCircuits.Cash.Proof.azl ℝ q5 q51)
   have q102 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q101 q99
   have q103 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q51) q30
   have q104 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q102 q103
   have q106 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q107 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q106
   let q108 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
   let q109 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q46
   have q110 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q107 (@RankCircuits.Cash.Proof.ajs ℝ q5 q108 q109)
   have q111 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q112 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q111 q9 q41
   have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q114 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q46) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q109 q108 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q106 q113 q41
   have q115 := RankCircuits.Cash.Proof.normNeg _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q110 q112) q114
   let q116 := q7 - q2
   let q117 := |q116|
   let q118 := RankCircuits.Cash.Proof.pre q117 1 RankCircuits.Cash.Proof.eps
   let q119 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q118
   have q120 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q119 q109) q108
   have q121 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q119 q109) q120
   have q122 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q117) q115 q121
   have q123 := @And.right (0 ≤ |q116|) (q116 ≤ |q116| ∧ -q116 ≤ |q116| ∧ (|q116| = q116 ∨ |q116| = -q116)) (@RankCircuits.Cash.Rules.abs_rule ℝ q5 q116)
   have q124 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q122 (And.left (And.right q123))
   have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q47 rfl
   have q126 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q118 RankCircuits.Cash.Proof.eps q118 500 (@RankCircuits.Cash.Proof.epsR ℝ q5 q118)
   have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q126 (@Eq.refl Bool true)
   let q128 := RankCircuits.Cash.Proof.pre q3 500 q118
   let q129 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q128
   let q130 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50
   have q131 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q127 q125 (@RankCircuits.Cash.Proof.ajs ℝ q5 q129 q130)
   have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
   have q133 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q130 q129) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q29)
   have q134 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q131 q132 q133
   have q135 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q124 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q23 rfl) q134
   have q136 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q137 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q138 := @RankCircuits.Cash.Proof.right0 ℝ _ q130 q129 q51 RankCircuits.Cash.Proof.z q129 q137 (@RankCircuits.Cash.Proof.azl ℝ q5 q129)
   have q139 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q129
   have q140 := @RankCircuits.Cash.Proof.left1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q51 (RankCircuits.Cash.Proof.node q130 q129) q129 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q129) q138 q139
   have q141 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q129)
   have q142 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q140 q136 q141
   have q144 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q118 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q145 := @RankCircuits.Cash.Proof.normNeg ℝ _ q117 q119 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q118) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q117) q144
   have q146 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q34) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q118)
   have q147 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q37 q145 q146
   have q148 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q147 (rate r ht)
   have q149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q126 rfl
   have q150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
   let q151 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q128
   have q152 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q149 q150 (@RankCircuits.Cash.Proof.aj ℝ q5 q151 q91)
   have q153 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q148 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q23 rfl) q152
   have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q60 rfl
   have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q55) rfl
   have q156 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q56
   have q157 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q91 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q56 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q56) q154 q155 q156
   have q158 := @RankCircuits.Cash.Proof.ajs ℝ q5 q151 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q159 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q160 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q151)
   have q161 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q158 q159 q160
   have q162 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q153 (RankCircuits.Cash.Proof.heqMul _ _ _ q93 q157) q161
   have q163 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q164 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q128 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q165 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q163 q164 q41
   have q167 := fun (q1 : ¬q2 ≤ Shape.vol (Catalog.Tok.shape t) + 1 / q4) => have q44 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q43 (@RankCircuits.Cash.Proof.negLE ℝ _ q2 _ q1) :);
     have q59 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q44 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q23 rfl) q58 :); have q98 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q59
     (RankCircuits.Cash.Proof.heqMul _ _ _ q93 q97) (@RankCircuits.Cash.Proof.both ℝ _ _ q56 _ q91 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q55 _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q105 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q33 q98 q104 :);
     have q143 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q105 q135 q142 :);
     have q166 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q143 q162 q165 :); (RankCircuits.Cash.Proof.hfalse q166 :)
   exact Classical.byContradiction q167)

set_option maxHeartbeats 4000000 in
theorem slot_le (a : P.C.tokens.Slot) (ha : a.All C.Visible) :
    wrate (μ.play.slot a) + werr (μ.play.slot a) ≤ (P.s.M : ℝ)^5 := by
  cases a with
  | key t =>
    change C.Visible t at ha
    change (μ.tag t).rate + (μ.tag t).err ≤ _
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : ℝ := Nat.cast P.s.M
     let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q4 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
     have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q4) rfl
     have q6 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q5
     have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q4) rfl
     have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q4) rfl
     have q9 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q6 q7) (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q8
     have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre q2 5 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q11 := @RankCircuits.Cash.Proof.normAtom ℝ q3 ((μ.tag t).rate)
     have q12 := @RankCircuits.Cash.Proof.normAtom ℝ q3 ((μ.tag t).err)
     have q13 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q11 q12 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q14 := RankCircuits.Cash.Proof.pre (μ.tag t).err 1 RankCircuits.Cash.Proof.eps
     let q15 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14
     let q16 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 5 RankCircuits.Cash.Proof.eps)
     let q17 := RankCircuits.Cash.Proof.pre (μ.tag t).rate 1 RankCircuits.Cash.Proof.eps
     have q18 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (RankCircuits.Cash.Proof.node q15 q16)
     have q19 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q15 q16) q18
     have q20 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q13 (RankCircuits.Cash.Proof.normNeg _ _ _ q9 q10) q19
     have q22 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q23 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q22
     have q24 := Grains.Proof.lower _ _ _ q23 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q25 := Grains.Proof.lower _ _ _ q24 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q26 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q27 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q28 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q25 q26) (Grains.Proof.head _ _ _ _ q27)
     have q29 := Grains.Proof.lower _ _ _ q28 (@Grains.Proof.head q2 _ 1000000 _ (@Grains.Proof.tail _ q2 64 _ q27))
     have q30 := Grains.Proof.pre_pos _ 500 _ q29 Grains.Proof.eps_pos
     let q31 : ℝ := Nat.cast (Scale.T P.s)
     have q32 := RankCircuits.Cash.Proof.preR q31 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q3 q14)
     have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
     let q34 := RankCircuits.Cash.Proof.pre q31 500 RankCircuits.Cash.Proof.eps
     have q35 := RankCircuits.Cash.Proof.preL q2 _ _ _ 5 (@RankCircuits.Cash.Proof.epsL ℝ q3 q34)
     have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q35 rfl
     let q37 := RankCircuits.Cash.Proof.pre q31 500 q14
     let q38 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q37
     let q39 := RankCircuits.Cash.Proof.pre q2 5 q34
     let q40 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q39
     have q41 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q33 q36 (@RankCircuits.Cash.Proof.aj ℝ q3 q38 q40)
     have q42 := RankCircuits.Cash.Proof.preR q31 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q3 q17)
     have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
     let q44 := RankCircuits.Cash.Proof.pre q31 500 q17
     let q45 := RankCircuits.Cash.Proof.node q38 q40
     have q46 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q44) q45
     have q47 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q43 q41 q46
     have q49 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Shape.vol (Catalog.Tok.shape t))
     let q50 := q31 ^ 500
     let q51 := RankCircuits.Cash.Proof.pre q50⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q3 q51) (@Eq.refl Bool true)
     have q53 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) (@RankCircuits.Cash.Proof.normAtom ℝ q3 (q50⁻¹)) q52
     have q54 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 1 q50) q53
     have q55 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q49 q54 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q57 := RankCircuits.Cash.Proof.pre (Shape.vol (Catalog.Tok.shape t)) 1 RankCircuits.Cash.Proof.eps
     let q58 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17
     have q59 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q57) q58
     let q60 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q51
     have q61 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q58 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q57)) q60
     have q62 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q55 (RankCircuits.Cash.Proof.normNeg _ _ _ q11 q56) (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q59 q61)
     have q63 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q62 (rate_high r ha)
     have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q42 rfl
     have q65 := RankCircuits.Cash.Proof.preR q31 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q3 q57)
     have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 rfl
     let q67 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q44
     let q68 := RankCircuits.Cash.Proof.pre q31 500 q57
     let q69 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q68
     have q70 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q64 q66 (@RankCircuits.Cash.Proof.aj ℝ q3 q67 q69)
     have q71 := @RankCircuits.Cash.Proof.preR ℝ _ q31 q51 RankCircuits.Cash.Proof.eps q51 500 (@RankCircuits.Cash.Proof.epsR ℝ q3 q51)
     have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 (@Eq.refl Bool true)
     let q73 := RankCircuits.Cash.Proof.pre q31 500 q51
     let q74 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q73
     have q75 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q67 q69) q74
     have q76 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q70 q72 q75
     have q77 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q63 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q30 rfl) q76
     have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q31 _ _ _ 2 1 q4) rfl
     have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q31 _ _ _ 1 1 q4) rfl
     have q80 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q31 _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q31)) q79
     have q81 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q80 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q31) q78
     have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q31 _ _ _ 3 3 q4) rfl
     have q83 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q81 q82
     have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q31 _ _ _ 6 1 q4) rfl
     have q85 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q83 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q31) q84
     have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q31 _ _ _ 7 7 q4) rfl
     have q87 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q85 q86
     have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q31 _ _ _ 14 1 q4) rfl
     have q89 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q87 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q31) q88
     have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q31 _ _ _ 15 15 q4) rfl
     have q91 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q89 q90
     have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q31 _ _ _ 30 1 q4) rfl
     have q93 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q91 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q31) q92
     have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q31 _ _ _ 31 31 q4) rfl
     have q95 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q93 q94
     have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q31 _ _ _ 62 62 q4) rfl
     have q97 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q95 q96
     have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q31 _ _ _ 124 1 q4) rfl
     have q99 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q97 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q31) q98
     have q100 := RankCircuits.Cash.Proof.preB q31 _ _ _ 125 125 q4
     have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 rfl
     have q102 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q99 q101
     have q103 := RankCircuits.Cash.Proof.preB q31 _ _ _ 250 250 q4
     have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q103 rfl
     have q105 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q102 q104
     have q106 := RankCircuits.Cash.Proof.preL q31 _ _ _ 500 (@RankCircuits.Cash.Proof.epsL ℝ q3 q51)
     have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q106 rfl
     have q108 := @RankCircuits.Cash.Proof.ajs ℝ q3 q74 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q109 := Grains.Proof.invert q50 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q34) q60 q74 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q74) q105
       (@RankCircuits.Cash.Proof.normAtom ℝ q3 (q50⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q30 rfl) q107 q108
     have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q4 rfl
     have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q73) (@Eq.refl Bool true)
     have q112 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q73)
     have q113 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q110 q111 q112
     have q114 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q77 (RankCircuits.Cash.Proof.heqMul _ _ _ q109 q113) (@RankCircuits.Cash.Proof.both ℝ _ _ q74 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q73 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
     have q115 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q69
     have q116 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q117 := @RankCircuits.Cash.Proof.right0 ℝ _ q67 q69 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q44) RankCircuits.Cash.Proof.z q69 q116 (@RankCircuits.Cash.Proof.azl ℝ q3 q69)
     have q118 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q117 q115
     have q119 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q69) q45
     have q120 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q118 q119
     have q122 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q123 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q57)
     have q124 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q49 q122) q123
     have q125 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q124 (Good.vol (Cabinet.Visible.good ha))
     have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q65 rfl
     have q127 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q3 q34)
     have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q127 rfl
     let q129 := RankCircuits.Cash.Proof.pre q2 1 q34
     let q130 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q129
     have q131 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q68) q130
     have q132 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q126 q128 q131
     have q133 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q125 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q30 rfl) q132
     have q135 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q136 := @RankCircuits.Cash.Proof.ajs ℝ q3 q60 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
     have q137 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q54 (RankCircuits.Cash.Proof.normNeg _ _ _ q12 q135) q136
     have q138 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q137 (err r ha)
     have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q32 rfl
     have q140 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q37) q74
     have q141 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q139 q72 q140
     have q142 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q138 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q30 rfl) q141
     have q143 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q142 (RankCircuits.Cash.Proof.heqMul _ _ _ q109 q113) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ q74 _ _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q73 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q144 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q145 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q146 := RankCircuits.Cash.Proof.node q40 q130
     have q147 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q145 (@RankCircuits.Cash.Proof.azl ℝ q3 q146)
     have q148 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q146
     have q149 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q144 q147 q148
     have q151 := Grains.Proof.step _ _ _ q28 (@Grains.Proof.head q2 q31 1000000 _ (@Grains.Proof.tail _ q2 64 _ q27)) 500 500 _ 0 _ _ (Grains.Proof.nil q31) rfl
     have q152 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q25 q26) (Grains.Proof.head _ _ _ _ q27) 1 5 _ 4 q34 q34 q151 rfl
     have q153 := Grains.Proof.step _ _ _ q25 q26 0 0 _ 256 q129 q39 q152 rfl
     have q154 := Grains.Proof.step _ _ _ q24 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 8192 q129 q39 q153 rfl
     have q155 := Grains.Proof.step _ _ _ q23 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 262144 q129 q39 q154 rfl
     have q156 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q22 0 0 _ 262144 q129 q39 q155 rfl
     let q157 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q39
     have q158 := Grains.Proof.repay 1000000 262144 13 q129 q39 (RankCircuits.Cash.Proof.node q157 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q129))
       (Grains.Proof.b_one 1000000 rfl) q156 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q159 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q39) rfl
     have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q129) rfl
     let q162 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q129
     have q163 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q39) q162
     have q164 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q160 q161 q163
     have q165 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q158 q159 q164
     have q166 := Grains.Proof.step _ _ _ q28 (@Grains.Proof.head q2 q31 1000000 _ (@Grains.Proof.tail _ q2 64 _ q27)) 0 500 _ 500 _ _ (Grains.Proof.nil q31) rfl
     have q167 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q25 q26) (Grains.Proof.head _ _ _ _ q27) 0 5 _ 500000005 RankCircuits.Cash.Proof.eps q34 q166 rfl
     have q168 := Grains.Proof.step _ _ _ q25 q26 0 0 _ 32000000320 RankCircuits.Cash.Proof.eps q39 q167 rfl
     have q169 := Grains.Proof.step _ _ _ q24 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 1024000010240 RankCircuits.Cash.Proof.eps q39 q168 rfl
     have q170 := Grains.Proof.step _ _ _ q23 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 32768000327680 RankCircuits.Cash.Proof.eps q39 q169 rfl
     have q171 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q22 0 0 _ 32768000327680 RankCircuits.Cash.Proof.eps q39 q170 rfl
     have q172 := Grains.Proof.repay 1000000 32768000327680 13 RankCircuits.Cash.Proof.eps q39 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
       ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q157) (Grains.Proof.b_one 1000000 rfl) q171 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q157)
     have q173 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 2, 0⟩) q4 rfl
     have q175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q39) rfl
     have q176 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q39)
     have q177 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q174 q175 q176
     have q178 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q172 q173 q177
     have q179 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q39 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     let q180 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q39
     have q181 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q179 (@RankCircuits.Cash.Proof.aj ℝ q3 q180 q162)
     have q182 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q180 q162)
     have q183 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q181 q182
     have q184 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q165 q178 q183
     have q185 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _
       (Grains.Proof.pre_pos _ 5 _ q28 q30) rfl
     have q186 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q39 (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨999999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
     have q187 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q186 (@RankCircuits.Cash.Proof.aj ℝ q3 q157 q162)
     have q188 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q157 q162)
     have q189 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q187 q188
     have q190 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q184 q185 q189
     have q192 := fun (q1 : ¬(μ.tag t).rate + (μ.tag t).err ≤ q2 ^ 5) => have q21 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q20 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q48 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q21 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q30 rfl) q47 :);
       have q121 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q48 q114 q120 :);
       have q134 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q121 q133 (@RankCircuits.Cash.Proof.both ℝ _ _ q45 _ q130 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ q69 _ _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q68 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.left1 ℝ _ q38 q40 q130 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q40 q130)
       (@RankCircuits.Cash.Proof.aj ℝ _ q38 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q150 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q134 q143 q149 :);
       have q191 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q150 q190 (@RankCircuits.Cash.Proof.both ℝ _ _ q146 _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _
       (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.both ℝ _ q40 q130 q157 q162 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q39 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q129 _ _ (@Eq.refl Bool true))
       (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q191 :)
     exact Classical.byContradiction q192)
  | aux i =>
    change P.rate (.aux i) + P.s.dust ≤ _
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : ℝ := Nat.cast P.s.M
     let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q4 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
     have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q4) rfl
     have q6 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q5
     have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q4) rfl
     have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q4) rfl
     have q9 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q6 q7) (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q8
     have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre q2 5 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q11 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (P.rate (Catalog.Slot.aux i))
     let q12 := Scale.H P.s
     have q13 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q11 (@RankCircuits.Cash.Proof.normAtom ℝ q3 (q12⁻¹)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q14 := RankCircuits.Cash.Proof.pre q12⁻¹ 1 RankCircuits.Cash.Proof.eps
     let q15 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14
     let q16 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 5 RankCircuits.Cash.Proof.eps)
     let q17 := RankCircuits.Cash.Proof.pre (P.rate (Catalog.Slot.aux i)) 1 RankCircuits.Cash.Proof.eps
     have q18 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (RankCircuits.Cash.Proof.node q15 q16)
     have q19 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q15 q16) q18
     have q20 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q13 (RankCircuits.Cash.Proof.normNeg _ _ _ q9 q10) q19
     have q22 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q23 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q22
     have q24 := Grains.Proof.lower _ _ _ q23 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q25 := Grains.Proof.lower _ _ _ q24 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q26 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q27 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q28 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q25 q26) (Grains.Proof.head _ _ _ _ q27)
     have q29 := Grains.Proof.lower _ _ _ q28 (@Grains.Proof.head q2 _ 1000000 _ (@Grains.Proof.tail _ q2 64 _ q27))
     have q30 := Grains.Proof.lower _ _ _ q29 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q2 _ 1000000 _ (@Grains.Proof.tail _ q2 64 _ q27)))
     have q31 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q2 _ 1000000 _ (@Grains.Proof.tail _ q2 64 _ q27)))
     have q32 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q2 _ 1000000 _ (@Grains.Proof.tail _ q2 64 _ q27)))
     have q33 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q30 q31) (Grains.Proof.head _ _ _ _ q32)
     have q34 := Grains.Proof.pre_pos _ 1 _ q33 Grains.Proof.eps_pos
     have q35 := RankCircuits.Cash.Proof.preR q12 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q14)
     have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
     let q37 := RankCircuits.Cash.Proof.pre q12 1 RankCircuits.Cash.Proof.eps
     have q38 := RankCircuits.Cash.Proof.preL q2 _ _ _ 5 (@RankCircuits.Cash.Proof.epsL ℝ q3 q37)
     have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q38 rfl
     let q40 := RankCircuits.Cash.Proof.pre q12 1 q14
     let q41 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q40
     let q42 := RankCircuits.Cash.Proof.pre q2 5 q37
     let q43 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q42
     have q44 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q36 q39 (@RankCircuits.Cash.Proof.ajs ℝ q3 q41 q43)
     have q45 := RankCircuits.Cash.Proof.preR q12 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q17)
     have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
     let q47 := RankCircuits.Cash.Proof.pre q12 1 q17
     have q48 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47) (RankCircuits.Cash.Proof.node q43 q41)
     have q49 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q46 q44 q48
     have q51 := RankCircuits.Cash.Proof.preL q12 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q3 q14)
     have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
     have q53 := @RankCircuits.Cash.Proof.ajs ℝ q3 q41 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q54 := Grains.Proof.invert q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q37) q15 q41 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q41)
       (@RankCircuits.Cash.Proof.normAtom ℝ q3 q12) (@RankCircuits.Cash.Proof.normAtom ℝ q3 (q12⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q34 rfl) q52 q53
     have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q4 rfl
     have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q40) (@Eq.refl Bool true)
     have q57 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
     have q58 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q55 q56 q57
     have q60 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q61 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 4 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
     have q62 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q6 q7) (RankCircuits.Cash.Proof.normNeg _ _ _ q11 q60) q61
     have q63 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q62 (rate_le P (Catalog.Slot.aux i))
     have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q45 rfl
     have q65 := RankCircuits.Cash.Proof.preL q2 _ _ _ 4 (@RankCircuits.Cash.Proof.epsL ℝ q3 q37)
     have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 rfl
     let q67 := RankCircuits.Cash.Proof.pre q2 4 q37
     have q68 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q67) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q47)
     have q69 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q66 q64 q68
     have q70 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q63 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q34 rfl) q69
     have q72 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q30 q31) (Grains.Proof.head _ _ _ _ q32) 1 1 _ 0 _ _ (Grains.Proof.nil q12) rfl
     have q73 := Grains.Proof.step _ _ _ q30 q31 0 0 _ 0 q37 q37 q72 rfl
     have q74 := Grains.Proof.step _ _ _ q29 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q2 _ 1000000 _ (@Grains.Proof.tail _ q2 64 _ q27))) 0 0 _ 0 q37 q37 q73 rfl
     have q75 := Grains.Proof.step _ _ _ q28 (@Grains.Proof.head q2 _ 1000000 _ (@Grains.Proof.tail _ q2 64 _ q27)) 0 0 _ 0 q37 q37 q74 rfl
     have q76 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q25 q26) (Grains.Proof.head _ _ _ _ q27) 4 5 _ 1 q37 q37 q75 rfl
     have q77 := Grains.Proof.step _ _ _ q25 q26 0 0 _ 64 q67 q42 q76 rfl
     have q78 := Grains.Proof.step _ _ _ q24 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2048 q67 q42 q77 rfl
     have q79 := Grains.Proof.step _ _ _ q23 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65536 q67 q42 q78 rfl
     have q80 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q22 0 0 _ 65536 q67 q42 q79 rfl
     let q81 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q42
     have q82 := Grains.Proof.repay 1000000 65536 13 q67 q42 (RankCircuits.Cash.Proof.node q81 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q67))
       (Grains.Proof.b_one 1000000 rfl) q80 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q83 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q42) rfl
     have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q67) rfl
     let q86 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q42
     let q87 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q67
     have q88 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q84 q85 (@RankCircuits.Cash.Proof.aj ℝ q3 q86 q87)
     have q89 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q82 q83 q88
     have q90 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q30 q31) (Grains.Proof.head _ _ _ _ q32) 0 1 _ 1 _ _ (Grains.Proof.nil q12) rfl
     have q91 := Grains.Proof.step _ _ _ q30 q31 0 0 _ 1000000 RankCircuits.Cash.Proof.eps q37 q90 rfl
     have q92 := Grains.Proof.step _ _ _ q29 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q2 _ 1000000 _ (@Grains.Proof.tail _ q2 64 _ q27))) 0 0 _ 1000000000000 RankCircuits.Cash.Proof.eps q37 q91 rfl
     have q93 := Grains.Proof.step _ _ _ q28 (@Grains.Proof.head q2 _ 1000000 _ (@Grains.Proof.tail _ q2 64 _ q27)) 0 0 _ 1000000000000000000 RankCircuits.Cash.Proof.eps q37 q92 rfl
     have q94 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q25 q26) (Grains.Proof.head _ _ _ _ q27) 0 5 _ 1000000000000000000000005 RankCircuits.Cash.Proof.eps q37 q93 rfl
     have q95 := Grains.Proof.step _ _ _ q25 q26 0 0 _ 64000000000000000000000320 RankCircuits.Cash.Proof.eps q42 q94 rfl
     have q96 := Grains.Proof.step _ _ _ q24 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
       (Scale.grain P.s))))) 0 0 _ 2048000000000000000000010240 RankCircuits.Cash.Proof.eps q42 q95 rfl
     have q97 := Grains.Proof.step _ _ _ q23 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65536000000000000000000327680 RankCircuits.Cash.Proof.eps q42 q96 rfl
     have q98 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q22 0 0 _ 65536000000000000000000327680 RankCircuits.Cash.Proof.eps q42 q97 rfl
     have q99 := Grains.Proof.repay 1000000 65536000000000000000000327680 13 RankCircuits.Cash.Proof.eps q42 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
       ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q81) (Grains.Proof.b_one 1000000 rfl) q98 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q81)
     have q100 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q86
     have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 1, 0⟩) q4 rfl
     have q102 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q101 q84 q100
     have q103 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q99 q83 q102
     have q104 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q42 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     let q105 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q42
     have q106 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q105
     have q107 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q104 q106
     have q108 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q105) q87
     have q109 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q107 q108
     have q110 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q89 q103 q109
     have q111 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _
       (Grains.Proof.pre_pos _ 5 _ q28 q34) rfl
     have q112 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q81
     have q113 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q42 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
     have q114 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q113 q112
     have q115 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q81) q87
     have q116 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q114 q115
     have q117 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q110 q111 q116
     have q119 := fun (q1 : ¬P.rate (Catalog.Slot.aux i) + Scale.dust P.s ≤ q2 ^ 5) => have q21 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q20 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q50 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q21 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q34 rfl) q49 :); have q59 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q50
       (RankCircuits.Cash.Proof.heqMul _ _ _ q54 q58) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q43 q41 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q43 _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q40 _ _
       (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q71 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q59 q70
       (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q47 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q118 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q71 q117 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q87 _ _ _
       (@RankCircuits.Cash.Proof.both ℝ _ _ q43 _ q81 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q42 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _))
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q67 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q118 :)
     exact Classical.byContradiction q119)

theorem total_le (h : C.Fits l) :
    (l.map μ.play.slot).total wrate + (l.map μ.play.slot).total werr ≤
      l.size * (P.s.M : ℝ)^5 := by
  rw [← SlotList.total_add,SlotList.total_map]
  exact SlotList.total_bound fun i => r.slot_le _ (h i)

set_option maxHeartbeats 4000000 in
/-- Hence diagonal absorption on each visible token. -/
theorem diag (ht : C.Visible t) :
    x.w.q.diff (.single P.W (μ.port t)) (.single P.W (μ.port t)) ≤
      (μ.tag t).rate + t.shape.vol / (P.s.G : ℝ)^60 + 1 / (P.s.T : ℝ)^400 := by
  refine (x.sound.diag _ (r.plenty ht).hero ht.good.vol ?_).trans ?_

  · exact Rich.has (s := d) (fun _ => r.plenty ht)
      (by rw [SlotList.size_ofFamily,Fintype.card_fin]; (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                         have q3 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                                         let q4 : ℝ := Nat.cast (Scale.T P.s)
                                                         have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q3) rfl
                                                         have q6 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q5
                                                         have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 2 q3) rfl
                                                         have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 4 4 q3) rfl
                                                         have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q6 q7) q8
                                                         have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 8 1 q3) rfl
                                                         have q11 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q9 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) q10
                                                         have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 9 9 q3) rfl
                                                         have q13 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q11 q12
                                                         have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 18 18 q3) rfl
                                                         have q15 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q13 q14
                                                         have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 36 1 q3) rfl
                                                         have q17 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q15 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) q16
                                                         have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 37 37 q3) rfl
                                                         have q19 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q17 q18
                                                         have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 74 1 q3) rfl
                                                         have q21 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q19 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) q20
                                                         have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 75 75 q3) rfl
                                                         have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q21 q22
                                                         have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 150 150 q3) rfl
                                                         have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
                                                         let q26 := RankCircuits.Cash.Proof.pre q4 300 RankCircuits.Cash.Proof.eps
                                                         have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 d) (RankCircuits.Cash.Proof.normNeg _ _ _ q25 q27) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                         have q29 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q28 (deep r)
                                                         have q30 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q31 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 d) q30
                                                         have q32 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                                           (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps))
                                                         have q33 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 3) q31 q32
                                                         have q36 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                         have q37 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q36
                                                         have q38 := Grains.Proof.lower _ _ _ q37 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                         have q39 := Grains.Proof.lower _ _ _ q38 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                         have q40 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                         have q41 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                         have q42 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q39 q40) (Grains.Proof.head _ _ _ _ q41)
                                                         have q43 := Grains.Proof.step _ _ _ q42 (@Grains.Proof.head _ q4 1000000 _ (@Grains.Proof.tail _ _ 64 _ q41)) 0 300 _ 300 _ _ (Grains.Proof.nil q4) rfl
                                                         have q44 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q39 q40) (Grains.Proof.head _ _ _ _ q41) 0 0 _ 300000000 RankCircuits.Cash.Proof.eps q26 q43 rfl
                                                         have q45 := Grains.Proof.step _ _ _ q39 q40 0 0 _ 19200000000 RankCircuits.Cash.Proof.eps q26 q44 rfl
                                                         have q46 := Grains.Proof.step _ _ _ q38 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                           (Scale.grain P.s))))) 0 0 _ 614400000000 RankCircuits.Cash.Proof.eps q26 q45 rfl
                                                         have q47 := Grains.Proof.step _ _ _ q37 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                           (Scale.grain P.s)))) 0 0 _ 19660800000000 RankCircuits.Cash.Proof.eps q26 q46 rfl
                                                         have q48 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _
                                                           (@Scale.grain _))) 0 0 _ 19660800000000 RankCircuits.Cash.Proof.eps q26 q47 rfl
                                                         let q49 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26
                                                         have q50 := Grains.Proof.repay 1000000 19660800000000 13 RankCircuits.Cash.Proof.eps q26 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                           ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q49) (Grains.Proof.b_one 1000000 rfl) q48 rfl
                                                           (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                         have q51 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                         have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                           (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 3, 0⟩) q3 rfl
                                                         have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                           (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q26) rfl
                                                         have q54 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                           ⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q26)
                                                         have q55 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q52 q53 q54
                                                         have q56 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q50 q51 q55
                                                         have q57 := Grains.Proof.lower _ _ _ q42 (@Grains.Proof.head _ q4 1000000 _ (@Grains.Proof.tail _ _ 64 _ q41))
                                                         have q58 := Grains.Proof.pre_pos _ 300 _ q57 Grains.Proof.eps_pos
                                                         have q59 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q58 rfl
                                                         have q60 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ RankCircuits.Cash.Proof.eps) q49
                                                         have q61 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q26 (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                           (⟨999999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                                         have q62 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q56 q59 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q61 q60)
                                                         have q64 := fun (q1 : ¬Nat.cast 3 ≤ d) => have q34 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q33 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                           have q35 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q29 q34 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) q30
                                                           (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q63 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q35 q62
                                                           (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q49 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q26 _ _ rfl)
                                                           (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q63 :)
                                                         exact Classical.byContradiction q64))
  · change (μ.tag t).rate + P.s.G * ((μ.tag t).err + P.s.fee t.shape.vol) ≤ _
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := (μ.tag t).rate
     let q3 : ℝ := Nat.cast P.s.G
     let q4 := Shape.vol (Catalog.Tok.shape t)
     let q5 := q3 * ((μ.tag t).err + Scale.fee P.s q4)
     let q6 := q3 ^ 60
     let q7 : ℝ := Nat.cast (Scale.T P.s)
     let q8 := q7 ^ 400
     have q9 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q10 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q9
     have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q12 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q13 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q14 := Grains.Proof.pre_pos _ 63 _ (Grains.Proof.lower _ _ _ q12 q13) Grains.Proof.eps_pos
     let q15 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q16 := @RankCircuits.Cash.Proof.certify _ q15 RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q4) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
       (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@Shape.vol_nonneg P.g (Catalog.Tok.shape t))
     have q17 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q18 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.head _ _ _ _ q17)
     have q19 := Grains.Proof.lower _ _ _ q18 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q17))
     have q20 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head q7 _ 1000000 _ (@Grains.Proof.tail _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q17)))
     have q21 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail q7 _ 1000000 _ (@Grains.Proof.tail _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q17)))
     have q22 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail q7 _ 1000000 _ (@Grains.Proof.tail _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q17)))
     let q23 := Scale.H P.s
     have q24 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q20 q21) (Grains.Proof.head _ _ _ _ q22) 1 1 _ 0 _ _ (Grains.Proof.nil q23) rfl
     let q25 := RankCircuits.Cash.Proof.pre q23 1 RankCircuits.Cash.Proof.eps
     have q26 := Grains.Proof.step _ _ _ q20 q21 0 0 _ 0 q25 q25 q24 rfl
     have q27 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head q7 _ 1000000 _ (@Grains.Proof.tail _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q17))) 0 0 _ 0 q25 q25 q26 rfl
     have q28 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q17)) 500 500 _ 0 q25 q25 q27 rfl
     let q29 := RankCircuits.Cash.Proof.pre q7 500 q25
     have q30 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.head _ _ _ _ q17) 0 0 _ 0 q29 q29 q28 rfl
     have q31 := Grains.Proof.step _ _ _ q12 q13 0 3 _ 3 q29 q29 q30 rfl
     let q32 := RankCircuits.Cash.Proof.pre q3 3 q29
     have q33 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 96 q29 q32 q31 rfl
     have q34 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 3072 q29 q32 q33 rfl
     have q35 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q9 0 0 _ 3072 q29 q32 q34 rfl
     let q36 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32
     have q37 := Grains.Proof.repay 1000000 3072 13 q29 q32 (RankCircuits.Cash.Proof.node q36 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q29))
       (Grains.Proof.b_one 1000000 rfl) q35 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q38 := @RankCircuits.Cash.Proof.hpos ℝ q15 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q32) rfl
     have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q29) rfl
     let q41 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q29
     have q42 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q32) q41
     have q43 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q39 q40 q42
     have q44 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q37 q38 q43
     have q45 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q20 q21) (Grains.Proof.head _ _ _ _ q22)
     have q46 := Grains.Proof.pre_pos _ 1 _ q45 Grains.Proof.eps_pos
     have q47 := Grains.Proof.pre_pos _ 3 _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.pre_pos _ 500 _ q19 q46)
     have q48 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q47 rfl
     have q49 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 q32 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
     have q50 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q49 (@RankCircuits.Cash.Proof.aj ℝ q15 q36 q41)
     have q51 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q44 q48 q50
     let q52 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
     have q53 := RankCircuits.Cash.Proof.preR q23 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q52)
     have q54 := RankCircuits.Cash.Proof.preR q3 _ _ _ 3 (RankCircuits.Cash.Proof.preR q7 _ _ _ 500 q53)
     have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
     have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q7 _ _ _ 500 q53) rfl
     let q57 := RankCircuits.Cash.Proof.pre q23 1 q52
     let q58 := RankCircuits.Cash.Proof.pre q7 500 q57
     let q59 := RankCircuits.Cash.Proof.pre q3 3 q58
     have q60 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q59) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q58)
     have q61 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q55 q56 q60
     have q62 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q16 q51 q61
     have q63 := Grains.Proof.pre_pos _ 400 _ q19 Grains.Proof.eps_pos
     have q64 := Grains.Proof.pre_pos _ 61 _ (Grains.Proof.lower _ _ _ q12 q13) Grains.Proof.eps_pos
     have q65 := @RankCircuits.Cash.Proof.normAtom ℝ q15 ((μ.tag t).err)
     let q66 := q3 ^ 64
     let q67 := RankCircuits.Cash.Proof.pre q66⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q68 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q67)
     have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 (@Eq.refl Bool true)
     have q70 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q66⁻¹)) q69
     have q71 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q15 q4 q66) q70
     have q72 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q23⁻¹)) q71 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q73 := RankCircuits.Cash.Proof.normAdd _ (Scale.dust P.s + q4 / q66) _ _ _ q65 q72 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     let q74 := RankCircuits.Cash.Proof.pre q23⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q75 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q74)
     have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q75 rfl
     let q77 := RankCircuits.Cash.Proof.pre (μ.tag t).err 1 RankCircuits.Cash.Proof.eps
     have q78 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q77)
     have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q78 rfl
     let q80 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 q74)
     let q81 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 q77)
     have q82 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q76 q79 (@RankCircuits.Cash.Proof.ajs ℝ q15 q80 q81)
     let q83 := RankCircuits.Cash.Proof.pre q4 1 q67
     have q84 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q83)
     have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 (@Eq.refl Bool true)
     have q86 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.node q81 q80) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 q83))
     have q87 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q82 q85 q86
     have q88 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) q73 q87
     have q89 := RankCircuits.Cash.Proof.normAdd _ q5 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q2) q88 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     let q90 := RankCircuits.Cash.Proof.pre q6⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q91 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q90)
     have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 (@Eq.refl Bool true)
     have q93 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q6⁻¹)) q92
     have q94 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q15 q4 q6) q93
     have q95 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q2) q94 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q96 := RankCircuits.Cash.Proof.pre q8⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q96) (@Eq.refl Bool true)
     have q98 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q15) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q8⁻¹)) q97
     have q99 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q15 1 q8) q98
     have q100 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q95 q99 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q102 := @RankCircuits.Cash.Proof.azl ℝ q15 RankCircuits.Cash.Proof.z
     have q103 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q96 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q104 := RankCircuits.Cash.Proof.pre q4 1 q90
     have q105 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q106 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q103 q105 q102
     have q107 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q101 q106 q102
     have q108 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q89 (RankCircuits.Cash.Proof.normNeg _ _ _ q100 q107) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q101
       (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.left1 ℝ _ q81 q80 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q80 _) (@RankCircuits.Cash.Proof.aj ℝ _ q81 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q110 := Grains.Proof.pre_pos _ 64 _ (Grains.Proof.lower _ _ _ q12 q13) Grains.Proof.eps_pos
     have q111 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q96 RankCircuits.Cash.Proof.eps q96 64 (@RankCircuits.Cash.Proof.epsR ℝ q15 q96)
     have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q111 (@Eq.refl Bool true)
     have q113 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q104 RankCircuits.Cash.Proof.eps q104 64 (@RankCircuits.Cash.Proof.epsR ℝ q15 q104)
     have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q113 (@Eq.refl Bool true)
     let q115 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q96)
     let q116 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q104)
     have q117 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q112 q114 (@RankCircuits.Cash.Proof.aj ℝ q15 q115 q116)
     have q118 := RankCircuits.Cash.Proof.preB q3 _ _ _ 1 64 (@RankCircuits.Cash.Proof.epsR ℝ q15 q74)
     have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q118 rfl
     let q120 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 65 q74)
     let q121 := RankCircuits.Cash.Proof.node q115 q116
     have q122 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q119 q117 (@RankCircuits.Cash.Proof.aj ℝ q15 q120 q121)
     have q123 := RankCircuits.Cash.Proof.preB q3 _ _ _ 1 64 (@RankCircuits.Cash.Proof.epsR ℝ q15 q77)
     have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q123 rfl
     let q125 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 65 q77)
     let q126 := RankCircuits.Cash.Proof.node q120 q121
     have q127 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q124 q122 (@RankCircuits.Cash.Proof.aj ℝ q15 q125 q126)
     have q128 := @RankCircuits.Cash.Proof.preB ℝ _ q3 q83 RankCircuits.Cash.Proof.eps q83 1 64 (@RankCircuits.Cash.Proof.epsR ℝ q15 q83)
     have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q128 (@Eq.refl Bool true)
     let q130 := RankCircuits.Cash.Proof.pre q3 65 q83
     have q131 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q130) (RankCircuits.Cash.Proof.node q125 q126)
     have q132 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q129 q127 q131
     have q134 := @RankCircuits.Cash.Proof.epsL ℝ q15 RankCircuits.Cash.Proof.eps
     have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q134) rfl
     have q136 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3)) q135
     have q137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q134) rfl
     have q138 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q136 q137
     have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 4 q134) rfl
     have q140 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q138 q139
     have q141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 8 8 q134) rfl
     have q142 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q140 q141
     have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 16 16 q134) rfl
     have q144 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q142 q143
     have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 32 32 q134) rfl
     have q146 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q144 q145
     have q147 := RankCircuits.Cash.Proof.preL q3 _ _ _ 64 (@RankCircuits.Cash.Proof.epsL ℝ q15 q67)
     have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q147 rfl
     have q149 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q67)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q150 := Grains.Proof.invert _ _ _ _ _ q146 (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q66⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q110 rfl) q148 q149
     have q151 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q67 RankCircuits.Cash.Proof.eps q67 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q67)
     have q152 := @RankCircuits.Cash.Proof.preB ℝ _ q3 q67 q52 q83 64 1 q151
     have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q152 (@Eq.refl Bool true)
     let q154 := RankCircuits.Cash.Proof.pre q3 1 q52
     have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q154) (@Eq.refl Bool true)
     have q156 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q154) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q130)
     have q157 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q155 q153 q156
     have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q3 q96 q25 _ 64 (@RankCircuits.Cash.Proof.preR ℝ _ q23 q96 _ q96 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q96))) rfl
     have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q3 q104 q25 _ 64 (@RankCircuits.Cash.Proof.preR ℝ _ q23 q104 _ q104 1
       (@RankCircuits.Cash.Proof.epsR ℝ q15 q104))) rfl
     let q161 := RankCircuits.Cash.Proof.pre q23 1 q96
     let q162 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q161)
     let q163 := RankCircuits.Cash.Proof.pre q23 1 q104
     let q164 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q163)
     have q165 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q159 q160 (@RankCircuits.Cash.Proof.aj ℝ q15 q162 q164)
     have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q3 q74 q25 _ 65 (@RankCircuits.Cash.Proof.preR ℝ _ q23 q74 _ q74 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q74))) rfl
     let q167 := RankCircuits.Cash.Proof.pre q23 1 q74
     let q168 := RankCircuits.Cash.Proof.pre q3 65 q167
     let q169 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q168
     let q170 := RankCircuits.Cash.Proof.node q162 q164
     have q171 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q166 q165 (@RankCircuits.Cash.Proof.aj ℝ q15 q169 q170)
     have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q3 q77 q25 _ 65 (@RankCircuits.Cash.Proof.preR ℝ _ q23 q77 _ q77 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q77))) rfl
     let q173 := RankCircuits.Cash.Proof.pre q23 1 q77
     let q174 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 65 q173)
     let q175 := RankCircuits.Cash.Proof.node q169 q170
     have q176 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q172 q171 (@RankCircuits.Cash.Proof.ajs ℝ q15 q174 q175)
     have q177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 1 q53) rfl
     let q178 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 q57)
     have q179 := @RankCircuits.Cash.Proof.ajs ℝ q15 q178 (RankCircuits.Cash.Proof.node q175 q174)
     have q180 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q177 q176 q179
     have q182 := @RankCircuits.Cash.Proof.epsL ℝ q15 (RankCircuits.Cash.Proof.pre q3 65 RankCircuits.Cash.Proof.eps)
     have q183 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q182 rfl
     have q184 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q167 RankCircuits.Cash.Proof.eps q167 65 (@RankCircuits.Cash.Proof.epsR ℝ q15 q167)
     have q185 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q184 (@Eq.refl Bool true)
     let q186 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 65 RankCircuits.Cash.Proof.eps)
     let q187 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q168
     have q188 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q183 q185 (@RankCircuits.Cash.Proof.ajs ℝ q15 q186 q187)
     have q189 := RankCircuits.Cash.Proof.preL q23 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q74)
     have q190 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q189 rfl
     have q191 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q167) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q192 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q23) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q23⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q46 rfl) q190 q191
     have q193 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q168 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q194 := @RankCircuits.Cash.Proof.left0 ℝ _ q169 q170 q187 RankCircuits.Cash.Proof.z q170 q193 (@RankCircuits.Cash.Proof.azl ℝ q15 q170)
     have q195 := @RankCircuits.Cash.Proof.left0 ℝ _ q175 q174 q187 q170 (RankCircuits.Cash.Proof.node q170 q174) q194 (@RankCircuits.Cash.Proof.aj ℝ q15 q170 q174)
     have q196 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q170 q174) (RankCircuits.Cash.Proof.node q178 q186)
     have q197 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q195 (@RankCircuits.Cash.Proof.aj ℝ q15 q178 q186) q196
     have q199 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q161 RankCircuits.Cash.Proof.eps q161 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q161)
     let q200 := RankCircuits.Cash.Proof.pre q7 400 RankCircuits.Cash.Proof.eps
     let q201 := RankCircuits.Cash.Proof.pre q7 400 q161
     have q202 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q161 q200 q201 64 q199
     have q203 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q202 (@Eq.refl Bool true)
     have q204 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q163 RankCircuits.Cash.Proof.eps q163 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q163)
     let q205 := RankCircuits.Cash.Proof.pre q7 400 q163
     have q206 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q163 q200 q205 64 q204
     have q207 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q206 (@Eq.refl Bool true)
     have q208 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q203 q207 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q209 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q173 RankCircuits.Cash.Proof.eps q173 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q173)
     let q210 := RankCircuits.Cash.Proof.pre q7 400 q173
     have q211 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q173 q200 q210 65 q209
     have q212 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q211 (@Eq.refl Bool true)
     have q213 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q208 q212 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q214 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q57 RankCircuits.Cash.Proof.eps q57 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q57)
     let q215 := RankCircuits.Cash.Proof.pre q7 400 q57
     have q216 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q57 q200 q215 1 q214
     have q217 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q216 (@Eq.refl Bool true)
     have q218 := RankCircuits.Cash.Proof.preL q3 _ _ _ 65 (@RankCircuits.Cash.Proof.epsL ℝ q15 q200)
     have q219 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q218 rfl
     let q220 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 q215)
     let q221 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 65 q200)
     have q222 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q217 q219 (@RankCircuits.Cash.Proof.aj ℝ q15 q220 q221)
     have q223 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q213 q222 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 1 q134) rfl
     have q226 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q134) rfl
     have q227 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q7 _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q7)) q226
     have q228 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q227 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q7) q225
     have q229 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 3 3 q134) rfl
     have q230 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q228 q229
     have q231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 6 6 q134) rfl
     have q232 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q230 q231
     have q233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 12 12 q134) rfl
     have q234 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q232 q233
     have q235 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 24 1 q134) rfl
     have q236 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q234 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q7) q235
     have q237 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 25 25 q134) rfl
     have q238 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q236 q237
     have q239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 50 50 q134) rfl
     have q240 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q238 q239
     have q241 := RankCircuits.Cash.Proof.preB q7 _ _ _ 100 100 q134
     have q242 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q241 rfl
     have q243 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q240 q242
     have q244 := RankCircuits.Cash.Proof.preB q7 _ _ _ 200 200 q134
     have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q244 rfl
     have q246 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q243 q245
     have q247 := RankCircuits.Cash.Proof.preL q7 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q15 q96)
     have q248 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q247 rfl
     have q249 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 400 q96)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q250 := Grains.Proof.invert _ _ _ _ _ q246 (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q8⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q63 rfl) q248 q249
     have q251 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 _ q25 q201 64 (@RankCircuits.Cash.Proof.preL ℝ _ q7 q96 q25 q161 400
       (@RankCircuits.Cash.Proof.preR ℝ _ q23 q96 _ q96 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q96)))) rfl
     let q252 := RankCircuits.Cash.Proof.pre q3 64 q25
     have q253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q252) (@Eq.refl Bool true)
     let q254 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q252
     let q255 := RankCircuits.Cash.Proof.pre q3 64 q201
     have q256 := @RankCircuits.Cash.Proof.ajs ℝ q15 q254 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q255)
     have q257 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q253 q251 q256
     have q258 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q255 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q259 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q205)
     have q260 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q258 (@RankCircuits.Cash.Proof.azl ℝ q15 q259)
     let q261 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 65 q210)
     have q262 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q260 (@RankCircuits.Cash.Proof.aj ℝ q15 q259 q261)
     let q263 := RankCircuits.Cash.Proof.node q220 q254
     have q264 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q15 q220 q254) (@RankCircuits.Cash.Proof.aj ℝ q15 q263 q221)
     have q265 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q259 q261) (RankCircuits.Cash.Proof.node q263 q221)
     have q266 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q262 q264 q265
     have q268 := Grains.Proof.pre_pos _ 60 _ (Grains.Proof.lower _ _ _ q12 q13) Grains.Proof.eps_pos
     have q269 := @RankCircuits.Cash.Proof.preB ℝ _ q3 q205 RankCircuits.Cash.Proof.eps q205 64 60 (@RankCircuits.Cash.Proof.epsR ℝ q15 q205)
     have q270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q269 (@Eq.refl Bool true)
     have q271 := @RankCircuits.Cash.Proof.preB ℝ _ q3 q210 RankCircuits.Cash.Proof.eps q210 65 60 (@RankCircuits.Cash.Proof.epsR ℝ q15 q210)
     have q272 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q271 (@Eq.refl Bool true)
     let q273 := RankCircuits.Cash.Proof.pre q3 124 q205
     let q274 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 125 q210)
     have q275 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q273) q274
     have q276 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q270 q272 q275
     have q277 := @RankCircuits.Cash.Proof.preB ℝ _ q3 q215 RankCircuits.Cash.Proof.eps q215 1 60 (@RankCircuits.Cash.Proof.epsR ℝ q15 q215)
     have q278 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q277 (@Eq.refl Bool true)
     have q279 := RankCircuits.Cash.Proof.preB q3 _ _ _ 64 60 (@RankCircuits.Cash.Proof.epsR ℝ q15 q25)
     have q280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q279 rfl
     let q281 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 61 q215)
     let q282 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 124 q25)
     have q283 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q278 q280 (@RankCircuits.Cash.Proof.ajs ℝ q15 q281 q282)
     have q284 := RankCircuits.Cash.Proof.preB q3 _ _ _ 65 60 (@RankCircuits.Cash.Proof.epsR ℝ q15 q200)
     have q285 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q284 rfl
     let q286 := RankCircuits.Cash.Proof.node q282 q281
     let q287 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 125 q200)
     have q288 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q283 q285 (@RankCircuits.Cash.Proof.aj ℝ q15 q286 q287)
     have q289 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q276 q288 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q291 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 3 q134) rfl
     have q292 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q134) rfl
     have q293 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q136 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) q292
     have q294 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q293 q291
     have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 1 q134) rfl
     have q296 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q294 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) q295
     have q297 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 7 7 q134) rfl
     have q298 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q296 q297
     have q299 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 14 1 q134) rfl
     have q300 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q298 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) q299
     have q301 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 15 15 q134) rfl
     have q302 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q300 q301
     have q303 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 30 30 q134) rfl
     have q304 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q302 q303
     have q305 := RankCircuits.Cash.Proof.preL q3 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q15 q90)
     have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q305 rfl
     have q307 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 60 q90)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q308 := Grains.Proof.invert _ _ _ _ _ q304 (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q6⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q268 rfl) q306 q307
     have q309 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q90 RankCircuits.Cash.Proof.eps q90 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q90)
     have q310 := @RankCircuits.Cash.Proof.preR ℝ _ q23 q90 q52 q104 1 q309
     have q311 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q90 q57 q163 400 q310
     have q312 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 60 64 q311) rfl
     let q313 := RankCircuits.Cash.Proof.pre q3 64 q215
     have q314 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q313) (@Eq.refl Bool true)
     let q315 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q313
     have q316 := @RankCircuits.Cash.Proof.ajs ℝ q15 q315 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q273)
     have q317 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q314 q312 q316
     have q319 := RankCircuits.Cash.Proof.preB q3 _ _ _ 61 63 (@RankCircuits.Cash.Proof.epsL ℝ q15 q25)
     have q320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q319 rfl
     have q321 := @RankCircuits.Cash.Proof.preL ℝ _ q3 RankCircuits.Cash.Proof.eps q215 q215 61 (@RankCircuits.Cash.Proof.epsL ℝ q15 q215)
     have q322 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q321 (@Eq.refl Bool true)
     have q323 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q320 q322 (@RankCircuits.Cash.Proof.aj ℝ q15 q282 q281)
     have q324 := RankCircuits.Cash.Proof.preB q3 _ _ _ 61 64 (@RankCircuits.Cash.Proof.epsL ℝ q15 q200)
     have q325 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q324 rfl
     have q326 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q325 q323 (@RankCircuits.Cash.Proof.ajs ℝ q15 q287 q286)
     have q327 := RankCircuits.Cash.Proof.preB q3 _ _ _ 61 3 (@RankCircuits.Cash.Proof.epsL ℝ q15 q215)
     have q328 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q327 rfl
     have q329 := @RankCircuits.Cash.Proof.preB ℝ _ q3 RankCircuits.Cash.Proof.eps q210 q210 61 64 (@RankCircuits.Cash.Proof.epsL ℝ q15 q210)
     have q330 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q329 (@Eq.refl Bool true)
     have q331 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q328 q330 (@RankCircuits.Cash.Proof.ajs ℝ q15 q315 q274)
     have q332 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q326 q331 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q334 := Grains.Proof.pre_pos _ 500 _ q19 Grains.Proof.eps_pos
     have q335 := RankCircuits.Cash.Proof.preR q7 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q15 q25)
     have q336 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 63 q335) rfl
     have q337 := RankCircuits.Cash.Proof.preB q7 _ _ _ 400 500 (@RankCircuits.Cash.Proof.epsR ℝ q15 q57)
     have q338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q337 rfl
     let q339 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 63 q29)
     let q340 := RankCircuits.Cash.Proof.pre q7 900 q57
     let q341 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q340
     have q342 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q336 q338 (@RankCircuits.Cash.Proof.ajs ℝ q15 q339 q341)
     have q343 := RankCircuits.Cash.Proof.preB q7 _ _ _ 400 500 q134
     have q344 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 64 q343) rfl
     let q345 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 (RankCircuits.Cash.Proof.pre q7 900 RankCircuits.Cash.Proof.eps))
     let q346 := RankCircuits.Cash.Proof.node q341 q339
     have q347 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q344 q342 (@RankCircuits.Cash.Proof.aj ℝ q15 q345 q346)
     have q348 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 3 q337) rfl
     have q349 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q3 q210 _ _ 64 (@RankCircuits.Cash.Proof.preB ℝ _ q7 q173 _ q173 400 500
       (@RankCircuits.Cash.Proof.epsR ℝ q15 q173))) rfl
     let q350 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 3 q340)
     let q351 := RankCircuits.Cash.Proof.pre q3 64 (RankCircuits.Cash.Proof.pre q7 900 q173)
     let q352 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q351
     have q353 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q348 q349 (@RankCircuits.Cash.Proof.ajs ℝ q15 q350 q352)
     have q354 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q347 q353 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q356 := q7 ^ 500
     let q357 := RankCircuits.Cash.Proof.pre q356⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q358 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q357) (@Eq.refl Bool true)
     have q359 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q15) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q356⁻¹)) q358
     have q360 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q15 1 q356) q359
     have q361 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q362 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q357
     have q363 := @RankCircuits.Cash.Proof.ajs ℝ q15 q362 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q77)
     have q364 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q360 (RankCircuits.Cash.Proof.normNeg _ _ _ q65 q361) q363
     have q365 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q364 (err r ht)
     have q366 := RankCircuits.Cash.Proof.preR q7 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q15 q77)
     have q367 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q366 rfl
     have q368 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q357 RankCircuits.Cash.Proof.eps q357 500 (@RankCircuits.Cash.Proof.epsR ℝ q15 q357)
     have q369 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q368 (@Eq.refl Bool true)
     let q370 := RankCircuits.Cash.Proof.pre q7 500 q357
     let q371 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q370
     have q372 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q7 500 q77)) q371
     have q373 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q367 q369 q372
     have q374 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q365 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q334 rfl) q373
     have q375 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 7 7 q134) rfl
     have q376 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 6 1 q134) rfl
     have q377 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q230 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q7) q376
     have q378 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q377 q375
     have q379 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 14 1 q134) rfl
     have q380 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q378 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q7) q379
     have q381 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 15 15 q134) rfl
     have q382 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q380 q381
     have q383 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 30 1 q134) rfl
     have q384 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q382 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q7) q383
     have q385 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 31 31 q134) rfl
     have q386 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q384 q385
     have q387 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 62 62 q134) rfl
     have q388 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q386 q387
     have q389 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 124 1 q134) rfl
     have q390 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q388 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q7) q389
     have q391 := RankCircuits.Cash.Proof.preB q7 _ _ _ 125 125 q134
     have q392 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q391 rfl
     have q393 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q390 q392
     have q394 := RankCircuits.Cash.Proof.preB q7 _ _ _ 250 250 q134
     have q395 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q394 rfl
     have q396 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q393 q395
     have q397 := RankCircuits.Cash.Proof.preL q7 _ _ _ 500 (@RankCircuits.Cash.Proof.epsL ℝ q15 q357)
     have q398 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q397 rfl
     have q399 := @RankCircuits.Cash.Proof.ajs ℝ q15 q371 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     let q400 := RankCircuits.Cash.Proof.pre q7 500 RankCircuits.Cash.Proof.eps
     have q401 := Grains.Proof.invert q356 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q400) q362 q371 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q371) q396
       (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q356⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q334 rfl) q398 q399
     have q402 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q134 rfl
     have q403 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q370) (@Eq.refl Bool true)
     have q404 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q370)
     have q405 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q402 q403 q404
     have q406 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q374 (RankCircuits.Cash.Proof.heqMul _ _ _ q401 q405) (@RankCircuits.Cash.Proof.both ℝ _ _ q371 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q370 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
     have q407 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 _ _ _ 64 (@RankCircuits.Cash.Proof.preB ℝ _ q7 q77 q25 q173 500 400
       (@RankCircuits.Cash.Proof.preR ℝ _ q23 q77 _ q77 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q77)))) rfl
     let q408 := RankCircuits.Cash.Proof.pre q3 64 (RankCircuits.Cash.Proof.pre q7 400 q25)
     have q409 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q408) (@Eq.refl Bool true)
     let q410 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q408
     let q411 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q351
     have q412 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q409 q407 (@RankCircuits.Cash.Proof.aj ℝ q15 q410 q411)
     have q413 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (@Grains.Proof.pre_pos q3 64 _ (Grains.Proof.lower _ _ _ q12 q13) (@Grains.Proof.pre_pos q7 400 q25 q19 q46)) rfl
     have q414 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q406 q413 q412
     have q415 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q351 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q416 := @RankCircuits.Cash.Proof.left0 ℝ _ q352 q350 q411 RankCircuits.Cash.Proof.z q350 q415 (@RankCircuits.Cash.Proof.azl ℝ q15 q350)
     have q417 := @RankCircuits.Cash.Proof.right1 ℝ _ q410 q411 (RankCircuits.Cash.Proof.node q352 q350) q350 (RankCircuits.Cash.Proof.node q410 q350) q416 (@RankCircuits.Cash.Proof.aj ℝ q15 q410 q350)
     have q418 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q345 q346) (RankCircuits.Cash.Proof.node q410 q350)
     have q419 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q417 q418
     have q421 := @RankCircuits.Cash.Proof.preB ℝ _ q7 RankCircuits.Cash.Proof.eps q57 q57 400 500 (@RankCircuits.Cash.Proof.epsL ℝ q15 q57)
     have q422 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q421 (@Eq.refl Bool true)
     have q423 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 q200 _ q29 63 (@RankCircuits.Cash.Proof.preB ℝ _ q7 _ q25 q25 400 100
       (@RankCircuits.Cash.Proof.epsL ℝ q15 q25))) rfl
     have q424 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q422 q423 (@RankCircuits.Cash.Proof.aj ℝ q15 q341 q339)
     have q425 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q3 _ _ _ 64 q343) rfl
     have q426 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q425 q424 (@RankCircuits.Cash.Proof.aj ℝ q15 q345 q346)
     have q427 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 q200 q25 _ 64 (@RankCircuits.Cash.Proof.preL ℝ _ q7 _ q25 q25 400
       (@RankCircuits.Cash.Proof.epsL ℝ q15 q25))) rfl
     have q428 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q3 _ _ _ 3 q421) rfl
     have q429 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q427 q428 (@RankCircuits.Cash.Proof.aj ℝ q15 q410 q350)
     have q430 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q426 q429 q418
     have q432 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q433 := RankCircuits.Cash.Proof.pre q7 100 q25
     let q434 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 63 q433)
     have q435 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q432 (@RankCircuits.Cash.Proof.azl ℝ q15 q434)
     let q436 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q400)
     have q437 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q435 (@RankCircuits.Cash.Proof.aj ℝ q15 q436 q434)
     have q438 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q439 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q252
     have q440 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q438 (@RankCircuits.Cash.Proof.azr ℝ q15 q439)
     let q441 := RankCircuits.Cash.Proof.node q436 q434
     have q442 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q437 q440 (@RankCircuits.Cash.Proof.aj ℝ q15 q441 q439)
     have q444 := RankCircuits.Cash.Proof.preL q3 _ _ _ 63 (@RankCircuits.Cash.Proof.epsL ℝ q15 q433)
     have q445 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q444 rfl
     have q446 := RankCircuits.Cash.Proof.preB q3 _ _ _ 63 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q400)
     have q447 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q446 rfl
     have q448 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q445 q447 (@RankCircuits.Cash.Proof.ajs ℝ q15 q434 q436)
     have q449 := RankCircuits.Cash.Proof.preB q3 _ _ _ 63 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q25)
     have q450 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q449 rfl
     have q451 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q450 q448 (@RankCircuits.Cash.Proof.ajs ℝ q15 q439 q441)
     have q453 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q17)) 0 100 _ 100 q25 q25 q27 rfl
     have q454 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.head _ _ _ _ q17) 0 0 _ 100000000 q25 q433 q453 rfl
     have q455 := Grains.Proof.step _ _ _ q12 q13 1 0 _ 6399999999 q25 q433 q454 rfl
     let q456 := RankCircuits.Cash.Proof.pre q3 1 q25
     have q457 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 204799999968 q456 q433 q455 rfl
     have q458 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 6553599998976 q456 q433 q457 rfl
     have q459 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q9 0 0 _ 6553599998976 q456 q433 q458 rfl
     let q460 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q433
     have q461 := Grains.Proof.repay 1000000 6553599998976 13 q456 q433 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q456) q460)
       (Grains.Proof.b_one 1000000 rfl) q459 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q462 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q456) rfl
     have q463 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q433) rfl
     let q464 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q456
     let q465 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q433
     have q466 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q462 q463 (@RankCircuits.Cash.Proof.aj ℝ q15 q464 q465)
     have q467 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q461 q38 q466
     have q468 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q20 q21) (Grains.Proof.head _ _ _ _ q22) 0 1 _ 1 _ _ (Grains.Proof.nil q23) rfl
     have q469 := Grains.Proof.step _ _ _ q20 q21 0 0 _ 1000000 RankCircuits.Cash.Proof.eps q25 q468 rfl
     have q470 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head q7 _ 1000000 _ (@Grains.Proof.tail _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q17))) 0 0 _ 1000000000000 RankCircuits.Cash.Proof.eps q25 q469 rfl
     have q471 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q17)) 500 100 _ 999999999999999600 RankCircuits.Cash.Proof.eps q25 q470 rfl
     have q472 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.head _ _ _ _ q17) 0 0 _ 999999999999999600000000 q400 q433 q471 rfl
     have q473 := Grains.Proof.step _ _ _ q12 q13 1 0 _ 63999999999999974399999999 q400 q433 q472 rfl
     let q474 := RankCircuits.Cash.Proof.pre q3 1 q400
     have q475 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2047999999999999180799999968 q474 q433 q473 rfl
     have q476 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535999999999973785599998976 q474 q433 q475 rfl
     have q477 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q9 0 0 _ 65535999999999973785599998976 q474 q433 q476 rfl
     have q478 := Grains.Proof.repay 1000000 65535999999999973785599998976 13 q474 q433 (RankCircuits.Cash.Proof.node q460 (RankCircuits.Cash.Proof.leaf
       ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q474)) (Grains.Proof.b_one 1000000 rfl) q477 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q460)
     have q479 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q474) rfl
     let q480 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q474
     have q481 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q463 q479 (@RankCircuits.Cash.Proof.aj ℝ q15 q465 q480)
     have q482 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q478 q38 q481
     have q483 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 q433 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     let q484 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q433
     have q485 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q483 (@RankCircuits.Cash.Proof.aj ℝ q15 q484 q480)
     have q486 := @RankCircuits.Cash.Proof.aj ℝ q15 q464 (RankCircuits.Cash.Proof.node q484 q480)
     have q487 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q485 q486
     have q488 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q467 q482 q487
     have q489 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _
       (Grains.Proof.pre_pos _ 100 _ q19 q46) rfl
     have q490 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 q433 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
     have q491 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q490 (@RankCircuits.Cash.Proof.aj ℝ q15 q460 q480)
     have q492 := @RankCircuits.Cash.Proof.aj ℝ q15 q464 (RankCircuits.Cash.Proof.node q460 q480)
     have q493 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q491 q492
     have q494 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q488 q489 q493
     have q496 := fun (q1 : ¬q2 + q5 ≤ q2 + q4 / q6 + 1 / q8) => have q109 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q108 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q133 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q109 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q110 rfl) q132 :); have q158 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q133
       (RankCircuits.Cash.Proof.heqMul _ _ _ q150 q157) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q130 _ _ (@Eq.refl Bool true))
       (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q181 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q158 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q46 rfl) q180 :);
       have q198 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q181 (RankCircuits.Cash.Proof.heqMul _ _ _ q192 q188) q197 :); have q224 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q198
       (Grains.Proof.pos (⟨1, 0, 0⟩) _ q63 rfl) q223 :); have q267 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q224 (RankCircuits.Cash.Proof.heqMul _ _ _ q250 q257) q266 :);
       have q290 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q267 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q268 rfl) q289 :); have q318 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q290
       (RankCircuits.Cash.Proof.heqMul _ _ _ q308 q317) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ q274 _ q315 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q273 _ _ (@Eq.refl Bool true))
       (@RankCircuits.Cash.Proof.aj ℝ _ q274 q315) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q333 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q64 rfl) q318 q332 :); have q355 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q333 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q334 rfl) q354 :);
       have q420 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q355 q414 q419 :); have q431 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q63 rfl) q420 q430 :); have q443 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q62 q431 q442 :); have q452 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q14 rfl) q443 q451 :); have q495 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q452 q494 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q464 _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q456 _ _
       (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q460 q480 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q433 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q474 _ _ (@Eq.refl Bool true)) q102) q102) :);
       (RankCircuits.Cash.Proof.hfalse q495 :)
     exact Classical.byContradiction q496)

end Ready

end OAI.NumberTheory.EllipticRank.Inv.Palette
