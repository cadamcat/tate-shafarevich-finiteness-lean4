-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Lock.Layer
public import OAI.NumberTheory.EllipticRank.Inv.Lock.ClaimBatch

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

namespace Bank

/-- Budget readiness radius shrinking by factor F⁵ per layer. -/
theorem build_aux (W : Bank E) (n : ℕ) (C : P.Cabinet) (height : C.Height n)
    (u : ℕ) (big : P.s.T^300 ≤ u)
    (low : u * (P.s.F^5)^n ≤ P.s.R^20) :
    ∃ μ, ∃ x : State W, Tower C μ x u ∧ x.pot + u ≤ (P.s.R : ℝ)^20 := by
  induction n generalizing u C with
  | zero =>
    obtain ⟨x,h⟩ := W.begin
    exact ⟨_,x,Tower.zero height x (by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 : ℝ := Nat.cast (Scale.T P.s)
                                        let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                        have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast u)
                                        have q5 := @RankCircuits.Cash.Rules.castNatPow ℝ q3 (Scale.T P.s) 300
                                        have q6 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                        have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q6) rfl
                                        have q8 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q7
                                        have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q6) rfl
                                        have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 4 q6) rfl
                                        have q11 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q8 q9) q10
                                        have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 8 1 q6) rfl
                                        have q13 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q11 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q12
                                        have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 9 9 q6) rfl
                                        have q15 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q13 q14
                                        have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 18 18 q6) rfl
                                        have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q15 q16
                                        have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 36 1 q6) rfl
                                        have q19 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q17 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q18
                                        have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 37 37 q6) rfl
                                        have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q19 q20
                                        have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 74 1 q6) rfl
                                        have q23 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q21 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q22
                                        have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 75 75 q6) rfl
                                        have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
                                        have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 150 150 q6) rfl
                                        have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q25 q26
                                        have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre q2 300 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q29 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q5 q27) q28
                                        have q30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 q29 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                        have q31 := @RankCircuits.Cash.Proof.sendCmp ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Scale.T P.s ^ 300 :) u big
                                        have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q33 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q27 (RankCircuits.Cash.Proof.normNeg _ _ _ q4 q32) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                        have q36 := fun (q1 : (¬q2 ^ 300 ≤ Nat.cast u :)) => have q34 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q33 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                          have q35 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q30 q31) q34 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                          (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q32 (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q35 :)
                                        exact Classical.byContradiction q36)),by (set_option backward.isDefEq.respectTransparency false in
                                                                                  let q2 : ℝ := Nat.cast (Scale.R P.s)
                                                                                  let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                  have q4 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                                                                  have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q4) rfl
                                                                                  have q6 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q5
                                                                                  have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q4) rfl
                                                                                  have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q4) rfl
                                                                                  have q9 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q6 q7) (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q8
                                                                                  have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 5 q4) rfl
                                                                                  have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 10 10 q4) rfl
                                                                                  have q12 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q9 q10) q11
                                                                                  have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre q2 20 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q14 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (State.pot x)
                                                                                  have q15 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast u)
                                                                                  have q16 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                    (State.pot x) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                    (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))
                                                                                  have q17 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q14 q15 q16
                                                                                  have q18 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                    (State.pot x) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 20 RankCircuits.Cash.Proof.eps))
                                                                                  have q19 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                    (RankCircuits.Cash.Proof.pre q2 20 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                    (State.pot x) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                    (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))
                                                                                  have q20 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q17 (RankCircuits.Cash.Proof.normNeg _ _ _ q12 q13) (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q18 q19)
                                                                                  have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (State.pot x) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q23 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                    (State.pot x) 1 RankCircuits.Cash.Proof.eps))
                                                                                  have q24 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q14 q22) q23
                                                                                  have q25 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q24 h
                                                                                  have q27 := @RankCircuits.Cash.Rules.castNatMul ℝ q3 u ((Scale.F P.s ^ 5) ^ 0 :)
                                                                                  have q28 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)
                                                                                  have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                                                                  have q30 := @RankCircuits.Cash.Rules.castNatPow ℝ q3 (Scale.F P.s ^ 5 :) 0
                                                                                  have q31 := @RankCircuits.Cash.Proof.normPowZero ℝ q3 ((Nat.cast (Scale.F P.s ^ 5) : ℝ) :)
                                                                                  have q32 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q15 (Eq.trans q30 q31) q29
                                                                                  have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q34 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q27 q32) q33
                                                                                  have q35 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castNatPow ℝ _ _ _) q12) q34
                                                                                    (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                  have q36 := @RankCircuits.Cash.Proof.sendCmp ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (u * (Scale.F P.s ^ 5) ^ 0 :)
                                                                                    (Scale.R P.s ^ 20 :) low
                                                                                  have q38 := fun (q1 : (¬State.pot x + Nat.cast u ≤ q2 ^ 20 :)) => have q21 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q20
                                                                                    (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q26 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q21 q25 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                                                    (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q22 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                                    have q37 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q26 (RankCircuits.Cash.Proof.certify _ _ _ _ q35 q36)
                                                                                    (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q33 (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                                                                                    (RankCircuits.Cash.Proof.hfalse q37 :)
                                                                                  exact Classical.byContradiction q38)⟩
  | succ n ih =>
    rw [pow_succ' _ n, ← mul_assoc] at low
    obtain ⟨μ,x,t,p⟩ := ih (C.trim n) (C.height_trim n) (u * P.s.F^5) (by (set_option backward.isDefEq.respectTransparency false in
                                                                           let q2 := Scale.T P.s ^ 300
                                                                           let q3 := u * Scale.F P.s ^ 5
                                                                           let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                           have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast u)
                                                                           have q6 := @RankCircuits.Cash.Rules.castNatPow ℝ q4 (Scale.T P.s) 300
                                                                           have q7 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                                                           let q8 : ℝ := Nat.cast (Scale.T P.s)
                                                                           have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 1 1 q7) rfl
                                                                           have q10 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q9
                                                                           have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 2 2 q7) rfl
                                                                           have q12 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q10 q11
                                                                           have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 4 4 q7) rfl
                                                                           have q14 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q12 q13
                                                                           have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 8 1 q7) rfl
                                                                           have q16 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q14 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q8) q15
                                                                           have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 9 9 q7) rfl
                                                                           have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q17
                                                                           have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 18 18 q7) rfl
                                                                           have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q19
                                                                           have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 36 1 q7) rfl
                                                                           have q22 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q20 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q8) q21
                                                                           have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 37 37 q7) rfl
                                                                           have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q23
                                                                           have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 74 1 q7) rfl
                                                                           have q26 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q24 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q8) q25
                                                                           have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 75 75 q7) rfl
                                                                           have q28 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q26 q27
                                                                           have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 150 150 q7) rfl
                                                                           have q30 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q28 q29
                                                                           let q31 := RankCircuits.Cash.Proof.pre q8 300 RankCircuits.Cash.Proof.eps
                                                                           have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                           have q33 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q6 q30) q32
                                                                           have q34 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q5 q33 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                           have q35 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q2 u big
                                                                           have q36 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                           have q37 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q36
                                                                           have q38 := Grains.Proof.lower _ _ _ q37 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                           have q39 := Grains.Proof.lower _ _ _ q38 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                             (Scale.grain P.s)))))
                                                                           have q40 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                             (Scale.grain P.s)))))
                                                                           have q41 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                             (Scale.grain P.s)))))
                                                                           have q42 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q39 q40) (Grains.Proof.head _ _ _ _ q41)
                                                                           have q43 := Grains.Proof.lower _ _ _ q42 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail _ _ 64 _ q41))
                                                                           have q44 := Grains.Proof.lower _ _ _ q43 (@Grains.Proof.head q8 _ 1000000 _ (@Grains.Proof.tail _ q8 1000000 _ (@Grains.Proof.tail _ _ 64 _ q41)))
                                                                           have q45 := Grains.Proof.pre_pos _ 5 _ q44 Grains.Proof.eps_pos
                                                                           let q46 : ℝ := Nat.cast (Scale.F P.s)
                                                                           have q47 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre q46 5 RankCircuits.Cash.Proof.eps)
                                                                           have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q8 _ _ _ 300 q47) rfl
                                                                           have q49 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)
                                                                           have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q46 _ _ _ 5 q49) rfl
                                                                           let q51 := RankCircuits.Cash.Proof.pre q8 300 (RankCircuits.Cash.Proof.pre q46 5 RankCircuits.Cash.Proof.eps)
                                                                           have q52 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q51) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q46 5
                                                                             (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)))
                                                                           have q53 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q48 q50 q52
                                                                           have q54 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q34 q35) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q45 rfl) q53
                                                                           have q55 := @RankCircuits.Cash.Rules.castNatMul ℝ q4 u (Scale.F P.s ^ 5 :)
                                                                           have q56 := @RankCircuits.Cash.Rules.castNatPow ℝ q4 (Scale.F P.s) 5
                                                                           have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q46 _ _ _ 2 2 q7) rfl
                                                                           have q58 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q46 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q46 _
                                                                             (@RankCircuits.Cash.Proof.normAtom ℝ _ q46)) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q46 _ _ _ 1 1 q7) rfl)) q57
                                                                           have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q46 _ _ _ 4 1 q7) rfl
                                                                           have q60 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q58 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q46) q59
                                                                           have q61 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q5 (Eq.trans q56 q60) q50
                                                                           have q62 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ (Eq.trans q55 q61) (@RankCircuits.Cash.Proof.normOne ℝ q4)
                                                                             (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                           have q63 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                           have q64 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                                                           have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre q46 5 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))
                                                                             (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                           have q66 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q63 q65 q64
                                                                           have q67 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q3) RankCircuits.Cash.Proof.eps) _ _ q62 q66
                                                                           have q68 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q6 q30) q67 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                             (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                           have q71 := Grains.Proof.step _ _ _ q43 (@Grains.Proof.head q8 q46 1000000 _ (@Grains.Proof.tail _ q8 1000000 _ (@Grains.Proof.tail _ _ 64 _ q41))) 0 5 _ 5 _ _
                                                                             (Grains.Proof.nil q46) rfl
                                                                           have q72 := Grains.Proof.step _ _ _ q42 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail _ _ 64 _ q41)) 300 300 _ 5000000 RankCircuits.Cash.Proof.eps
                                                                             (RankCircuits.Cash.Proof.pre q46 5 RankCircuits.Cash.Proof.eps) q71 rfl
                                                                           have q73 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q39 q40) (Grains.Proof.head _ _ _ _ q41) 0 0 _ 5000000000000 q31 q51 q72 rfl
                                                                           have q74 := Grains.Proof.step _ _ _ q39 q40 0 0 _ 320000000000000 q31 q51 q73 rfl
                                                                           have q75 := Grains.Proof.step _ _ _ q38 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                             (Scale.grain P.s))))) 0 0 _ 10240000000000000 q31 q51 q74 rfl
                                                                           have q76 := Grains.Proof.step _ _ _ q37 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                             (Scale.grain P.s)))) 0 0 _ 327680000000000000 q31 q51 q75 rfl
                                                                           have q77 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q36 0 0 _ 327680000000000000 q31 q51 q76 rfl
                                                                           have q78 := Grains.Proof.repay 1000000 327680000000000000 13 q31 q51 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                             ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q31) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q51))
                                                                             (Grains.Proof.b_one 1000000 rfl) q77 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                           have q79 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                                           have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                             (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q31) rfl
                                                                           have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                             (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q51) rfl
                                                                           have q82 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q31) (RankCircuits.Cash.Proof.leaf
                                                                             ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q51)
                                                                           have q83 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q80 q81 q82
                                                                           have q84 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q78 q79 q83
                                                                           have q85 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                                                           have q86 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q84 q85 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                                             (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                           have q87 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _
                                                                             (Grains.Proof.pre_pos _ 300 _ q43 q45) rfl
                                                                           have q88 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q51 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                             (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                             (⟨1, 0, 0⟩) rfl
                                                                           have q89 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                             (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q31)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q51)
                                                                           have q90 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q86 q87 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q88 q89)
                                                                           have q92 := fun (q1 : ¬q2 ≤ q3) => have q69 := (@RankCircuits.Cash.Proof.sendGap ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) q3 q2 rfl
                                                                             (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q70 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q54
                                                                             (RankCircuits.Cash.Proof.certify _ _ _ _ q68 q69) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q65
                                                                             (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                             have q91 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q70 q90
                                                                             (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q32 q64)
                                                                             (@RankCircuits.Cash.Proof.cLeaf ℝ _ q51 _ _ rfl) q64) :); (RankCircuits.Cash.Proof.hfalse q91 :)
                                                                           exact Classical.byContradiction q92)) low
    obtain ⟨z,b,ν,t'⟩ := t.layer height (by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 : ℝ := Nat.cast (Scale.R P.s)
                                             have q3 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                             have q4 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q3
                                             have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                             have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                             have q7 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                             have q8 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                             have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8)
                                             have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q8))
                                             have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q8)))
                                             have q12 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q8)))
                                             have q13 := Grains.Proof.pre_pos _ 20 _ (Grains.Proof.lower _ _ _ q11 q12) Grains.Proof.eps_pos
                                             let q14 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                             have q15 := @RankCircuits.Cash.Proof.normAtom ℝ q14 (State.pot x)
                                             have q16 := @RankCircuits.Cash.Rules.castNatMul ℝ q14 u (Scale.F P.s ^ 5 :)
                                             have q17 := @RankCircuits.Cash.Proof.normAtom ℝ q14 (Nat.cast u)
                                             have q18 := @RankCircuits.Cash.Rules.castNatPow ℝ q14 (Scale.F P.s) 5
                                             have q19 := @RankCircuits.Cash.Proof.epsL ℝ q14 RankCircuits.Cash.Proof.eps
                                             let q20 : ℝ := Nat.cast (Scale.F P.s)
                                             have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q20 _ _ _ 1 1 q19) rfl
                                             have q22 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q21
                                             have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q20 _ _ _ 2 2 q19) rfl
                                             have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q23
                                             have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q20 _ _ _ 4 1 q19) rfl
                                             have q26 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q24 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q20) q25
                                             have q27 := @RankCircuits.Cash.Proof.epsR ℝ q14 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)
                                             have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q20 _ _ _ 5 q27) rfl
                                             have q29 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q17 (Eq.trans q18 q26) q28
                                             have q30 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q15 (Eq.trans q16 q29) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                             have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q19) rfl
                                             have q32 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2))
                                               (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q2 _ _ _ 1 1 q19) rfl)) (@RankCircuits.Cash.Proof.normAtom ℝ q14 q2) q31
                                             have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q19) rfl
                                             have q34 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q32 q33
                                             have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 6 q19) rfl
                                             have q36 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q34 q35
                                             have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 12 12 q19) rfl
                                             have q38 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q36 q37
                                             have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 24 1 q19) rfl
                                             have q40 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q38 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q2) q39
                                             have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 25 25 q19) rfl
                                             have q42 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q40 q41
                                             have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 50 50 q19) rfl
                                             have q44 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q42 q43
                                             have q45 := @RankCircuits.Cash.Proof.cLeaf ℝ q14 (RankCircuits.Cash.Proof.pre q2 100 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q46 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q30 (RankCircuits.Cash.Proof.normNeg _ _ _ q44 q45) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                               (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                             have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q19) rfl
                                             have q49 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ q14 q2))
                                               (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q2 _ _ _ 1 1 q19) rfl)) q48
                                             have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q19) rfl
                                             have q51 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q49 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q2) q50
                                             have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 5 q19) rfl
                                             have q53 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q51 q52
                                             have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 10 10 q19) rfl
                                             have q55 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q53 q54
                                             have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q14 (RankCircuits.Cash.Proof.pre (State.pot x) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q57 := @RankCircuits.Cash.Proof.azl ℝ q14 RankCircuits.Cash.Proof.z
                                             have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q14 (RankCircuits.Cash.Proof.pre q20 5 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q59 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q58 q56 q57
                                             have q60 := @RankCircuits.Cash.Proof.ajs ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 20 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                               (RankCircuits.Cash.Proof.pre q20 5 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)))
                                             have q61 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q20 5 (RankCircuits.Cash.Proof.pre
                                               (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 20 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                               (RankCircuits.Cash.Proof.pre (State.pot x) 1 RankCircuits.Cash.Proof.eps))
                                             have q62 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q55 (RankCircuits.Cash.Proof.normNeg _ _ _ q30 q59) (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q60 q61)
                                             have q63 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q62 p
                                             have q65 := @RankCircuits.Cash.Proof.epsR ℝ q14 (RankCircuits.Cash.Proof.pre q2 20 RankCircuits.Cash.Proof.eps)
                                             have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 rfl
                                             have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 20 80 q19) rfl
                                             have q68 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q66 q67 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                             have q70 := Grains.Proof.step _ _ _ q11 q12 0 80 _ 80 _ _ (Grains.Proof.nil q2) rfl
                                             let q71 := RankCircuits.Cash.Proof.pre q2 80 RankCircuits.Cash.Proof.eps
                                             have q72 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ q20 1000000 _ (@Grains.Proof.tail _ _ 1000000 _
                                               (@Grains.Proof.tail _ _ 64 _ q8))) 0 0 _ 80000000 RankCircuits.Cash.Proof.eps q71 q70 rfl
                                             have q73 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q8)) 0 0 _ 80000000000000 RankCircuits.Cash.Proof.eps q71 q72 rfl
                                             have q74 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8) 0 0 _ 80000000000000000000 RankCircuits.Cash.Proof.eps q71 q73 rfl
                                             have q75 := Grains.Proof.step _ _ _ q6 q7 0 0 _ 5120000000000000000000 RankCircuits.Cash.Proof.eps q71 q74 rfl
                                             have q76 := Grains.Proof.step _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                               (Scale.grain P.s))))) 0 0 _ 163840000000000000000000 RankCircuits.Cash.Proof.eps q71 q75 rfl
                                             have q77 := Grains.Proof.step _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                               (Scale.grain P.s)))) 0 0 _ 5242880000000000000000000 RankCircuits.Cash.Proof.eps q71 q76 rfl
                                             have q78 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q3 0 0 _ 5242880000000000000000000 RankCircuits.Cash.Proof.eps q71 q77 rfl
                                             have q79 := Grains.Proof.repay 1000000 5242880000000000000000000 13 RankCircuits.Cash.Proof.eps q71 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                               ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q71))
                                               (Grains.Proof.b_one 1000000 rfl) q78 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                             have q80 := @RankCircuits.Cash.Proof.hpos ℝ q14 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                             have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                               (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q19 rfl
                                             have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                               (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q14 q71) rfl
                                             have q83 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                               ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q71)
                                             have q84 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q81 q82 q83
                                             have q85 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q79 q80 q84
                                             have q86 := Grains.Proof.pre_pos _ 80 _ (Grains.Proof.lower _ _ _ q11 q12) Grains.Proof.eps_pos
                                             have q87 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q86 rfl
                                             have q88 := @RankCircuits.Cash.Proof.aLeaf ℝ q14 q71 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                               (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                             have q89 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q71)
                                             have q90 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q85 q87 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q88 q89)
                                             have q92 := fun (q1 : (¬State.pot x + Nat.cast (u * Scale.F P.s ^ 5) ≤ q2 ^ 100 :)) => have q47 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q46
                                               (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q64 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q47 q63 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                               (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q58 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) q56 (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
                                               have q69 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q13 rfl) q64 q68 :);
                                               have q91 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q69 q90 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                               (@RankCircuits.Cash.Proof.cLeaf ℝ _ q71 _ _ rfl) q57) :); (RankCircuits.Cash.Proof.hfalse q91 :)
                                             exact Classical.byContradiction q92)) u big (by (set_option backward.isDefEq.respectTransparency false in
                                                                                              let q2 : ℝ := Nat.cast (Scale.F P.s)
                                                                                              let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                              have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast u)
                                                                                              have q5 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                                                                              have q6 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q5) rfl
                                                                                              have q7 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q6
                                                                                              have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q5) rfl
                                                                                              have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q5) rfl
                                                                                              have q10 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q7 q8)
                                                                                                (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q9
                                                                                              have q11 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)
                                                                                              have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 5 q11) rfl
                                                                                              have q13 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q4 q10 q12
                                                                                              have q14 := @RankCircuits.Cash.Rules.castNatMul ℝ q3 u (Scale.F P.s ^ 5 :)
                                                                                              have q15 := Eq.trans q14 (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ _ _ _ q4 (@Eq.trans ℝ _ _ _
                                                                                                (@RankCircuits.Cash.Rules.castNatPow ℝ _ _ _) q10) q12)
                                                                                              have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre q2 5 (RankCircuits.Cash.Proof.pre
                                                                                                (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                              have q17 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q13 (RankCircuits.Cash.Proof.normNeg _ _ _ q15 q16) q16
                                                                                              have q19 := fun (q1 : (¬Nat.cast u * q2 ^ 5 ≤ Nat.cast (u * Scale.F P.s ^ 5) :)) =>
                                                                                                have q18 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q17 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                                                                (RankCircuits.Cash.Proof.hfalse q18 :)
                                                                                              exact Classical.byContradiction q19))
    exact ⟨ν,z,t',by (set_option backward.isDefEq.respectTransparency false in
                      let q2 : ℝ := Nat.cast (Scale.R P.s)
                      let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                      have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast u)
                      have q5 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                      have q6 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q5
                      let q7 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps
                      let q8 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                      have q9 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 q6 (@RankCircuits.Cash.Proof.azr ℝ q3 q8)
                      have q10 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q9 (@RankCircuits.Cash.Rules.natNonneg ℝ q3 u)
                      have q11 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                      have q12 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q11
                      have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                      have q14 := Grains.Proof.lower _ _ _ q13 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                      have q15 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                      have q16 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                      have q17 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q14 q15) (Grains.Proof.head _ _ _ _ q16)
                      have q18 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q16))
                      let q19 : ℝ := Nat.cast (Scale.F P.s)
                      have q20 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q16))) 0 5 _ 5 _ _ (Grains.Proof.nil q19) rfl
                      let q21 := RankCircuits.Cash.Proof.pre q19 5 RankCircuits.Cash.Proof.eps
                      have q22 := Grains.Proof.step _ _ _ q17 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q16)) 0 0 _ 5000000 RankCircuits.Cash.Proof.eps q21 q20 rfl
                      have q23 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q14 q15) (Grains.Proof.head _ _ _ _ q16) 0 0 _ 5000000000000 RankCircuits.Cash.Proof.eps q21 q22 rfl
                      have q24 := Grains.Proof.step _ _ _ q14 q15 0 0 _ 320000000000000 RankCircuits.Cash.Proof.eps q21 q23 rfl
                      have q25 := Grains.Proof.step _ _ _ q13 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                        (Scale.grain P.s))))) 0 0 _ 10240000000000000 RankCircuits.Cash.Proof.eps q21 q24 rfl
                      have q26 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 327680000000000000 RankCircuits.Cash.Proof.eps q21 q25 rfl
                      have q27 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 327680000000000000 RankCircuits.Cash.Proof.eps q21 q26 rfl
                      have q28 := Grains.Proof.repay 1000000 327680000000000000 13 RankCircuits.Cash.Proof.eps q21 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                        ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21)) (Grains.Proof.b_one 1000000 rfl) q27 rfl
                        (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q29 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                      have q30 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                      have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                        (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q30 rfl
                      have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                        (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q21) rfl
                      have q33 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                        ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q21)
                      have q34 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q31 q32 q33
                      have q35 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q28 q29 q34
                      have q36 := Grains.Proof.lower _ _ _ q18 (@Grains.Proof.head _ q19 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q16)))
                      have q37 := Grains.Proof.pre_pos _ 5 _ q36 Grains.Proof.eps_pos
                      have q38 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q37 rfl
                      have q39 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q21 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                        (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 1⟩) rfl
                      have q40 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q21)
                      have q41 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q35 q38 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q39 q40)
                      have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q7) rfl
                      have q43 := RankCircuits.Cash.Proof.preR q19 _ _ _ 5 (@RankCircuits.Cash.Proof.epsR ℝ q3 q7)
                      have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q43 rfl
                      let q45 := RankCircuits.Cash.Proof.pre q19 5 q7
                      let q46 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q45
                      have q47 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7) q46
                      have q48 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q42 q44 q47
                      have q49 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q10 q41 q48
                      have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q30) rfl
                      have q51 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2))
                        (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q2 _ _ _ 1 1 q30) rfl)) q50
                      have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q30) rfl
                      have q53 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q51 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q52
                      have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 5 q30) rfl
                      have q55 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q53 q54
                      have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 10 10 q30) rfl
                      have q57 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q55 q56
                      let q58 := RankCircuits.Cash.Proof.pre q2 20 RankCircuits.Cash.Proof.eps
                      have q59 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q60 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (State.pot z)
                      let q61 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (State.pot z) 1 RankCircuits.Cash.Proof.eps)
                      have q62 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q60 q4 (@RankCircuits.Cash.Proof.aj ℝ q3 q61 q8)
                      let q63 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q58
                      have q64 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q63 q61) q8
                      have q65 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q61 q63) q64
                      have q66 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q62 (RankCircuits.Cash.Proof.normNeg _ _ _ q57 q59) q65
                      have q68 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (State.pot x)
                      have q69 := @RankCircuits.Cash.Rules.castNatMul ℝ q3 u (Scale.F P.s ^ 5 :)
                      have q70 := @RankCircuits.Cash.Rules.castNatPow ℝ q3 (Scale.F P.s) 5
                      have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q19 _ _ _ 2 2 q30) rfl
                      have q72 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q19 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q19 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q19))
                        (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q19 _ _ _ 1 1 q30) rfl)) q71
                      have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q19 _ _ _ 4 1 q30) rfl
                      have q74 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q72 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q19) q73
                      have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
                      have q76 := @RankCircuits.Cash.Proof.normMul ℝ _ (Nat.cast u) ((Nat.cast (Scale.F P.s ^ 5) : ℝ) :) q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q45) q4 (Eq.trans q70 q74) q75
                      have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q30 rfl
                      have q78 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 2) q77
                      have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q45) (@Eq.refl Bool true)
                      have q80 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      have q81 := @RankCircuits.Cash.Proof.normMul ℝ _ ((Nat.cast (u * Scale.F P.s ^ 5) : ℝ) :) ((2)⁻¹) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q45) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) q46
                        (Eq.trans q69 q76) q78 q79
                      have q82 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ _) q81
                      let q83 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (State.pot x) 1 RankCircuits.Cash.Proof.eps)
                      have q84 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q68 q82 (@RankCircuits.Cash.Proof.ajs ℝ q3 q83 q46)
                      have q85 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (State.pot z) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q86 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q84 (RankCircuits.Cash.Proof.normNeg _ _ _ q60 q85) (@RankCircuits.Cash.Proof.left1 ℝ _ q46 q83 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q83 _)
                        (@RankCircuits.Cash.Proof.aj ℝ _ q46 _))
                      have q87 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q86 (@State.Below.pot P E W x _ z b)
                      have q88 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q85 (@RankCircuits.Cash.Proof.azl ℝ q3 q83)
                      let q89 := RankCircuits.Cash.Proof.node q46 q63
                      have q90 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q63 q46) q88 (@RankCircuits.Cash.Proof.aj ℝ q3 q89 q83)
                      have q91 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q89 q83) q8
                      have q93 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q68 (Eq.trans q69 q76) (@RankCircuits.Cash.Proof.ajs ℝ _ q83 _)
                      have q94 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q95 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (State.pot x) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q96 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q45
                      have q97 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q45) q83 q96 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                        (State.pot x) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q94 q95 q5
                      let q98 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q58
                      have q99 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q96 q98) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (State.pot x) 1 RankCircuits.Cash.Proof.eps))
                      have q100 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q98 q96) q99
                      have q101 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q57 (RankCircuits.Cash.Proof.normNeg _ _ _ q93 q97) q100
                      have q102 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q101 p
                      have q103 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q45 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                      have q104 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q105 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q45
                      have q106 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q103 q104 (@RankCircuits.Cash.Proof.azr ℝ q3 q105)
                      have q107 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q106 q95 (@RankCircuits.Cash.Proof.azr ℝ q3 q105)
                      have q108 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q107 (@RankCircuits.Cash.Proof.aj ℝ q3 q105 q8)
                      have q110 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q45 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                      have q111 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q112 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q110 q111 q5
                      have q114 := fun (q1 : (¬State.pot z + Nat.cast u ≤ q2 ^ 20 :)) => have q67 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q66 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                        have q92 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q67 q87 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q90 q91) :); have q109 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q92 q102 q108 :);
                        have q113 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q49 q109 q112 :); (RankCircuits.Cash.Proof.hfalse q113 :)
                      exact Classical.byContradiction q114)⟩

/-- Tower up to any cabinet (J layers). -/
theorem build (W : Bank E) (C : P.Cabinet) :
    ∃ μ, ∃ x : State W, Tower C μ x ((P.s.F : ℝ)^5) ∧ x.pot ≤ (P.s.R : ℝ)^20 := by
  have e : (P.s.F^5)^P.s.J = P.s.R^5 := by
    rw [← pow_mul,mul_comm, pow_mul]
    rfl

  obtain ⟨μ,x,t,p⟩ := W.build_aux _ C C.height_J (P.s.F^5) (by (set_option backward.isDefEq.respectTransparency false in
                                                                let q2 := Scale.F P.s ^ 5
                                                                let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                have q4 := @RankCircuits.Cash.Rules.castNatPow ℝ q3 (Scale.T P.s) 300
                                                                have q5 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                                                let q6 : ℝ := Nat.cast (Scale.T P.s)
                                                                have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 1 q5) rfl
                                                                have q8 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q7
                                                                have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 2 2 q5) rfl
                                                                have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 4 4 q5) rfl
                                                                have q11 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q8 q9) q10
                                                                have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 8 1 q5) rfl
                                                                have q13 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q11 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q6) q12
                                                                have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 9 9 q5) rfl
                                                                have q15 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q13 q14
                                                                have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 18 18 q5) rfl
                                                                have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q15 q16
                                                                have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 36 1 q5) rfl
                                                                have q19 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q17 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q6) q18
                                                                have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 37 37 q5) rfl
                                                                have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q19 q20
                                                                have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 74 1 q5) rfl
                                                                have q23 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q21 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q6) q22
                                                                have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 75 75 q5) rfl
                                                                have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
                                                                have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 150 150 q5) rfl
                                                                have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q25 q26
                                                                have q28 := @RankCircuits.Cash.Rules.castNatPow ℝ q3 (Scale.F P.s) 5
                                                                let q29 : ℝ := Nat.cast (Scale.F P.s)
                                                                have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q29 _ _ _ 2 2 q5) rfl
                                                                have q31 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _
                                                                  (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ _ _ _ _ 1 1 q5) rfl)) q30
                                                                have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q29 _ _ _ 4 1 q5) rfl
                                                                have q33 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q31 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q29) q32
                                                                have q34 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ (Eq.trans q28 q33) (@RankCircuits.Cash.Proof.normOne ℝ q3)
                                                                  (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                let q36 := RankCircuits.Cash.Proof.pre q29 5 RankCircuits.Cash.Proof.eps
                                                                have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q38 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                                                have q39 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q35 q37 q38
                                                                have q40 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q2) RankCircuits.Cash.Proof.eps) _ _ q34 q39
                                                                have q41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q4 q27) q40 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                  (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                have q43 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                have q44 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q43
                                                                have q45 := Grains.Proof.lower _ _ _ q44 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                have q46 := Grains.Proof.lower _ _ _ q45 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                have q47 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                have q48 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                have q49 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q46 q47) (Grains.Proof.head _ _ _ _ q48)
                                                                have q50 := Grains.Proof.lower _ _ _ q49 (@Grains.Proof.head _ q6 1000000 _ (@Grains.Proof.tail _ _ 64 _ q48))
                                                                have q51 := Grains.Proof.step _ _ _ q50 (@Grains.Proof.head q6 q29 1000000 _ (@Grains.Proof.tail _ q6 1000000 _ (@Grains.Proof.tail _ _ 64 _ q48))) 0 5 _ 5 _ _
                                                                  (Grains.Proof.nil q29) rfl
                                                                have q52 := Grains.Proof.step _ _ _ q49 (@Grains.Proof.head _ q6 1000000 _ (@Grains.Proof.tail _ _ 64 _ q48)) 300 0 _ 4999700 RankCircuits.Cash.Proof.eps q36 q51 rfl
                                                                let q53 := RankCircuits.Cash.Proof.pre q6 300 RankCircuits.Cash.Proof.eps
                                                                have q54 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q46 q47) (Grains.Proof.head _ _ _ _ q48) 0 0 _ 4999700000000 q53 q36 q52 rfl
                                                                have q55 := Grains.Proof.step _ _ _ q46 q47 0 0 _ 319980800000000 q53 q36 q54 rfl
                                                                have q56 := Grains.Proof.step _ _ _ q45 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                  (Scale.grain P.s))))) 0 0 _ 10239385600000000 q53 q36 q55 rfl
                                                                have q57 := Grains.Proof.step _ _ _ q44 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                  (Scale.grain P.s)))) 0 0 _ 327660339200000000 q53 q36 q56 rfl
                                                                have q58 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _
                                                                  (@Scale.grain _))) 0 0 _ 327660339200000000 q53 q36 q57 rfl
                                                                have q59 := Grains.Proof.repay 1000000 327660339200000000 13 q53 q36 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                  ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q53) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q36))
                                                                  (Grains.Proof.b_one 1000000 rfl) q58 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                have q60 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                                have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                  (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q53) rfl
                                                                have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                  (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q36) rfl
                                                                have q63 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q53) (RankCircuits.Cash.Proof.leaf
                                                                  ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q36)
                                                                have q64 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q61 q62 q63
                                                                have q65 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q59 q60 q64
                                                                have q66 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                                                have q67 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q65 q66 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                  (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                have q68 := Grains.Proof.lower _ _ _ q50 (@Grains.Proof.head q6 q29 1000000 _ (@Grains.Proof.tail _ q6 1000000 _ (@Grains.Proof.tail _ _ 64 _ q48)))
                                                                have q69 := Grains.Proof.pre_pos _ 5 _ q68 Grains.Proof.eps_pos
                                                                have q70 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q69 rfl
                                                                have q71 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q36 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                  (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                  (⟨1, 0, 0⟩) rfl
                                                                have q72 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                                  ⟨0, 1, 0⟩ q53)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q36)
                                                                have q73 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q67 q70 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q71 q72)
                                                                have q75 := fun (q1 : (¬Scale.T P.s ^ 300 ≤ q2 :)) => have q42 := (@RankCircuits.Cash.Proof.sendGap ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) q2 (Scale.T P.s ^ 300 :) rfl
                                                                  (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q74 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _
                                                                  (RankCircuits.Cash.Proof.certify _ _ _ _ q41 q42) q73 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                  (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q53 _ _ rfl) q38) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q36 _ _ rfl) q38) :);
                                                                  (RankCircuits.Cash.Proof.hfalse q74 :)
                                                                exact Classical.byContradiction q75)) (by rw [e]; (set_option backward.isDefEq.respectTransparency false in
                                                                                                                   let q2 := Scale.R P.s
                                                                                                                   let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                                                   have q4 := @RankCircuits.Cash.Rules.castNatMul ℝ q3 (Scale.F P.s ^ 5 :) (q2 ^ 5 :)
                                                                                                                   have q5 := @RankCircuits.Cash.Rules.castNatPow ℝ q3 (Scale.F P.s) 5
                                                                                                                   have q6 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                                                                                                   let q7 : ℝ := Nat.cast (Scale.F P.s)
                                                                                                                   have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                                                                     (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q6) rfl
                                                                                                                   have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _
                                                                                                                     (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q8
                                                                                                                   have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                                                                     (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 2 q6) rfl
                                                                                                                   have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                                                                     (RankCircuits.Cash.Proof.preB q7 _ _ _ 4 1 q6) rfl
                                                                                                                   have q12 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q9 q10)
                                                                                                                     (@RankCircuits.Cash.Proof.normAtom ℝ q3 q7) q11
                                                                                                                   let q13 : ℝ := Nat.cast q2
                                                                                                                   have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                                                                     (RankCircuits.Cash.Proof.preB q13 _ _ _ 2 2 q6) rfl
                                                                                                                   have q15 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _
                                                                                                                     (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _))
                                                                                                                     (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ _ _ _ _ 1 1 q6) rfl)) q14
                                                                                                                   have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                                                                     (RankCircuits.Cash.Proof.preB q13 _ _ _ 4 1 q6) rfl
                                                                                                                   have q17 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q15 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q13) q16
                                                                                                                   have q18 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q3 q2 5) q17
                                                                                                                   have q19 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre q13 5 RankCircuits.Cash.Proof.eps)
                                                                                                                   have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                                                                     (RankCircuits.Cash.Proof.preL q7 _ _ _ 5 q19) rfl
                                                                                                                   have q21 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q5 q12) q18 q20
                                                                                                                   have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                                                                     (RankCircuits.Cash.Proof.preB q13 _ _ _ 10 10 q6) rfl
                                                                                                                   have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q13 5 _ _ q17
                                                                                                                     (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q13 _ _ _ 5 5 q6) rfl)) q22
                                                                                                                   have q24 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q3 q2 20) q23
                                                                                                                   have q25 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q24 (@RankCircuits.Cash.Proof.normOne ℝ q3)
                                                                                                                     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                                                   have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                   let q27 := RankCircuits.Cash.Proof.pre q13 20 RankCircuits.Cash.Proof.eps
                                                                                                                   have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                   have q29 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                                                                                                   have q30 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q26 q28 q29
                                                                                                                   have q31 := RankCircuits.Cash.Proof.normNeg ((RankCircuits.Cash.Proof.node (Nat.cast
                                                                                                                     (q2 ^ 20)) RankCircuits.Cash.Proof.eps : ℝ) :) _ _ q25 q30
                                                                                                                   have q32 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q4 q21) q31 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
                                                                                                                     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                                                   have q34 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                                                                   have q35 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q34
                                                                                                                   have q36 := Grains.Proof.lower _ _ _ q35 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                                                     (Scale.grain P.s))))
                                                                                                                   have q37 := Grains.Proof.lower _ _ _ q36 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _
                                                                                                                     (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                                                                   have q38 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _
                                                                                                                     (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                                                                   have q39 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _
                                                                                                                     (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                                                                   have q40 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q37 q38) (Grains.Proof.head _ _ _ _ q39)
                                                                                                                   have q41 := Grains.Proof.lower _ _ _ q40 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q39))
                                                                                                                   have q42 := Grains.Proof.lower _ _ _ q41 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail _ _ 1000000 _
                                                                                                                     (@Grains.Proof.tail _ _ 64 _ q39)))
                                                                                                                   have q43 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ q7 1000000 _ (@Grains.Proof.tail _ _ 1000000 _
                                                                                                                     (@Grains.Proof.tail _ _ 64 _ q39)))
                                                                                                                   have q44 := Grains.Proof.step _ _ _ q42 q43 5 20 _ 15 _ _ (Grains.Proof.nil q13) rfl
                                                                                                                   have q45 := Grains.Proof.step _ _ _ q41 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail _ _ 1000000 _
                                                                                                                     (@Grains.Proof.tail _ _ 64 _ q39))) 5 0 _ 14999995
                                                                                                                     (RankCircuits.Cash.Proof.pre q13 5 RankCircuits.Cash.Proof.eps) q27 q44 rfl
                                                                                                                   let q46 := RankCircuits.Cash.Proof.pre q7 5 (RankCircuits.Cash.Proof.pre q13 5 RankCircuits.Cash.Proof.eps)
                                                                                                                   have q47 := Grains.Proof.step _ _ _ q40 (@Grains.Proof.head _ _ 1000000 _
                                                                                                                     (@Grains.Proof.tail _ _ 64 _ q39)) 0 0 _ 14999995000000 q46 q27 q45 rfl
                                                                                                                   have q48 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q37 q38)
                                                                                                                     (Grains.Proof.head _ _ _ _ q39) 0 0 _ 14999995000000000000 q46 q27 q47 rfl
                                                                                                                   have q49 := Grains.Proof.step _ _ _ q37 q38 0 0 _ 959999680000000000000 q46 q27 q48 rfl
                                                                                                                   have q50 := Grains.Proof.step _ _ _ q36 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _
                                                                                                                     (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 30719989760000000000000 q46 q27 q49 rfl
                                                                                                                   have q51 := Grains.Proof.step _ _ _ q35 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                                                     (Scale.grain P.s)))) 0 0 _ 983039672320000000000000 q46 q27 q50 rfl
                                                                                                                   have q52 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _
                                                                                                                     (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 983039672320000000000000 q46 q27 q51 rfl
                                                                                                                   have q53 := Grains.Proof.repay 1000000 983039672320000000000000 13 q46 q27 (RankCircuits.Cash.Proof.node
                                                                                                                     (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q46)
                                                                                                                     (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q27)) (Grains.Proof.b_one 1000000 rfl) q52 rfl
                                                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                                                   have q54 := @RankCircuits.Cash.Proof.hpos ℝ q3
                                                                                                                     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                                                                                   have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _
                                                                                                                     (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                                                                     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩)
                                                                                                                     (@RankCircuits.Cash.Proof.epsR ℝ q3 q46) rfl
                                                                                                                   have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩)
                                                                                                                     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                                                     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                                                     (@RankCircuits.Cash.Proof.epsR ℝ q3 q27) rfl
                                                                                                                   have q57 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q46) (RankCircuits.Cash.Proof.leaf
                                                                                                                     ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q27)
                                                                                                                   have q58 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q55 q56 q57
                                                                                                                   have q59 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q53 q54 q58
                                                                                                                   have q60 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                                                                                                   have q61 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q59 q60
                                                                                                                     (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                                                   have q62 := Grains.Proof.pre_pos _ 20 _ (Grains.Proof.lower _ _ _ q42 q43) Grains.Proof.eps_pos
                                                                                                                   have q63 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q62 rfl
                                                                                                                   have q64 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q27
                                                                                                                     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                                                     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                                                     (⟨1, 0, 0⟩) rfl
                                                                                                                   have q65 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                                                                     ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q46)) (RankCircuits.Cash.Proof.leaf
                                                                                                                     ⟨1, 0, 0⟩ q27)
                                                                                                                   have q66 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q61 q63
                                                                                                                     (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q64 q65)
                                                                                                                   have q68 := fun (q1 : (¬Scale.F P.s ^ 5 * q2 ^ 5 ≤ q2 ^ 20 :)) => have q33 := (RankCircuits.Cash.Proof.certify _ _ _ _ q32
                                                                                                                     (@RankCircuits.Cash.Proof.sendGap ℝ _ ℕ _ _ _ rfl (@RankCircuits.Cash.Proof.negLE ℕ _ _ _ q1)) :);
                                                                                                                     have q67 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q33 q66
                                                                                                                     (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                                                                     (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q46 _ _ rfl) q29)
                                                                                                                     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q27 _ _ rfl) q29) :); (RankCircuits.Cash.Proof.hfalse q67 :)
                                                                                                                   exact Classical.byContradiction q68))
  rw [Nat.cast_pow] at t
  exact ⟨μ,x,t,by (set_option backward.isDefEq.respectTransparency false in
                   let q2 : ℝ := Nat.cast (Scale.R P.s)
                   have q3 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                   have q4 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q3
                   have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                   have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                   have q7 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                   have q8 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                   have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8)
                   have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q8))
                   have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q8)))
                   have q12 := Grains.Proof.pre_pos _ 5 _ q11 Grains.Proof.eps_pos
                   let q13 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                   have q14 := @RankCircuits.Cash.Proof.normAtom ℝ q13 (State.pot x)
                   have q15 := @RankCircuits.Cash.Proof.epsL ℝ q13 RankCircuits.Cash.Proof.eps
                   have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q15) rfl
                   have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q16
                   have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q15) rfl
                   have q19 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q17 q18
                   have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q15) rfl
                   have q21 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q19 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q2) q20
                   have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 5 q15) rfl
                   have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q21 q22
                   have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 10 10 q15) rfl
                   have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
                   have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 (RankCircuits.Cash.Proof.pre q2 20 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q14 (RankCircuits.Cash.Proof.normNeg _ _ _ q25 q26) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                   have q29 := @RankCircuits.Cash.Rules.castNatPow ℝ q13 (Scale.F P.s) 5
                   let q30 : ℝ := Nat.cast (Scale.F P.s)
                   have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q30 _ _ _ 2 2 q15) rfl
                   have q32 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _))
                     (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ _ _ _ _ 1 1 q15) rfl)) q31
                   have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q30 _ _ _ 4 1 q15) rfl
                   have q34 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q32 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q30) q33
                   have q35 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q14 (Eq.trans q29 q34) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                   have q36 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 (RankCircuits.Cash.Proof.pre (State.pot x) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 (RankCircuits.Cash.Proof.pre q30 5 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q38 := @RankCircuits.Cash.Proof.azl ℝ q13 RankCircuits.Cash.Proof.z
                   have q39 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q36 q37 q38
                   have q40 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q25 (RankCircuits.Cash.Proof.normNeg _ _ _ q35 q39) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                   have q41 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q40 p
                   have q43 := @RankCircuits.Cash.Proof.epsR ℝ q13 (RankCircuits.Cash.Proof.pre q30 5 RankCircuits.Cash.Proof.eps)
                   have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q43 rfl
                   have q46 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                   have q47 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q49 := fun (q1 : (¬State.pot x ≤ q2 ^ 20 :)) => have q28 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q27 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                     have q42 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q28 q41 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q36 q38)
                     (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); have q45 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q12 rfl) q42 q44 :);
                     have q48 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q45 q46 q47 :); (RankCircuits.Cash.Proof.hfalse q48 :)
                   exact Classical.byContradiction q49)⟩

/-- Finish with one more stabilization, then nearly minimize in radius-zero ball. -/
theorem stabilize (W : Bank E) (C : P.Cabinet) (scores : Finset P.QueryBlock)
    (card : scores.card ≤ P.s.T^10) (probe : ∀ A ∈ scores, C.Probe A) :
    ∃ μ, ∃ x : State W, Tower C μ x ((P.s.T : ℝ)^300) ∧
      x.pot ≤ (P.s.R : ℝ)^30 ∧
      (∀ A ∈ scores, Calm μ x ((P.s.T : ℝ)^300) A) ∧
      ∀ z : State W, x.w.Gap 0 z.w → x.pot ≤ z.pot + 1 := by
  obtain ⟨μ,u,t,p⟩ := W.build C
  obtain ⟨v,b,c⟩ := t.stabilize scores card probe
  obtain ⟨x,h,m⟩ := v.mini
  exact ⟨μ,x,
    ⟨by (set_option backward.isDefEq.respectTransparency false in
         let q2 : ℝ := Nat.cast (Scale.T P.s)
         have q3 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
         have q4 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q3
         have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
         have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
         have q7 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
         have q8 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
         have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8)
         have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q8))
         have q11 := Grains.Proof.pre_pos _ 300 _ q10 Grains.Proof.eps_pos
         let q12 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
         have q13 := @RankCircuits.Cash.Proof.epsL ℝ q12 RankCircuits.Cash.Proof.eps
         have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q13) rfl
         have q15 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q14
         have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q13) rfl
         have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q15 q16
         have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 4 q13) rfl
         have q19 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q17 q18
         have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 8 1 q13) rfl
         have q21 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q19 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q20
         have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 9 9 q13) rfl
         have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q21 q22
         have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 18 18 q13) rfl
         have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
         have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 36 1 q13) rfl
         have q27 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q25 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q26
         have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 37 37 q13) rfl
         have q29 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q27 q28
         have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 74 1 q13) rfl
         have q31 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q29 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q30
         have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 75 75 q13) rfl
         have q33 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q31 q32
         have q34 := RankCircuits.Cash.Proof.preB q2 _ _ _ 150 150 q13
         have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
         have q36 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q33 q35
         have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 (RankCircuits.Cash.Proof.pre q2 300 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q38 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q12) (RankCircuits.Cash.Proof.normNeg _ _ _ q36 q37) (@RankCircuits.Cash.Proof.azl ℝ _ _)
         have q40 := @RankCircuits.Cash.Proof.epsR ℝ q12 (RankCircuits.Cash.Proof.pre q2 300 RankCircuits.Cash.Proof.eps)
         have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q40 rfl
         have q43 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
         have q44 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q46 := fun (q1 : (¬0 ≤ q2 ^ 300 :)) => have q39 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q38 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q42 := (Grains.Proof.reduce _ _ _ _
           (Grains.Proof.pos (⟨1, 0, 0⟩) _ q11 rfl) q39 q41 :); have q45 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q42 q43 q44 :); (RankCircuits.Cash.Proof.hfalse q45 :)
         exact Classical.byContradiction q46),fun g => (t.below (((b.trans h).trans g).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                 let q2 : ℝ := Nat.cast (Scale.F P.s)
                                                                                                 let q3 := q2 ^ 5
                                                                                                 have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                                                                 let q5 : ℝ := Nat.cast (Scale.T P.s)
                                                                                                 let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                                 have q7 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
                                                                                                 have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q7) rfl
                                                                                                 have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _
                                                                                                   (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q8
                                                                                                 have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q7) rfl
                                                                                                 have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q7) rfl
                                                                                                 have q12 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q9 q10)
                                                                                                   (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q11
                                                                                                 have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) q7 rfl
                                                                                                 have q14 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 4) q13
                                                                                                 let q15 := RankCircuits.Cash.Proof.pre q2 5 RankCircuits.Cash.Proof.eps
                                                                                                 have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q15) rfl
                                                                                                 have q17 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q12 q14 q16
                                                                                                 have q18 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 q3 4) q17
                                                                                                 have q19 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q18 (@RankCircuits.Cash.Proof.normZero ℝ q6) (@RankCircuits.Cash.Proof.azr ℝ _ _)
                                                                                                 have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 2 q7) rfl
                                                                                                 have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q5 1 _ _
                                                                                                   (@RankCircuits.Cash.Proof.normPowOne ℝ _ q5 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q5)) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                                                   (@RankCircuits.Cash.Proof.preB ℝ _ q5 _ _ _ 1 1 q7) rfl)) q20
                                                                                                 have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 4 4 q7) rfl
                                                                                                 have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q21 q22
                                                                                                 have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 8 1 q7) rfl
                                                                                                 have q25 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q23 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q5) q24
                                                                                                 have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 9 9 q7) rfl
                                                                                                 have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q25 q26
                                                                                                 have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 18 18 q7) rfl
                                                                                                 have q29 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q27 q28
                                                                                                 have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 36 1 q7) rfl
                                                                                                 have q31 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q29 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q5) q30
                                                                                                 have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 37 37 q7) rfl
                                                                                                 have q33 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q31 q32
                                                                                                 have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 74 1 q7) rfl
                                                                                                 have q35 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q33 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q5) q34
                                                                                                 have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 75 75 q7) rfl
                                                                                                 have q37 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q35 q36
                                                                                                 have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 150 150 q7) rfl
                                                                                                 have q39 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q37 q38
                                                                                                 have q40 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q19 q39 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                                 have q41 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                 have q42 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q15 (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) (⟨0, 3, 3⟩) rfl
                                                                                                 let q43 := RankCircuits.Cash.Proof.pre q5 300 RankCircuits.Cash.Proof.eps
                                                                                                 have q44 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q43) (RankCircuits.Cash.Proof.leaf ⟨0, 3, 3⟩ q15)
                                                                                                 have q45 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q40 (RankCircuits.Cash.Proof.normNeg _ _ _ q12 q41)
                                                                                                   (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q42 q44)
                                                                                                 have q47 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                                                 have q48 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q47
                                                                                                 have q49 := Grains.Proof.lower _ _ _ q48 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                                                 have q50 := Grains.Proof.lower _ _ _ q49 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _
                                                                                                   (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                                                 have q51 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _
                                                                                                   (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                                                 have q52 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _
                                                                                                   (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                                                 have q53 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q50 q51) (Grains.Proof.head _ _ _ _ q52)
                                                                                                 have q54 := Grains.Proof.lower _ _ _ q53 (@Grains.Proof.head _ q5 1000000 _ (@Grains.Proof.tail _ _ 64 _ q52))
                                                                                                 have q55 := Grains.Proof.step _ _ _ q54 (@Grains.Proof.head q5 q2 1000000 _ (@Grains.Proof.tail _ q5 1000000 _
                                                                                                   (@Grains.Proof.tail _ _ 64 _ q52))) 0 5 _ 5 _ _ (Grains.Proof.nil q2) rfl
                                                                                                 have q56 := Grains.Proof.step _ _ _ q53 (@Grains.Proof.head _ q5 1000000 _
                                                                                                   (@Grains.Proof.tail _ _ 64 _ q52)) 300 0 _ 4999700 RankCircuits.Cash.Proof.eps q15 q55 rfl
                                                                                                 have q57 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q50 q51) (Grains.Proof.head _ _ _ _ q52) 0 0 _ 4999700000000 q43 q15 q56 rfl
                                                                                                 have q58 := Grains.Proof.step _ _ _ q50 q51 0 0 _ 319980800000000 q43 q15 q57 rfl
                                                                                                 have q59 := Grains.Proof.step _ _ _ q49 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _
                                                                                                   (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 10239385600000000 q43 q15 q58 rfl
                                                                                                 have q60 := Grains.Proof.step _ _ _ q48 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                                   (Scale.grain P.s)))) 0 0 _ 327660339200000000 q43 q15 q59 rfl
                                                                                                 have q61 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _
                                                                                                   (@Scale.grain _))) 0 0 _ 327660339200000000 q43 q15 q60 rfl
                                                                                                 have q62 := Grains.Proof.repay 1000000 327660339200000000 13 q43 q15 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                                                   ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q43) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15))
                                                                                                   (Grains.Proof.b_one 1000000 rfl) q61 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                                 have q63 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                                                                 have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                                                   (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩)
                                                                                                   (@RankCircuits.Cash.Proof.epsR ℝ q6 q43) rfl
                                                                                                 have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩)
                                                                                                   (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                                   (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q15) rfl
                                                                                                 have q66 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43) (RankCircuits.Cash.Proof.leaf
                                                                                                   ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q15)
                                                                                                 have q67 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q64 q65 q66
                                                                                                 have q68 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q62 q63 q67
                                                                                                 have q69 := Grains.Proof.lower _ _ _ q54 (@Grains.Proof.head q5 q2 1000000 _ (@Grains.Proof.tail _ q5 1000000 _
                                                                                                   (@Grains.Proof.tail _ _ 64 _ q52)))
                                                                                                 have q70 := Grains.Proof.pre_pos _ 5 _ q69 Grains.Proof.eps_pos
                                                                                                 have q71 := Grains.Proof.pos (⟨749999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q70 rfl
                                                                                                 have q72 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q15 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                                   (⟨749999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                                   (⟨3, 0, 3⟩) rfl
                                                                                                 have q73 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43) (RankCircuits.Cash.Proof.leaf ⟨3, 0, 3⟩ q15)
                                                                                                 have q74 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q68 q71 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q72 q73)
                                                                                                 have q76 := fun (q1 : (¬q3 / 4 + 0 + q5 ^ 300 ≤ q3 :)) =>
                                                                                                   have q46 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q45 (@RankCircuits.Cash.Proof.negLE ℝ _ _ q3 q1) :);
                                                                                                   have q75 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q46 q74 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                                                   (@RankCircuits.Cash.Proof.cLeaf ℝ _ q43 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q15 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                                                                                                   (RankCircuits.Cash.Proof.hfalse q75 :)
                                                                                                 exact Classical.byContradiction q76)))).mono le_rfl (by 
                                                                                     (set_option backward.isDefEq.respectTransparency false in
                                                                                      let q2 : ℝ := Nat.cast (Scale.T P.s)
                                                                                      let q3 : ℝ := Nat.cast (Scale.F P.s)
                                                                                      let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                      have q5 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                                                                      have q6 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q5) rfl
                                                                                      have q7 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q6
                                                                                      have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q5) rfl
                                                                                      have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 4 q5) rfl
                                                                                      have q10 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q7 q8) q9
                                                                                      have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 8 1 q5) rfl
                                                                                      have q12 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q10 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q11
                                                                                      have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 9 9 q5) rfl
                                                                                      have q14 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q12 q13
                                                                                      have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 18 18 q5) rfl
                                                                                      have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q14 q15
                                                                                      have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 36 1 q5) rfl
                                                                                      have q18 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q16 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q17
                                                                                      have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 37 37 q5) rfl
                                                                                      have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q19
                                                                                      have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 74 1 q5) rfl
                                                                                      have q22 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q20 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q21
                                                                                      have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 75 75 q5) rfl
                                                                                      have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q23
                                                                                      have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 150 150 q5) rfl
                                                                                      have q26 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q24 q25
                                                                                      have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q5) rfl
                                                                                      have q28 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q3 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _
                                                                                        (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                                        (@RankCircuits.Cash.Proof.preB ℝ _ q3 _ _ _ 1 1 q5) rfl)) q27
                                                                                      have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 1 q5) rfl
                                                                                      have q30 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q28 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q29
                                                                                      let q31 := RankCircuits.Cash.Proof.pre q3 5 RankCircuits.Cash.Proof.eps
                                                                                      have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                      have q33 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q26 (RankCircuits.Cash.Proof.normNeg _ _ _ q30 q32) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                      have q35 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                                      have q36 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q35
                                                                                      have q37 := Grains.Proof.lower _ _ _ q36 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                                      have q38 := Grains.Proof.lower _ _ _ q37 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                        (Scale.grain P.s)))))
                                                                                      have q39 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                        (Scale.grain P.s)))))
                                                                                      have q40 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                        (Scale.grain P.s)))))
                                                                                      have q41 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q38 q39) (Grains.Proof.head _ _ _ _ q40)
                                                                                      have q42 := Grains.Proof.lower _ _ _ q41 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q40))
                                                                                      have q43 := Grains.Proof.step _ _ _ q42 (@Grains.Proof.head q2 q3 1000000 _ (@Grains.Proof.tail _ q2 1000000 _
                                                                                        (@Grains.Proof.tail _ _ 64 _ q40))) 0 5 _ 5 _ _ (Grains.Proof.nil q3) rfl
                                                                                      have q44 := Grains.Proof.step _ _ _ q41 (@Grains.Proof.head _ q2 1000000 _
                                                                                        (@Grains.Proof.tail _ _ 64 _ q40)) 300 0 _ 4999700 RankCircuits.Cash.Proof.eps q31 q43 rfl
                                                                                      let q45 := RankCircuits.Cash.Proof.pre q2 300 RankCircuits.Cash.Proof.eps
                                                                                      have q46 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q38 q39) (Grains.Proof.head _ _ _ _ q40) 0 0 _ 4999700000000 q45 q31 q44 rfl
                                                                                      have q47 := Grains.Proof.step _ _ _ q38 q39 0 0 _ 319980800000000 q45 q31 q46 rfl
                                                                                      have q48 := Grains.Proof.step _ _ _ q37 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                        (Scale.grain P.s))))) 0 0 _ 10239385600000000 q45 q31 q47 rfl
                                                                                      have q49 := Grains.Proof.step _ _ _ q36 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                        (Scale.grain P.s)))) 0 0 _ 327660339200000000 q45 q31 q48 rfl
                                                                                      have q50 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _
                                                                                        (@Scale.grain _))) 0 0 _ 327660339200000000 q45 q31 q49 rfl
                                                                                      have q51 := Grains.Proof.repay 1000000 327660339200000000 13 q45 q31 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                                        ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q45) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q31))
                                                                                        (Grains.Proof.b_one 1000000 rfl) q50 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                      have q52 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                                                      have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                                        (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q45) rfl
                                                                                      have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                        (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q31) rfl
                                                                                      have q55 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q45) (RankCircuits.Cash.Proof.leaf
                                                                                        ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q31)
                                                                                      have q56 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q53 q54 q55
                                                                                      have q57 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q51 q52 q56
                                                                                      have q58 := Grains.Proof.lower _ _ _ q42 (@Grains.Proof.head q2 q3 1000000 _ (@Grains.Proof.tail _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q40)))
                                                                                      have q59 := Grains.Proof.pre_pos _ 5 _ q58 Grains.Proof.eps_pos
                                                                                      have q60 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q59 rfl
                                                                                      have q61 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q31 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                        (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                        (⟨1, 0, 0⟩) rfl
                                                                                      have q62 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q45) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q31)
                                                                                      have q63 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q57 q60 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q61 q62)
                                                                                      have q65 := fun (q1 : (¬q2 ^ 300 ≤ q3 ^ 5 :)) => have q34 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q33
                                                                                        (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q64 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q34 q63
                                                                                        (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q45 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q31 _ _ rfl)
                                                                                        (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q64 :)
                                                                                      exact Classical.byContradiction q65))⟩,
    by (set_option backward.isDefEq.respectTransparency false in
        let q2 : ℝ := Nat.cast (Scale.R P.s)
        let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
        have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (State.pot x)
        have q5 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
        have q6 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q5) rfl
        have q7 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q6
        have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q5) rfl
        have q9 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q7 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q8
        have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q5) rfl
        have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 1 q5) rfl
        have q12 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q9 q10) (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q11
        have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 7 7 q5) rfl
        have q14 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q12 q13
        have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 14 1 q5) rfl
        have q16 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q14 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q15
        have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 15 15 q5) rfl
        have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q17
        let q19 := RankCircuits.Cash.Proof.pre q2 30 RankCircuits.Cash.Proof.eps
        have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q21 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 (RankCircuits.Cash.Proof.normNeg _ _ _ q18 q20) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
        have q23 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (State.pot v)
        have q24 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (State.pot v) 1 RankCircuits.Cash.Proof.eps))
        have q25 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q23 (@RankCircuits.Cash.Proof.normZero ℝ q3) q24
        have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (State.pot x) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q27 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (State.pot v) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
          (State.pot x) 1 RankCircuits.Cash.Proof.eps))
        have q28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q25 (RankCircuits.Cash.Proof.normNeg _ _ _ q4 q26) q27
        have q29 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q28 (State.Below.pot h)
        have q31 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (State.pot u)
        let q32 : ℝ := Nat.cast (Scale.F P.s)
        have q33 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
        have q34 := @RankCircuits.Cash.Rules.div_rule ℝ q3 (q32 ^ 5 :) 4
        have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q32 _ _ _ 2 2 q5) rfl
        have q36 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q32 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q32 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q32))
          (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q32 _ _ _ 1 1 q5) rfl)) q35
        have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q32 _ _ _ 4 1 q5) rfl
        have q38 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q36 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q32) q37
        have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) q5 rfl
        have q40 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 4) q39
        let q41 := RankCircuits.Cash.Proof.pre q32 5 RankCircuits.Cash.Proof.eps
        have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q41) rfl
        have q43 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q38 q40 q42
        have q44 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q31 (Eq.trans q34 q43) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
        have q45 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (State.pot v) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q46 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q44 (RankCircuits.Cash.Proof.normNeg _ _ _ q23 q45) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
        have q47 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q46 (@State.Below.pot P E W u _ v b)
        have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q5) rfl
        have q50 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 2 _ _ q7 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q2 _ _ _ 2 2 q5) rfl))
          (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q49
        have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 5 q5) rfl
        have q52 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q50 q51
        have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 10 10 q5) rfl
        have q54 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q52 q53
        have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (State.pot u) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q56 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q54 (RankCircuits.Cash.Proof.normNeg _ _ _ q31 q55) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
        have q57 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q56 p
        have q59 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
        have q60 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q59
        have q61 := Grains.Proof.lower _ _ _ q60 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
        have q62 := Grains.Proof.lower _ _ _ q61 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
        have q63 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
        have q64 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
        have q65 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q62 q63) (Grains.Proof.head _ _ _ _ q64)
        have q66 := Grains.Proof.lower _ _ _ q65 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q64))
        have q67 := Grains.Proof.lower _ _ _ q66 (@Grains.Proof.head _ q32 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q64)))
        have q68 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ q32 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q64)))
        have q69 := Grains.Proof.step _ _ _ q67 q68 20 30 _ 10 _ _ (Grains.Proof.nil q2) rfl
        let q70 := RankCircuits.Cash.Proof.pre q2 20 RankCircuits.Cash.Proof.eps
        have q71 := Grains.Proof.step _ _ _ q66 (@Grains.Proof.head _ q32 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q64))) 0 0 _ 10000000 q70 q19 q69 rfl
        have q72 := Grains.Proof.step _ _ _ q65 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q64)) 0 0 _ 10000000000000 q70 q19 q71 rfl
        have q73 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q62 q63) (Grains.Proof.head _ _ _ _ q64) 0 0 _ 10000000000000000000 q70 q19 q72 rfl
        have q74 := Grains.Proof.step _ _ _ q62 q63 0 0 _ 640000000000000000000 q70 q19 q73 rfl
        have q75 := Grains.Proof.step _ _ _ q61 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 20480000000000000000000 q70 q19 q74 rfl
        have q76 := Grains.Proof.step _ _ _ q60 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 655360000000000000000000 q70 q19 q75 rfl
        have q77 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 655360000000000000000000 q70 q19 q76 rfl
        let q78 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19
        have q79 := Grains.Proof.repay 1000000 655360000000000000000000 13 q70 q19 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q70) q78)
          (Grains.Proof.b_one 1000000 rfl) q77 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
        have q80 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
        have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
          (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q70) rfl
        have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
          (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q19) rfl
        have q83 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q70) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q19)
        have q84 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q81 q82 q83
        have q85 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q79 q80 q84
        have q86 := Grains.Proof.step _ _ _ q67 q68 0 30 _ 30 _ _ (Grains.Proof.nil q2) rfl
        have q87 := Grains.Proof.step _ _ _ q66 (@Grains.Proof.head _ q32 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q64))) 5 0 _ 29999995 RankCircuits.Cash.Proof.eps q19 q86 rfl
        have q88 := Grains.Proof.step _ _ _ q65 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q64)) 0 0 _ 29999995000000 q41 q19 q87 rfl
        have q89 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q62 q63) (Grains.Proof.head _ _ _ _ q64) 0 0 _ 29999995000000000000 q41 q19 q88 rfl
        have q90 := Grains.Proof.step _ _ _ q62 q63 0 0 _ 1919999680000000000000 q41 q19 q89 rfl
        have q91 := Grains.Proof.step _ _ _ q61 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 61439989760000000000000 q41 q19 q90 rfl
        have q92 := Grains.Proof.step _ _ _ q60 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1966079672320000000000000 q41 q19 q91 rfl
        have q93 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q59 0 0 _ 1966079672320000000000000 q41 q19 q92 rfl
        have q94 := Grains.Proof.repay 1000000 1966079672320000000000000 13 q41 q19 (RankCircuits.Cash.Proof.node q78 (RankCircuits.Cash.Proof.leaf
          ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q41)) (Grains.Proof.b_one 1000000 rfl) q93 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q78)
        have q95 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 3999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
        have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
          (⟨1, 0, 3999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q19) rfl
        have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 3999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
          (⟨0, 1, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q41) rfl
        have q98 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 3999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q19) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ q41)
        have q99 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q96 q97 q98
        have q100 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q94 q95 q99
        have q101 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q19 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 3999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
          (⟨1, 0, 799999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
        have q102 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q70) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 799999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q19)
        have q103 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q101 q102
        have q104 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q70) (RankCircuits.Cash.Proof.leaf
          ⟨1, 0, 799999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q19)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ q41)
        have q105 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q103 q104
        have q106 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q85 q100 q105
        have q107 := Grains.Proof.pre_pos _ 30 _ (Grains.Proof.lower _ _ _ q67 q68) Grains.Proof.eps_pos
        have q108 := Grains.Proof.pos (⟨799999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 799999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q107 rfl
        have q109 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q19 (⟨1, 0, 799999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
          (⟨799999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 799999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
        have q110 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q70) q78
        have q111 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q109 q110
        have q112 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q70) q78) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ q41)
        have q113 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q111 q112
        have q114 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q106 q108 q113
        have q116 := fun (q1 : (¬State.pot x ≤ q2 ^ 30 :)) => have q22 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q21 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
          have q30 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q22 q29 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q26 (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
          have q48 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q30 q47 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q45 (@RankCircuits.Cash.Proof.azr ℝ _ _))
          (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q58 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q48 q57 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
          (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q55 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
          have q115 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q58 q114 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q78 _ _ _
          (@RankCircuits.Cash.Proof.cLeaf ℝ _ q70 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q19 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q41 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
          (RankCircuits.Cash.Proof.hfalse q115 :)
        exact Classical.byContradiction q116), fun A a => (c A a).sub h (by (set_option backward.isDefEq.respectTransparency false in
                                                                             let q2 : ℝ := Nat.cast (Scale.T P.s)
                                                                             let q3 : ℝ := Nat.cast (Scale.F P.s)
                                                                             have q4 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                             have q5 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q4
                                                                             have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                             have q7 := Grains.Proof.lower _ _ _ q6 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                               (Scale.grain P.s)))))
                                                                             have q8 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                               (Scale.grain P.s)))))
                                                                             have q9 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                               (Scale.grain P.s)))))
                                                                             have q10 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q7 q8) (Grains.Proof.head _ _ _ _ q9)
                                                                             have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q9))
                                                                             have q12 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head q2 q3 1000000 _ (@Grains.Proof.tail _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q9)))
                                                                             have q13 := Grains.Proof.pre_pos _ 3 _ q12 Grains.Proof.eps_pos
                                                                             let q14 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                             have q15 := @RankCircuits.Cash.Proof.epsL ℝ q14 RankCircuits.Cash.Proof.eps
                                                                             have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q15) rfl
                                                                             have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q16
                                                                             have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q15) rfl
                                                                             have q19 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q17 q18
                                                                             have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 4 q15) rfl
                                                                             have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q19 q20
                                                                             have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 8 1 q15) rfl
                                                                             have q23 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q21 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q2) q22
                                                                             have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 9 9 q15) rfl
                                                                             have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
                                                                             have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 18 18 q15) rfl
                                                                             have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q25 q26
                                                                             have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 36 1 q15) rfl
                                                                             have q29 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q27 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q2) q28
                                                                             have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 37 37 q15) rfl
                                                                             have q31 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q29 q30
                                                                             have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 74 1 q15) rfl
                                                                             have q33 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q31 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q2) q32
                                                                             have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 75 75 q15) rfl
                                                                             have q35 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q33 q34
                                                                             have q36 := RankCircuits.Cash.Proof.preB q2 _ _ _ 150 150 q15
                                                                             have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                                                                             have q38 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q35 q37
                                                                             have q39 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q14) q38 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                                                             have q40 := @RankCircuits.Cash.Rules.div_rule ℝ q14 (q3 ^ 5 :) (q3 ^ 3 :)
                                                                             have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q15) rfl
                                                                             have q42 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q3 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _
                                                                               (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q3 _ _ _ 1 1 q15) rfl)) q41
                                                                             have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 1 q15) rfl
                                                                             have q44 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q42 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q3) q43
                                                                             have q45 := @RankCircuits.Cash.Proof.normAtom ℝ q14 ((q3 ^ 3)⁻¹ :)
                                                                             have q46 := @RankCircuits.Cash.Proof.epsL ℝ q14 (RankCircuits.Cash.Proof.pre (q3 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps :)
                                                                             have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 5 q46) (@Eq.refl Bool true)
                                                                             have q48 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q44 q45 q47
                                                                             have q49 := @RankCircuits.Cash.Proof.cLeaf ℝ q14 (RankCircuits.Cash.Proof.pre q3 5 (RankCircuits.Cash.Proof.pre (q3 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps) :)
                                                                               (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                             have q50 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q40 q48) q49
                                                                             have q51 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q39 q50 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                             have q53 := @RankCircuits.Cash.Proof.epsL ℝ q14 (RankCircuits.Cash.Proof.pre q3 3 RankCircuits.Cash.Proof.eps)
                                                                             have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 300 q53) rfl
                                                                             have q55 := @RankCircuits.Cash.Proof.epsR ℝ q14 (RankCircuits.Cash.Proof.pre (q3 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps :)
                                                                             have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 5 3 q55) (@Eq.refl Bool true)
                                                                             have q57 := @RankCircuits.Cash.Proof.ajs ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 300
                                                                               (RankCircuits.Cash.Proof.pre q3 3 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 8
                                                                               (RankCircuits.Cash.Proof.pre (q3 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps)) :)
                                                                             have q58 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q54 q56 q57
                                                                             have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q15) rfl
                                                                             have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q15) rfl
                                                                             have q62 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ q14 q3)) q61
                                                                             have q63 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q62 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q3) q60
                                                                             have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q3 _ _ _ 3 q46) rfl
                                                                             have q65 := @RankCircuits.Cash.Proof.ajs ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 3 (RankCircuits.Cash.Proof.pre
                                                                               (q3 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps)) :) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                             have q66 := Grains.Proof.invert _ _ _ _ _ q63 q45 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q13 rfl) q64 q65
                                                                             have q67 := @RankCircuits.Cash.Proof.epsL ℝ q14 (RankCircuits.Cash.Proof.pre q3 5 RankCircuits.Cash.Proof.eps)
                                                                             have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q67 rfl
                                                                             have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q3 _ _ _ 3 5 q55) rfl
                                                                             have q70 := @RankCircuits.Cash.Proof.ajs ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 5 RankCircuits.Cash.Proof.eps))
                                                                               (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 8 (RankCircuits.Cash.Proof.pre (q3 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps)) :)
                                                                             have q71 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q68 q69 q70
                                                                             have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 2 q15) rfl
                                                                             have q74 := @RankCircuits.Cash.Proof.epsR ℝ q14 (RankCircuits.Cash.Proof.pre q3 3 RankCircuits.Cash.Proof.eps)
                                                                             have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 300 q74) rfl
                                                                             have q76 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 300
                                                                               (RankCircuits.Cash.Proof.pre q3 3 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                               (RankCircuits.Cash.Proof.pre q3 5 RankCircuits.Cash.Proof.eps))
                                                                             have q77 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q75 q73 q76
                                                                             have q79 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head q2 q3 1000000 _ (@Grains.Proof.tail _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q9))) 0 2 _ 2 _ _
                                                                               (Grains.Proof.nil q3) rfl
                                                                             let q80 := RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps
                                                                             have q81 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ q2 1000000 _
                                                                               (@Grains.Proof.tail _ _ 64 _ q9)) 300 0 _ 1999700 RankCircuits.Cash.Proof.eps q80 q79 rfl
                                                                             let q82 := RankCircuits.Cash.Proof.pre q2 300 RankCircuits.Cash.Proof.eps
                                                                             have q83 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q7 q8) (Grains.Proof.head _ _ _ _ q9) 0 0 _ 1999700000000 q82 q80 q81 rfl
                                                                             have q84 := Grains.Proof.step _ _ _ q7 q8 0 0 _ 127980800000000 q82 q80 q83 rfl
                                                                             have q85 := Grains.Proof.step _ _ _ q6 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                               (Scale.grain P.s))))) 0 0 _ 4095385600000000 q82 q80 q84 rfl
                                                                             have q86 := Grains.Proof.step _ _ _ q5 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                               (Scale.grain P.s)))) 0 0 _ 131052339200000000 q82 q80 q85 rfl
                                                                             have q87 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q4 0 0 _ 131052339200000000 q82 q80 q86 rfl
                                                                             have q88 := Grains.Proof.repay 1000000 131052339200000000 13 q82 q80 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                               ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q82) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q80))
                                                                               (Grains.Proof.b_one 1000000 rfl) q87 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                             have q89 := @RankCircuits.Cash.Proof.hpos ℝ q14 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                                             have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                               (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q14 q82) rfl
                                                                             have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                               (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q14 q80) rfl
                                                                             have q92 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q82) (RankCircuits.Cash.Proof.leaf
                                                                               ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q80)
                                                                             have q93 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q90 q91 q92
                                                                             have q94 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q88 q89 q93
                                                                             have q95 := Grains.Proof.pre_pos _ 2 _ q12 Grains.Proof.eps_pos
                                                                             have q96 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q95 rfl
                                                                             have q97 := @RankCircuits.Cash.Proof.aLeaf ℝ q14 q80 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                               (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                               (⟨1, 0, 0⟩) rfl
                                                                             have q98 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q82) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q80)
                                                                             have q99 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q94 q96 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q97 q98)
                                                                             have q101 := fun (q1 : (¬0 + q2 ^ 300 ≤ q3 ^ 5 / q3 ^ 3 :)) => have q52 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q51
                                                                               (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q59 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q52 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q13 rfl) q58 :);
                                                                               have q72 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q59 (RankCircuits.Cash.Proof.heqMul _ _ _ q66 q71)
                                                                               (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); have q78 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
                                                                               (⟨1, 0, 0⟩) _ q13 rfl) q72 q77 :); have q100 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q78 q99
                                                                               (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q82 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q80 _ _
                                                                               (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q100 :)
                                                                             exact Classical.byContradiction q101)), m⟩

end Bank

end OAI.NumberTheory.EllipticRank.Inv.Palette
