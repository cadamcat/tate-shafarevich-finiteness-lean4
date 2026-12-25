-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Execute.Run
public import OAI.NumberTheory.EllipticRank.Inv.Execute.Stock
public import OAI.NumberTheory.EllipticRank.Inv.Execute.Redeem

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

open Book.Play
variable {r : B.Play}

variable (s) (σ : r.Schedule)

/-- Initial checkpoint via stocking and schedule budget. -/
theorem seed : s.Checkpoint σ 0 0 0 s.base σ.first := by
  obtain ⟨α,a,b,e,f,h,l⟩ := s.stock σ.first σ.on (by (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 := Multiset.card (Schedule.first σ)
                                                      let q3 := Scale.T P.s
                                                      let q4 := q3 ^ 40
                                                      let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                      have q6 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast q2)
                                                      have q7 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                                                      let q8 : ℝ := Nat.cast q3
                                                      have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 1 1 q7) rfl
                                                      have q10 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q9
                                                      have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 2 2 q7) rfl
                                                      have q12 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q10 q11
                                                      have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 4 1 q7) rfl
                                                      have q14 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q8) q13
                                                      have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 5 5 q7) rfl
                                                      have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q14 q15
                                                      have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 10 10 q7) rfl
                                                      have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q17
                                                      have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 20 20 q7) rfl
                                                      have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q19
                                                      have q21 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q5 q3 40) q20
                                                      have q22 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q21 (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                      have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      let q24 := RankCircuits.Cash.Proof.pre q8 40 RankCircuits.Cash.Proof.eps
                                                      have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q26 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                                                      have q27 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q23 q25 q26
                                                      have q28 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q4) RankCircuits.Cash.Proof.eps) _ _ q22 q27
                                                      have q29 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q6 q28 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                      have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 3 3 q7) rfl
                                                      have q32 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q8 2 _ _ _ q10 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q8)
                                                        (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q8 _ _ _ 2 1 q7) rfl)) q31
                                                      have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 6 6 q7) rfl
                                                      have q34 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q32 q33
                                                      have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 12 12 q7) rfl
                                                      have q36 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q34 q35
                                                      have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 24 1 q7) rfl
                                                      have q38 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q36 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q8) q37
                                                      have q39 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q5 q3 25) q38
                                                      have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      let q41 := RankCircuits.Cash.Proof.pre q8 25 RankCircuits.Cash.Proof.eps
                                                      have q42 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q41) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                                        (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps))
                                                      have q43 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q39 (RankCircuits.Cash.Proof.normNeg _ _ _ q6 q40) q42
                                                      have q44 := @RankCircuits.Cash.Proof.sendCmp ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q2 (q3 ^ 25 :) (@Schedule.card P B r σ)
                                                      have q46 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                      have q47 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q46
                                                      have q48 := Grains.Proof.lower _ _ _ q47 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                      have q49 := Grains.Proof.lower _ _ _ q48 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                      have q50 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                      have q51 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                      have q52 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q49 q50) (Grains.Proof.head _ _ _ _ q51)
                                                      have q53 := Grains.Proof.step _ _ _ q52 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail _ _ 64 _ q51)) 25 40 _ 15 _ _ (Grains.Proof.nil q8) rfl
                                                      have q54 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q49 q50) (Grains.Proof.head _ _ _ _ q51) 0 0 _ 15000000 q41 q24 q53 rfl
                                                      have q55 := Grains.Proof.step _ _ _ q49 q50 0 0 _ 960000000 q41 q24 q54 rfl
                                                      have q56 := Grains.Proof.step _ _ _ q48 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                        (Scale.grain P.s))))) 0 0 _ 30720000000 q41 q24 q55 rfl
                                                      have q57 := Grains.Proof.step _ _ _ q47 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 983040000000 q41 q24 q56 rfl
                                                      have q58 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 983040000000 q41 q24 q57 rfl
                                                      have q59 := Grains.Proof.repay 1000000 983040000000 13 q41 q24 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24) (RankCircuits.Cash.Proof.leaf
                                                        ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q41)) (Grains.Proof.b_one 1000000 rfl) q58 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                      have q60 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                      have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                        (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q24) rfl
                                                      have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                        (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q41) rfl
                                                      have q63 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q24)
                                                        (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q41)
                                                      have q64 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q61 q62 q63
                                                      have q65 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q59 q60 q64
                                                      have q66 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                                      have q67 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q65 q66 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                        (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                      have q68 := Grains.Proof.lower _ _ _ q52 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail _ _ 64 _ q51))
                                                      have q69 := Grains.Proof.pre_pos _ 40 _ q68 Grains.Proof.eps_pos
                                                      have q70 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q69 rfl
                                                      have q71 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q24 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                        (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                                      have q72 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24)
                                                      have q73 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                        ⟨1, 0, 0⟩ q24)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q41)
                                                      have q74 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q71 q72) q73
                                                      have q75 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q67 q70 q74
                                                      have q77 := fun (q1 : ¬q2 ≤ q4) => have q30 := (@RankCircuits.Cash.Proof.sendGap ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) q4 q2 rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                        have q45 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q29 q30) (RankCircuits.Cash.Proof.certify _ _ _ _ q43 q44)
                                                        (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q40 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                        have q76 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q45 q75 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                        (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q24 _ _ rfl) q26)
                                                        (@RankCircuits.Cash.Proof.cLeaf ℝ _ q41 _ _ rfl) q26) :); (RankCircuits.Cash.Proof.hfalse q76 :)
                                                      exact Classical.byContradiction q77))
  refine ⟨by simpa using s.base.below_refl,s.base.w.gap_refl,
    holds a b e f ?_ ?_ (by simp)⟩
  · rw [allowance_zero]
    unfold capital
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := State.equity s.base 0 a b
     let q3 := Schedule.tank σ
     let q4 : ℝ := Nat.cast P.s.G
     let q5 := q4 ^ 4
     let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q7 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
     let q8 : ℝ := Nat.cast (Scale.T P.s)
     have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 1 1 q7) rfl
     have q10 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q9
     have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 2 1 q7) rfl
     have q12 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q10 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q8) q11
     have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 3 3 q7) rfl
     have q14 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q12 q13
     have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 6 6 q7) rfl
     have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q14 q15
     have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre q8 12 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q18 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q16 q17) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q19 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q18 (@Schedule.tank_ge P B r σ)
     have q20 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q21 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q20
     have q22 := Grains.Proof.lower _ _ _ q21 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q23 := Grains.Proof.lower _ _ _ q22 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q24 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q25 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q26 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q23 q24) (Grains.Proof.head _ _ _ _ q25)
     have q27 := Grains.Proof.step _ _ _ q26 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q25)) 200 200 _ 0 _ _ (Grains.Proof.nil q8) rfl
     let q28 := RankCircuits.Cash.Proof.pre q8 200 RankCircuits.Cash.Proof.eps
     have q29 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q23 q24) (Grains.Proof.head _ _ _ _ q25) 0 0 _ 0 q28 q28 q27 rfl
     have q30 := Grains.Proof.step _ _ _ q23 q24 52 53 _ 1 q28 q28 q29 rfl
     let q31 := RankCircuits.Cash.Proof.pre q4 52 q28
     let q32 := RankCircuits.Cash.Proof.pre q4 53 q28
     have q33 := Grains.Proof.step _ _ _ q22 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 32 q31 q32 q30 rfl
     have q34 := Grains.Proof.step _ _ _ q21 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1024 q31 q32 q33 rfl
     have q35 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 1024 q31 q32 q34 rfl
     let q36 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32
     have q37 := Grains.Proof.repay 1000000 1024 13 q31 q32 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q31) q36)
       (Grains.Proof.b_one 1000000 rfl) q35 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q38 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q31) rfl
     have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q32) rfl
     let q41 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q31
     have q42 := @RankCircuits.Cash.Proof.aj ℝ q6 q41 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q32)
     have q43 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q39 q40 q42
     have q44 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q37 q38 q43
     have q45 := Grains.Proof.step _ _ _ q23 q24 0 53 _ 53 q28 q28 q29 rfl
     have q46 := Grains.Proof.step _ _ _ q22 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 1696 q28 q32 q45 rfl
     have q47 := Grains.Proof.step _ _ _ q21 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 54272 q28 q32 q46 rfl
     have q48 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q20 0 0 _ 54272 q28 q32 q47 rfl
     have q49 := Grains.Proof.repay 1000000 54272 13 q28 q32 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q28) q36)
       (Grains.Proof.b_one 1000000 rfl) q48 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q36)
     have q50 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q28) rfl
     have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q32) rfl
     let q53 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q28
     have q54 := @RankCircuits.Cash.Proof.aj ℝ q6 q53 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q32)
     have q55 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q51 q52 q54
     have q56 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q49 q50 q55
     have q57 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q32 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q58 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q53 q41) (RankCircuits.Cash.Proof.leaf ⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q32)
     have q59 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q41 q53) q57 q58
     have q60 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q44 q56 q59
     have q61 := Grains.Proof.lower _ _ _ q26 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q25))
     have q62 := Grains.Proof.pre_pos _ 200 _ q61 Grains.Proof.eps_pos
     have q63 := Grains.Proof.pre_pos _ 53 _ (Grains.Proof.lower _ _ _ q23 q24) q62
     have q64 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q63 rfl
     have q65 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q60 q64 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ q36 _ (@RankCircuits.Cash.Proof.aLeaf ℝ _ q32 _ _ _ rfl) (@RankCircuits.Cash.Proof.aj ℝ _ _ q36))
     have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 12 200 q7) rfl
     have q67 := RankCircuits.Cash.Proof.preR q4 _ _ _ 52 (RankCircuits.Cash.Proof.preB q8 _ _ _ 12 200 q7)
     have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q67 rfl
     let q69 := RankCircuits.Cash.Proof.pre q8 212 RankCircuits.Cash.Proof.eps
     let q70 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q69
     let q71 := RankCircuits.Cash.Proof.pre q4 52 q69
     let q72 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q71
     have q73 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q66 q68 (@RankCircuits.Cash.Proof.aj ℝ q6 q70 q72)
     have q74 := RankCircuits.Cash.Proof.preR q4 _ _ _ 53 (RankCircuits.Cash.Proof.preB q8 _ _ _ 12 200 q7)
     have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q74 rfl
     let q76 := RankCircuits.Cash.Proof.node q70 q72
     let q77 := RankCircuits.Cash.Proof.pre q4 53 q69
     let q78 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q77
     have q79 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q73 q75 (@RankCircuits.Cash.Proof.aj ℝ q6 q76 q78)
     let q80 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
     have q81 := RankCircuits.Cash.Proof.preR q8 _ _ _ 200 (@RankCircuits.Cash.Proof.epsR ℝ q6 q80)
     have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q4 _ _ _ 52 q81) (@Eq.refl Bool true)
     have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q81 rfl
     let q84 := RankCircuits.Cash.Proof.pre q8 200 q80
     let q85 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q84
     let q86 := RankCircuits.Cash.Proof.pre q4 52 q84
     let q87 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q86
     have q88 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q83 q82 (@RankCircuits.Cash.Proof.ajs ℝ q6 q85 q87)
     have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q4 _ _ _ 53 q81) rfl
     let q90 := RankCircuits.Cash.Proof.pre q4 53 q84
     have q91 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.node q87 q85) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q90)
     have q92 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q88 q89 q91
     have q93 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q79 q92 (@RankCircuits.Cash.Proof.both ℝ _ q76 q78 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q76 _) (@RankCircuits.Cash.Proof.right0 ℝ _ q87 q85 q78 _ _
       (@RankCircuits.Cash.Proof.ajs ℝ _ q78 q87) (@RankCircuits.Cash.Proof.aj ℝ _ _ q85)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q94 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q19 q65 q93
     have q95 := Grains.Proof.pre_pos _ 5 _ (Grains.Proof.lower _ _ _ q23 q24) Grains.Proof.eps_pos
     have q96 := Grains.Proof.pre_pos _ 4 _ (Grains.Proof.lower _ _ _ q23 q24) Grains.Proof.eps_pos
     have q97 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Nat.cast (Schedule.mass σ))
     have q98 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (burden r)
     have q99 := @RankCircuits.Cash.Proof.epsL ℝ q6 (RankCircuits.Cash.Proof.pre (burden r) 1 RankCircuits.Cash.Proof.eps)
     have q100 := RankCircuits.Cash.Proof.preL (Nat.cast (Schedule.mass σ)) _ _ _ 1 q99
     have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 rfl
     have q102 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q97 q98 q101
     let q103 := q4 ^ 5
     let q104 := RankCircuits.Cash.Proof.pre q103⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q105 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q104)
     have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 (@Eq.refl Bool true)
     have q107 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q103⁻¹)) q106
     have q108 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 q3 q103) q107
     have q109 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q102 q108 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q110 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (DFunLike.coe (dot (credit P)) (Schedule.first σ))
     let q111 := RankCircuits.Cash.Proof.pre (DFunLike.coe (dot (credit P)) (Schedule.first σ)) 1 RankCircuits.Cash.Proof.eps
     have q112 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q111 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q113 := RankCircuits.Cash.Proof.pre q3 1 q104
     let q114 := RankCircuits.Cash.Proof.pre (Nat.cast (Schedule.mass σ)) 1 (RankCircuits.Cash.Proof.pre (burden r) 1 RankCircuits.Cash.Proof.eps)
     let q115 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q114
     have q116 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q113) q115) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q111)
     have q117 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q109 (RankCircuits.Cash.Proof.normNeg _ _ _ q110 q112) q116
     have q118 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q117 (@Schedule.budget P B r σ)
     have q119 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q113 RankCircuits.Cash.Proof.eps q113 5 (@RankCircuits.Cash.Proof.epsR ℝ q6 q113)
     have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q119 (@Eq.refl Bool true)
     have q121 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q114 RankCircuits.Cash.Proof.eps q114 5 (@RankCircuits.Cash.Proof.epsR ℝ q6 q114)
     have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q121 (@Eq.refl Bool true)
     let q123 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 5 q113)
     let q124 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 5 q114)
     have q125 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q120 q122 (@RankCircuits.Cash.Proof.ajs ℝ q6 q123 q124)
     have q126 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q111 RankCircuits.Cash.Proof.eps q111 5 (@RankCircuits.Cash.Proof.epsR ℝ q6 q111)
     have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q126 (@Eq.refl Bool true)
     have q128 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 5 q111)) (RankCircuits.Cash.Proof.node q124 q123)
     have q129 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q127 q125 q128
     have q130 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q118 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q95 rfl) q129
     have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 2 q7) rfl
     have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q7) rfl
     have q133 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q4 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q4)) q132
     have q134 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q133 q131
     have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 4 1 q7) rfl
     have q136 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q134 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q135
     have q137 := RankCircuits.Cash.Proof.preL q4 _ _ _ 5 (@RankCircuits.Cash.Proof.epsL ℝ q6 q104)
     have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q137 rfl
     have q139 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 5 q104)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q140 := Grains.Proof.invert _ _ _ _ _ q136 (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q103⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q95 rfl) q138 q139
     have q141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q80) rfl
     have q142 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q104 RankCircuits.Cash.Proof.eps q104 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q104)
     have q143 := @RankCircuits.Cash.Proof.preL ℝ _ q4 q104 q80 q113 5 q142
     have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q143 (@Eq.refl Bool true)
     have q145 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q141 q144 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q146 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q130 (RankCircuits.Cash.Proof.heqMul _ _ _ q140 q145) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ q124 _ _
       (@RankCircuits.Cash.Proof.left1 ℝ _ q124 q123 _ _ q124 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q124)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       (@RankCircuits.Cash.Proof.aj ℝ _ q124 _))
     have q147 := RankCircuits.Cash.Proof.preB q4 _ _ _ 5 4 (@RankCircuits.Cash.Proof.epsR ℝ q6 q114)
     have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q147 rfl
     have q149 := RankCircuits.Cash.Proof.preB q4 _ _ _ 5 4 (@RankCircuits.Cash.Proof.epsR ℝ q6 q111)
     have q150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q149 rfl
     have q151 := RankCircuits.Cash.Proof.preR q4 _ _ _ 4 (@RankCircuits.Cash.Proof.epsR ℝ q6 q80)
     have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q151 rfl
     let q153 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 9 q111)
     let q154 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 4 q80)
     have q155 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q150 q152 (@RankCircuits.Cash.Proof.aj ℝ q6 q153 q154)
     let q156 := RankCircuits.Cash.Proof.pre q4 9 q114
     have q157 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q156) (RankCircuits.Cash.Proof.node q153 q154)
     have q158 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q148 q155 q157
     have q159 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q146 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q96 rfl) q158
     let q160 := RankCircuits.Cash.Proof.pre q5⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q161 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q160)
     have q162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q161 (@Eq.refl Bool true)
     have q163 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q5⁻¹)) q162
     have q164 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 q3 q5) q163
     have q165 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (State.pot s.base)
     have q166 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q165 q102 (@RankCircuits.Cash.Proof.aj ℝ _ _ q115)
     let q167 := RankCircuits.Cash.Proof.pre q3 1 q160
     let q168 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q167
     let q169 := RankCircuits.Cash.Proof.pre (State.pot s.base) 1 RankCircuits.Cash.Proof.eps
     have q170 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q169) (RankCircuits.Cash.Proof.node q168 q115)
     have q171 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q115 q168) q170
     have q172 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q166 q164 q171
     have q173 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q169 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q174 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
     have q175 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q167 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q176 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q177 := @RankCircuits.Cash.Proof.both ℝ _ q168 q115 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q167) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q114) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q175 q176 q174
     have q178 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q173 q177 q174
     have q179 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q172 q178) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     let q181 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
     have q182 := RankCircuits.Cash.Proof.preR q4 _ _ _ 4 (@RankCircuits.Cash.Proof.epsR ℝ q6 q181)
     have q183 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q182 (@Eq.refl Bool true)
     have q184 := RankCircuits.Cash.Proof.preR q4 _ _ _ 4 (@RankCircuits.Cash.Proof.epsR ℝ q6 q169)
     have q185 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q184 rfl
     have q186 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 4 q181)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 4 q169))
     have q187 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q183 q185 q186
     have q188 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q167 RankCircuits.Cash.Proof.eps q167 4 (@RankCircuits.Cash.Proof.epsR ℝ q6 q167)
     have q189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q188 (@Eq.refl Bool true)
     have q190 := RankCircuits.Cash.Proof.preR q4 _ _ _ 4 (@RankCircuits.Cash.Proof.epsR ℝ q6 q114)
     have q191 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q190 rfl
     have q192 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 4 q167)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 4 q114))
     have q193 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q189 q191 q192
     have q194 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q187 q193 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q196 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q80) rfl
     have q197 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q160 RankCircuits.Cash.Proof.eps q160 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q160)
     have q198 := @RankCircuits.Cash.Proof.preL ℝ _ q4 q160 q80 q167 4 q197
     have q199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q198 (@Eq.refl Bool true)
     have q200 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q196 q199 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q201 := RankCircuits.Cash.Proof.preL q4 _ _ _ 4 (@RankCircuits.Cash.Proof.epsL ℝ q6 q160)
     have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q201 rfl
     have q203 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 4 q160)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q204 := Grains.Proof.invert _ _ _ _ _ q134 (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q5⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q96 rfl) q202 q203
     have q206 := RankCircuits.Cash.Proof.preB q4 _ _ _ 4 5 (@RankCircuits.Cash.Proof.epsR ℝ q6 q181)
     have q207 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q206 rfl
     have q208 := RankCircuits.Cash.Proof.preB q4 _ _ _ 4 5 (@RankCircuits.Cash.Proof.epsR ℝ q6 q169)
     have q209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q208 rfl
     let q210 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 9 q181)
     let q211 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 9 q169)
     have q212 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q207 q209 (@RankCircuits.Cash.Proof.ajs ℝ q6 q210 q211)
     have q213 := RankCircuits.Cash.Proof.preB q4 _ _ _ 4 5 (@RankCircuits.Cash.Proof.epsR ℝ q6 q114)
     have q214 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q213 rfl
     have q215 := RankCircuits.Cash.Proof.preR q4 _ _ _ 5 (@RankCircuits.Cash.Proof.epsR ℝ q6 q80)
     have q216 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q215 rfl
     let q217 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q156
     let q218 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 5 q80)
     have q219 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q214 q216 (@RankCircuits.Cash.Proof.ajs ℝ q6 q217 q218)
     have q220 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.node q211 q210) (RankCircuits.Cash.Proof.node q218 q217)
     have q221 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q212 q219 q220
     have q224 := @RankCircuits.Cash.Proof.preB ℝ _ q4 RankCircuits.Cash.Proof.eps q111 q111 4 5 (@RankCircuits.Cash.Proof.epsL ℝ q6 q111)
     have q225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q224 (@Eq.refl Bool true)
     have q226 := RankCircuits.Cash.Proof.preB q4 _ _ _ 4 5 (@RankCircuits.Cash.Proof.epsL ℝ q6 q169)
     have q227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q226 rfl
     have q228 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q225 q227 (@RankCircuits.Cash.Proof.ajs ℝ q6 q153 q211)
     have q229 := @RankCircuits.Cash.Proof.preB ℝ _ q4 RankCircuits.Cash.Proof.eps q181 q181 4 5 (@RankCircuits.Cash.Proof.epsL ℝ q6 q181)
     have q230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q229 (@Eq.refl Bool true)
     have q231 := RankCircuits.Cash.Proof.preL q4 _ _ _ 4 (@RankCircuits.Cash.Proof.epsL ℝ q6 q80)
     have q232 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q231 rfl
     have q233 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q230 q232 (@RankCircuits.Cash.Proof.aj ℝ q6 q210 q154)
     have q234 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q228 q233 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q235 := RankCircuits.Cash.Proof.preB q4 _ _ _ 4 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q80)
     have q236 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q235 rfl
     have q237 := @RankCircuits.Cash.Proof.aj ℝ q6 q218 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q211 q153) (RankCircuits.Cash.Proof.node q210 q154))
     have q238 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q236 q234 q237
     have q240 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q4 q111 q28 _ 5 57 (@RankCircuits.Cash.Proof.preR ℝ _ q8 q111 _ q111 200
       (@RankCircuits.Cash.Proof.epsR ℝ q6 q111))) rfl
     have q241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q4 q169 q28 _ 5 57 (@RankCircuits.Cash.Proof.preR ℝ _ q8 q169 _ q169 200
       (@RankCircuits.Cash.Proof.epsR ℝ q6 q169))) rfl
     let q242 := RankCircuits.Cash.Proof.pre q8 200 q111
     let q243 := RankCircuits.Cash.Proof.pre q4 62 q242
     let q244 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q243
     let q245 := RankCircuits.Cash.Proof.pre q8 200 q169
     let q246 := RankCircuits.Cash.Proof.pre q4 62 q245
     let q247 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q246
     have q248 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q240 q241 (@RankCircuits.Cash.Proof.aj ℝ q6 q244 q247)
     have q249 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q4 q181 q28 _ 5 57 (@RankCircuits.Cash.Proof.preR ℝ _ q8 q181 _ q181 200
       (@RankCircuits.Cash.Proof.epsR ℝ q6 q181))) rfl
     have q250 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q4 _ _ _ 57 q81) rfl
     let q251 := RankCircuits.Cash.Proof.pre q8 200 q181
     let q252 := RankCircuits.Cash.Proof.pre q4 62 q251
     let q253 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q252
     let q254 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 57 q84)
     have q255 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q249 q250 (@RankCircuits.Cash.Proof.aj ℝ q6 q253 q254)
     have q256 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q248 q255 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q257 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 57 q81) rfl
     let q258 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 58 q84)
     have q259 := @RankCircuits.Cash.Proof.ajs ℝ q6 q258 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q244 q247) (RankCircuits.Cash.Proof.node q253 q254))
     have q260 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q257 q256 q259
     have q261 := Grains.Proof.pre_pos _ 57 _ (Grains.Proof.lower _ _ _ q23 q24) q62
     let q263 := DFunLike.coe volume (Schedule.first σ)
     let q264 := q4 ^ 57
     let q265 := RankCircuits.Cash.Proof.pre q264⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q266 := RankCircuits.Cash.Proof.preL q263 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q265)
     have q267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q266 (@Eq.refl Bool true)
     have q268 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q263) (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q264⁻¹)) q267
     have q269 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 q263 q264) q268
     have q270 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ q165 q110 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q269 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     let q271 := q8 ^ 200
     let q272 := RankCircuits.Cash.Proof.pre q271⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q272) (@Eq.refl Bool true)
     have q274 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q271⁻¹)) q273
     have q275 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 1 q271) q274
     have q276 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q270 q275 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q277 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q181 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q278 := @RankCircuits.Cash.Proof.normNeg ℝ _ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q181) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q181) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q277
     let q279 := RankCircuits.Cash.Proof.pre q263 1 q265
     have q280 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q169) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q279)
       (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q111)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q272))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q181)
     have q281 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q276 q278 q280
     have q282 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q281 l
     have q283 := RankCircuits.Cash.Proof.preR q8 _ _ _ 200 (@RankCircuits.Cash.Proof.epsR ℝ q6 q181)
     have q284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q283 rfl
     have q285 := RankCircuits.Cash.Proof.preR q8 _ _ _ 200 (@RankCircuits.Cash.Proof.epsR ℝ q6 q169)
     have q286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q285 rfl
     have q287 := RankCircuits.Cash.Proof.preR q8 _ _ _ 200 (@RankCircuits.Cash.Proof.epsR ℝ q6 q111)
     have q288 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q287 rfl
     have q289 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q279 RankCircuits.Cash.Proof.eps q279 200 (@RankCircuits.Cash.Proof.epsR ℝ q6 q279)
     have q290 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q289 (@Eq.refl Bool true)
     let q291 := RankCircuits.Cash.Proof.pre q8 200 q279
     let q292 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q291
     let q293 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q242
     have q294 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q290 q288 (@RankCircuits.Cash.Proof.ajs ℝ q6 q292 q293)
     have q295 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q272 RankCircuits.Cash.Proof.eps q272 200 (@RankCircuits.Cash.Proof.epsR ℝ q6 q272)
     have q296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q295 (@Eq.refl Bool true)
     let q297 := RankCircuits.Cash.Proof.node q293 q292
     let q298 := RankCircuits.Cash.Proof.pre q8 200 q272
     let q299 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q298
     have q300 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q294 q296 (@RankCircuits.Cash.Proof.aj ℝ q6 q297 q299)
     let q301 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q245
     let q302 := RankCircuits.Cash.Proof.node q297 q299
     have q303 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q286 q300 (@RankCircuits.Cash.Proof.aj ℝ q6 q301 q302)
     let q304 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q251
     have q305 := @RankCircuits.Cash.Proof.aj ℝ q6 q304 (RankCircuits.Cash.Proof.node q301 q302)
     have q306 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q284 q303 q305
     have q307 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q282 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q62 rfl) q306
     have q308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 24 1 q7) rfl
     have q309 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 12 12 q7) rfl
     have q310 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q309
     have q311 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q310 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q8) q308
     have q312 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 25 25 q7) rfl
     have q313 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q311 q312
     have q314 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 50 50 q7) rfl
     have q315 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q313 q314
     have q316 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 100 100 q7) rfl
     have q317 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q315 q316
     have q318 := RankCircuits.Cash.Proof.preL q8 _ _ _ 200 (@RankCircuits.Cash.Proof.epsL ℝ q6 q272)
     have q319 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q318 rfl
     have q320 := @RankCircuits.Cash.Proof.ajs ℝ q6 q299 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q321 := Grains.Proof.invert q271 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q272) q299 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q299) q317 (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q271⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q62 rfl) q319 q320
     have q322 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q7 rfl
     have q323 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q298) (@Eq.refl Bool true)
     have q324 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q298)
     have q325 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q322 q323 q324
     have q326 := @RankCircuits.Cash.Proof.ajs ℝ q6 q304 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q327 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q298 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q328 := @RankCircuits.Cash.Proof.left1 ℝ _ q297 q299 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q298) RankCircuits.Cash.Proof.z q297 q327 (@RankCircuits.Cash.Proof.azr ℝ q6 q297)
     have q329 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q328 (@RankCircuits.Cash.Proof.aj ℝ q6 q301 q297)
     have q330 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q304) (RankCircuits.Cash.Proof.node q301 q297)
     have q331 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q326 q329 q330
     have q332 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q307 (RankCircuits.Cash.Proof.heqMul _ _ _ q321 q325) q331
     have q333 := Grains.Proof.pre_pos _ 57 _ (Grains.Proof.lower _ _ _ q23 q24) Grains.Proof.eps_pos
     let q334 := RankCircuits.Cash.Proof.pre q4 57 RankCircuits.Cash.Proof.eps
     have q335 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q334) rfl
     have q336 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q251 RankCircuits.Cash.Proof.eps q251 57 (@RankCircuits.Cash.Proof.epsR ℝ q6 q251)
     have q337 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q336 (@Eq.refl Bool true)
     let q338 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q334
     let q339 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 57 q251)
     have q340 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q335 q337 (@RankCircuits.Cash.Proof.ajs ℝ q6 q338 q339)
     have q341 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q242 RankCircuits.Cash.Proof.eps q242 57 (@RankCircuits.Cash.Proof.epsR ℝ q6 q242)
     have q342 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q341 (@Eq.refl Bool true)
     have q343 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q291 RankCircuits.Cash.Proof.eps q291 57 (@RankCircuits.Cash.Proof.epsR ℝ q6 q291)
     have q344 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q343 (@Eq.refl Bool true)
     let q345 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 57 q242)
     let q346 := RankCircuits.Cash.Proof.pre q4 57 q291
     let q347 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q346
     have q348 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q342 q344 (@RankCircuits.Cash.Proof.ajs ℝ q6 q345 q347)
     have q349 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q245 RankCircuits.Cash.Proof.eps q245 57 (@RankCircuits.Cash.Proof.epsR ℝ q6 q245)
     have q350 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q349 (@Eq.refl Bool true)
     let q351 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 57 q245)
     have q352 := @RankCircuits.Cash.Proof.aj ℝ q6 q351 (RankCircuits.Cash.Proof.node q347 q345)
     have q353 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q350 q348 q352
     have q354 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q340 q353 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q355 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q332 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q333 rfl) q354
     have q356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 3 3 q7) rfl
     have q357 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 1 q7) rfl
     have q358 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q133 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q357
     have q359 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q358 q356
     have q360 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 6 1 q7) rfl
     have q361 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q359 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q360
     have q362 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 7 7 q7) rfl
     have q363 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q361 q362
     have q364 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 14 14 q7) rfl
     have q365 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q363 q364
     have q366 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 28 28 q7) rfl
     have q367 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q365 q366
     have q368 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 56 1 q7) rfl
     have q369 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q367 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q368
     have q370 := RankCircuits.Cash.Proof.preL q4 _ _ _ 57 (@RankCircuits.Cash.Proof.epsL ℝ q6 q265)
     have q371 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q370 rfl
     have q372 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 57 q265)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q373 := Grains.Proof.invert _ _ _ _ _ q369 (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q264⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q333 rfl) q371 q372
     have q374 := @RankCircuits.Cash.Proof.preR ℝ _ q263 q265 RankCircuits.Cash.Proof.eps q265 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q265)
     let q375 := RankCircuits.Cash.Proof.pre q263 1 RankCircuits.Cash.Proof.eps
     have q376 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q265 q375 q279 200 q374
     have q377 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q4 _ _ _ 57 q376) rfl
     let q378 := RankCircuits.Cash.Proof.pre q8 200 q375
     have q379 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q378) (@Eq.refl Bool true)
     let q380 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q378
     have q381 := @RankCircuits.Cash.Proof.ajs ℝ q6 q380 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q346)
     have q382 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q379 q377 q381
     have q383 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q346 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q384 := @RankCircuits.Cash.Proof.left0 ℝ _ q347 q345 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q346) RankCircuits.Cash.Proof.z q345 q383 (@RankCircuits.Cash.Proof.azl ℝ q6 q345)
     have q385 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q384 (@RankCircuits.Cash.Proof.aj ℝ q6 q351 q345)
     let q386 := RankCircuits.Cash.Proof.node q339 q380
     have q387 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q339 q380) (@RankCircuits.Cash.Proof.aj ℝ q6 q386 q338)
     have q388 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q351 q345) (RankCircuits.Cash.Proof.node q386 q338)
     have q389 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q385 q387 q388
     have q390 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q355 (RankCircuits.Cash.Proof.heqMul _ _ _ q373 q382) q389
     have q391 := RankCircuits.Cash.Proof.preB q4 _ _ _ 57 5 (@RankCircuits.Cash.Proof.epsR ℝ q6 q251)
     have q392 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q391 rfl
     have q393 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q378 RankCircuits.Cash.Proof.eps q378 5 (@RankCircuits.Cash.Proof.epsR ℝ q6 q378)
     have q394 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q393 (@Eq.refl Bool true)
     let q395 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q252
     let q396 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 5 q378)
     have q397 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q392 q394 (@RankCircuits.Cash.Proof.aj ℝ q6 q395 q396)
     have q398 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 57 5 q7) rfl
     have q399 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q397 q398 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q400 := RankCircuits.Cash.Proof.preB q4 _ _ _ 57 5 (@RankCircuits.Cash.Proof.epsR ℝ q6 q245)
     have q401 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q400 rfl
     have q402 := RankCircuits.Cash.Proof.preB q4 _ _ _ 57 5 (@RankCircuits.Cash.Proof.epsR ℝ q6 q242)
     have q403 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q402 rfl
     let q404 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q246
     let q405 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q243
     have q406 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q401 q403 (@RankCircuits.Cash.Proof.ajs ℝ q6 q404 q405)
     let q407 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 62 RankCircuits.Cash.Proof.eps)
     have q408 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q405 q404) (RankCircuits.Cash.Proof.node q407 (RankCircuits.Cash.Proof.node q395 q396))
     have q409 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q406 q399 q408
     have q410 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q390 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q95 rfl) q409
     have q411 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q243 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q412 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q246 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q413 := @RankCircuits.Cash.Proof.both ℝ _ q244 q247 q405 q404 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q411 q412 q174
     have q414 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q252 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q415 := RankCircuits.Cash.Proof.node q254 q396
     have q416 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q414 (@RankCircuits.Cash.Proof.aj ℝ q6 q254 q396) (@RankCircuits.Cash.Proof.azl ℝ q6 q415)
     have q417 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q416 (@RankCircuits.Cash.Proof.aj ℝ q6 q407 q415)
     let q418 := RankCircuits.Cash.Proof.node q407 q415
     have q419 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q413 q417 (@RankCircuits.Cash.Proof.azl ℝ q6 q418)
     have q420 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q244 q247) (RankCircuits.Cash.Proof.node q253 q254)) q258 (RankCircuits.Cash.Proof.node
       (RankCircuits.Cash.Proof.node q405 q404) (RankCircuits.Cash.Proof.node q407 (RankCircuits.Cash.Proof.node q395 q396))) q418 (RankCircuits.Cash.Proof.node q418 q258) q419 (@RankCircuits.Cash.Proof.aj ℝ q6 q418 q258)
     have q422 := @RankCircuits.Cash.Proof.preB ℝ _ q4 RankCircuits.Cash.Proof.eps q84 q84 5 52 (@RankCircuits.Cash.Proof.epsL ℝ q6 q84)
     have q423 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q422 (@Eq.refl Bool true)
     have q424 := RankCircuits.Cash.Proof.preL q4 _ _ _ 5 (@RankCircuits.Cash.Proof.epsL ℝ q6 q378)
     have q425 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q424 rfl
     have q426 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q423 q425 (@RankCircuits.Cash.Proof.aj ℝ q6 q254 q396)
     have q427 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 5 57 q7) rfl
     have q428 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q426 q427 (@RankCircuits.Cash.Proof.ajs ℝ q6 q415 q407)
     have q429 := RankCircuits.Cash.Proof.preB q4 _ _ _ 5 53 (@RankCircuits.Cash.Proof.epsL ℝ q6 q84)
     have q430 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q429 rfl
     have q431 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q430 q428 (@RankCircuits.Cash.Proof.ajs ℝ q6 q258 q418)
     have q433 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q80) rfl
     have q434 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 2) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q433
     have q435 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q375 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q436 := @RankCircuits.Cash.Proof.normNeg ℝ _ q263 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q375) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q375) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q263) q435
     have q437 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q80) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q375)
     have q438 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q434 q436 q437
     have q439 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q438 (@Schedule.vol P B r σ)
     have q440 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q375 RankCircuits.Cash.Proof.eps q375 200 (@RankCircuits.Cash.Proof.epsR ℝ q6 q375)
     have q441 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q440 (@Eq.refl Bool true)
     have q442 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q81 rfl
     let q443 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q84
     have q444 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q378) q443
     have q445 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q441 q442 q444
     have q446 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q439 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q62 rfl) q445
     have q447 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q378 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q448 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q86
     have q449 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q447 (@RankCircuits.Cash.Proof.azr ℝ q6 q448)
     let q450 := RankCircuits.Cash.Proof.node q443 q338
     have q451 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q449 (@RankCircuits.Cash.Proof.ajs ℝ q6 q338 q443) (@RankCircuits.Cash.Proof.aj ℝ q6 q448 q450)
     have q452 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q90) (RankCircuits.Cash.Proof.node q448 q450)
     have q453 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q451 q452
     have q455 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q456 := @RankCircuits.Cash.Proof.left1 ℝ _ q76 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q90) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q90) RankCircuits.Cash.Proof.z q76 q455 (@RankCircuits.Cash.Proof.azr ℝ q6 q76)
     have q457 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q458 := @RankCircuits.Cash.Proof.left0 ℝ _ q87 q78 q448 RankCircuits.Cash.Proof.z q78 q457 (@RankCircuits.Cash.Proof.azl ℝ q6 q78)
     have q459 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q84 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q460 := @RankCircuits.Cash.Proof.right0 ℝ _ q443 q338 q85 RankCircuits.Cash.Proof.z q338 q459 (@RankCircuits.Cash.Proof.azl ℝ q6 q338)
     have q461 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q87 q78) q85 q448 q450 q78 q338 (RankCircuits.Cash.Proof.node q78 q338) q458 q460 (@RankCircuits.Cash.Proof.aj ℝ q6 q78 q338)
     have q462 := @RankCircuits.Cash.Proof.aj ℝ q6 q76 (RankCircuits.Cash.Proof.node q78 q338)
     have q463 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q456 q461 q462
     have q465 := Grains.Proof.step _ _ _ q26 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q25)) 212 212 _ 0 _ _ (Grains.Proof.nil q8) rfl
     have q466 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q23 q24) (Grains.Proof.head _ _ _ _ q25) 0 0 _ 0 q69 q69 q465 rfl
     have q467 := Grains.Proof.step _ _ _ q23 q24 52 53 _ 1 q69 q69 q466 rfl
     have q468 := Grains.Proof.step _ _ _ q22 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 32 q71 q77 q467 rfl
     have q469 := Grains.Proof.step _ _ _ q21 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1024 q71 q77 q468 rfl
     have q470 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q20 0 0 _ 1024 q71 q77 q469 rfl
     let q471 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q77
     have q472 := Grains.Proof.repay 1000000 1024 13 q71 q77 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q71) q471)
       (Grains.Proof.b_one 1000000 rfl) q470 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q71) rfl
     have q474 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q77) rfl
     let q475 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q71
     let q476 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q77
     have q477 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q473 q474 (@RankCircuits.Cash.Proof.aj ℝ q6 q475 q476)
     have q478 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q472 q38 q477
     have q479 := Grains.Proof.step _ _ _ q23 q24 0 53 _ 53 q69 q69 q466 rfl
     have q480 := Grains.Proof.step _ _ _ q22 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 1696 q69 q77 q479 rfl
     have q481 := Grains.Proof.step _ _ _ q21 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 54272 q69 q77 q480 rfl
     have q482 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q20 0 0 _ 54272 q69 q77 q481 rfl
     have q483 := Grains.Proof.repay 1000000 54272 13 q69 q77 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q69) q471)
       (Grains.Proof.b_one 1000000 rfl) q482 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q471)
     have q484 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q69) rfl
     have q485 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q77) rfl
     let q486 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q69
     have q487 := @RankCircuits.Cash.Proof.aj ℝ q6 q486 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q77)
     have q488 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q484 q485 q487
     have q489 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q483 q50 q488
     have q490 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q77 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     let q491 := RankCircuits.Cash.Proof.node q486 q475
     have q492 := @RankCircuits.Cash.Proof.aj ℝ q6 q491 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q77)
     have q493 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q475 q486) q490 q492
     have q494 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q478 q489 q493
     have q495 := Grains.Proof.step _ _ _ q26 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q25)) 0 212 _ 212 _ _ (Grains.Proof.nil q8) rfl
     have q496 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q23 q24) (Grains.Proof.head _ _ _ _ q25) 0 0 _ 212000000 RankCircuits.Cash.Proof.eps q69 q495 rfl
     have q497 := Grains.Proof.step _ _ _ q23 q24 57 53 _ 13567999996 RankCircuits.Cash.Proof.eps q69 q496 rfl
     have q498 := Grains.Proof.step _ _ _ q22 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 434175999872 q334 q77 q497 rfl
     have q499 := Grains.Proof.step _ _ _ q21 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 13893631995904 q334 q77 q498 rfl
     have q500 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q20 0 0 _ 13893631995904 q334 q77 q499 rfl
     have q501 := Grains.Proof.repay 1000000 13893631995904 13 q334 q77 (RankCircuits.Cash.Proof.node q471 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q334))
       (Grains.Proof.b_one 1000000 rfl) q500 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q471)
     have q502 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q334) rfl
     let q503 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q334
     have q504 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q474 q502 (@RankCircuits.Cash.Proof.aj ℝ q6 q476 q503)
     have q505 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q501 q38 q504
     have q506 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q77 (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     let q507 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q77
     have q508 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q506 (@RankCircuits.Cash.Proof.aj ℝ q6 q507 q503)
     have q509 := @RankCircuits.Cash.Proof.aj ℝ q6 q491 (RankCircuits.Cash.Proof.node q507 q503)
     have q510 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q508 q509
     have q511 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q494 q505 q510
     have q512 := Grains.Proof.pre_pos _ 212 _ q61 Grains.Proof.eps_pos
     have q513 := Grains.Proof.pre_pos _ 53 _ (Grains.Proof.lower _ _ _ q23 q24) q512
     have q514 := Grains.Proof.pos (⟨249999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q513 rfl
     have q515 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q77 (⟨1, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨249999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
     have q516 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q515 (@RankCircuits.Cash.Proof.aj ℝ q6 q471 q503)
     have q517 := @RankCircuits.Cash.Proof.aj ℝ q6 q491 (RankCircuits.Cash.Proof.node q471 q503)
     have q518 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q516 q517
     have q519 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q511 q514 q518
     have q521 := fun (q1 : ¬q2 ≤ State.pot s.base + Nat.cast (Schedule.mass σ) * burden r + q3 / q5) => have q180 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q179
       (@RankCircuits.Cash.Proof.negLE ℝ _ q2 _ q1) :); have q195 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q180 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q96 rfl) q194 :);
       have q205 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q195 (RankCircuits.Cash.Proof.heqMul _ _ _ q204 q200) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
       have q222 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q205 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q95 rfl) q221 :);
       have q223 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q159 q222 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ q218 _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q218 q217 _ _ q218
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q156 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q218)) (@RankCircuits.Cash.Proof.both ℝ _ q153 q154 q211 q210 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q153 q211)
       (@RankCircuits.Cash.Proof.ajs ℝ _ q154 q210) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q218 _)) :); have q239 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q96 rfl) q223 q238 :); have q262 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q239 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q261 rfl) q260 :);
       have q421 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q262 q410 q420 :); have q432 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q95 rfl) q421 q431 :); have q454 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q432 q446 q453 :);
       have q464 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q94 q454 q463 :);
       have q520 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q464 q519 (@RankCircuits.Cash.Proof.both ℝ _ q76 _ q491 _ _ _ _
       (@RankCircuits.Cash.Proof.both ℝ _ q70 q72 q486 q475 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q69 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q71 _ _ (@Eq.refl Bool true)) q174)
       (@RankCircuits.Cash.Proof.both ℝ _ q78 q338 q471 q503 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q77 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q334 _ _ (@Eq.refl Bool true)) q174) q174) :);
       (RankCircuits.Cash.Proof.hfalse q520 :)
     exact Classical.byContradiction q521)
  · unfold haze
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Schedule.tank σ
     let q3 : ℝ := Nat.cast P.s.G
     let q4 := q3 ^ 60
     let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q6 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
     let q7 : ℝ := Nat.cast (Scale.T P.s)
     have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q6) rfl
     have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q8
     have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 1 q6) rfl
     have q11 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q9 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q10
     have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 3 3 q6) rfl
     have q13 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q11 q12
     have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 6 6 q6) rfl
     have q15 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q13 q14
     have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre q7 12 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q17 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q15 q16) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q18 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q17 (@Schedule.tank_ge P B r σ)
     have q19 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q20 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.normNatZero ℝ q5) q19
     have q21 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q20 (@RankCircuits.Cash.Proof.normNatZero ℝ q5) q19
     let q22 := RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q23 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q22)
     have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 (@Eq.refl Bool true)
     have q25 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q4⁻¹)) q24
     have q26 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 q2 q4) q25
     let q27 := RankCircuits.Cash.Proof.pre q2 1 q22
     have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q27) (@Eq.refl Bool true)
     have q29 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q21 q26 q28
     have q30 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q31 := @RankCircuits.Cash.Proof.normNeg ℝ _ ((1 + Nat.cast 0 + Nat.cast 0) * (q2 / q4)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q27) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q27) q29 q30
     have q32 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (we a)) q31 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q34 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q35 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q34
     have q36 := Grains.Proof.lower _ _ _ q35 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q37 := Grains.Proof.lower _ _ _ q36 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q38 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q39 := Grains.Proof.pre_pos _ 60 _ (Grains.Proof.lower _ _ _ q37 q38) Grains.Proof.eps_pos
     let q40 := RankCircuits.Cash.Proof.pre (we a) 1 RankCircuits.Cash.Proof.eps
     have q41 := RankCircuits.Cash.Proof.preR q3 _ _ _ 60 (@RankCircuits.Cash.Proof.epsR ℝ q5 q40)
     have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
     have q43 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q27 RankCircuits.Cash.Proof.eps q27 60 (@RankCircuits.Cash.Proof.epsR ℝ q5 q27)
     have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q43 (@Eq.refl Bool true)
     have q45 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 60 q40)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 60 q27))
     have q46 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q42 q44 q45
     have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q6) rfl
     have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q6) rfl
     have q50 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3)) q49
     have q51 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q50 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q48
     have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 3 q6) rfl
     have q53 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q51 q52
     have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 1 q6) rfl
     have q55 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q53 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q54
     have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 7 7 q6) rfl
     have q57 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q55 q56
     have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 14 1 q6) rfl
     have q59 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q57 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q58
     have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 15 15 q6) rfl
     have q61 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q59 q60
     have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 30 30 q6) rfl
     have q63 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q61 q62
     have q64 := RankCircuits.Cash.Proof.preL q3 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q5 q22)
     have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
     have q66 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 60 q22)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q67 := Grains.Proof.invert _ _ _ _ _ q63 (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q4⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q39 rfl) q65 q66
     have q68 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)
     have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q68 rfl
     have q70 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q22 RankCircuits.Cash.Proof.eps q22 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q22)
     have q71 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q22 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps) q27 60 q70
     have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 (@Eq.refl Bool true)
     have q73 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q69 q72 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q76 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q77 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q37 q38) (Grains.Proof.head _ _ _ _ q76)
     have q78 := Grains.Proof.lower _ _ _ q77 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q76))
     have q79 := Grains.Proof.pre_pos _ 400 _ q78 Grains.Proof.eps_pos
     have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 12 400 q6) rfl
     have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q3 q40 _ _ 60 (@RankCircuits.Cash.Proof.preR ℝ _ q7 q40 _ q40 400 (@RankCircuits.Cash.Proof.epsR ℝ q5 q40))) rfl
     let q82 := RankCircuits.Cash.Proof.pre q7 412 RankCircuits.Cash.Proof.eps
     let q83 := RankCircuits.Cash.Proof.pre q7 400 q40
     let q84 := RankCircuits.Cash.Proof.pre q3 60 q83
     have q85 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q82) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q84)
     have q86 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q80 q81 q85
     let q88 := q7 ^ 400
     let q89 := RankCircuits.Cash.Proof.pre q88⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q89) (@Eq.refl Bool true)
     have q91 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q88⁻¹)) q90
     have q92 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 q88) q91
     have q93 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q94 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (we a)) q93
     have q95 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q92 q94 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q96 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q95 h
     have q97 := RankCircuits.Cash.Proof.preR q7 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q5 q40)
     have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q97 rfl
     have q99 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q89 RankCircuits.Cash.Proof.eps q89 400 (@RankCircuits.Cash.Proof.epsR ℝ q5 q89)
     have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 (@Eq.refl Bool true)
     let q101 := RankCircuits.Cash.Proof.pre q7 400 q89
     let q102 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q101
     have q103 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q83) q102
     have q104 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q98 q100 q103
     have q105 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q96 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q79 rfl) q104
     have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 24 1 q6) rfl
     have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 12 12 q6) rfl
     have q108 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q15 q107
     have q109 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q108 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q106
     have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 25 25 q6) rfl
     have q111 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q109 q110
     have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 50 50 q6) rfl
     have q113 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q111 q112
     have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 100 100 q6) rfl
     have q115 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q113 q114
     have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 200 200 q6) rfl
     have q117 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q115 q116
     have q118 := RankCircuits.Cash.Proof.preL q7 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q5 q89)
     have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q118 rfl
     have q120 := @RankCircuits.Cash.Proof.ajs ℝ q5 q102 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q121 := Grains.Proof.invert q88 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 400 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q89) q102 (RankCircuits.Cash.Proof.node
       (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q102) q117 (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q88⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q79 rfl) q119 q120
     have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q6 rfl
     have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q101) (@Eq.refl Bool true)
     have q124 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q101)
     have q125 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q122 q123 q124
     have q126 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q105 (RankCircuits.Cash.Proof.heqMul _ _ _ q121 q125) (@RankCircuits.Cash.Proof.both ℝ _ _ q102 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q101 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
     let q127 := RankCircuits.Cash.Proof.pre q3 60 RankCircuits.Cash.Proof.eps
     have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q127) rfl
     have q129 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q83 RankCircuits.Cash.Proof.eps q83 60 (@RankCircuits.Cash.Proof.epsR ℝ q5 q83)
     have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q129 (@Eq.refl Bool true)
     have q131 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q127) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q84)
     have q132 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q128 q130 q131
     have q133 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q126 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q39 rfl) q132
     have q135 := Grains.Proof.step _ _ _ q77 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q76)) 0 412 _ 412 _ _ (Grains.Proof.nil q7) rfl
     have q136 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q37 q38) (Grains.Proof.head _ _ _ _ q76) 0 0 _ 412000000 RankCircuits.Cash.Proof.eps q82 q135 rfl
     have q137 := Grains.Proof.step _ _ _ q37 q38 60 0 _ 26367999940 RankCircuits.Cash.Proof.eps q82 q136 rfl
     have q138 := Grains.Proof.step _ _ _ q36 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 843775998080 q127 q82 q137 rfl
     have q139 := Grains.Proof.step _ _ _ q35 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 27000831938560 q127 q82 q138 rfl
     have q140 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q34 0 0 _ 27000831938560 q127 q82 q139 rfl
     let q141 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q82
     have q142 := Grains.Proof.repay 1000000 27000831938560 13 q127 q82 (RankCircuits.Cash.Proof.node q141 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q127))
       (Grains.Proof.b_one 1000000 rfl) q140 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q143 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q82) rfl
     have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q127) rfl
     let q146 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q127
     have q147 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q82) q146
     have q148 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q144 q145 q147
     have q149 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q142 q143 q148
     have q150 := Grains.Proof.pre_pos _ 412 _ q78 Grains.Proof.eps_pos
     have q151 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q150 rfl
     have q152 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q82 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
     have q153 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q152 (@RankCircuits.Cash.Proof.aj ℝ q5 q141 q146)
     have q154 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q149 q151 q153
     have q156 := fun (q1 : ¬we a ≤ (1 + Nat.cast 0 + Nat.cast 0) * (q2 / q4)) => have q33 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q32 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q47 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q33 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q39 rfl) q46 :); have q74 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q47
       (RankCircuits.Cash.Proof.heqMul _ _ _ q67 q73) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
       (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q75 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q18 q74 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q87 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q75
       (Grains.Proof.pos (⟨1, 0, 0⟩) _ q79 rfl) q86 :); have q134 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q87 q133 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q84 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
       have q155 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q134 q154 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q141 q146 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q82 _ _
       (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q127 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q155 :)
     exact Classical.byContradiction q156)

include s in
/-- A seal rules out a threat: run the scheduled route; at last checkpoint,
collection on redemption bill contradicts allowance shortfall. -/
theorem deny (game : r.Threat E) : False := by
  obtain ⟨σ⟩ := r.schedule
  obtain ⟨x,h⟩ := s.run σ game (s.seed σ) σ.route le_rfl le_rfl σ.runs_le
  have n := h.near le_rfl σ.runs_le
  have g := range_of_route σ.route le_rfl le_rfl
  obtain ⟨b,rep,len,price⟩ := n.redeem r σ.mass (by (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 := Scale.T P.s ^ 30
                                                     let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                     have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (Schedule.mass σ))
                                                     have q5 := @RankCircuits.Cash.Rules.castNatPow ℝ q3 (Scale.T P.s) 30
                                                     have q6 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                                     let q7 : ℝ := Nat.cast (Scale.T P.s)
                                                     have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q6) rfl
                                                     have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q8
                                                     have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 1 q6) rfl
                                                     have q11 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q9 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q7) q10
                                                     have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 3 3 q6) rfl
                                                     have q13 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q11 q12
                                                     have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 6 1 q6) rfl
                                                     have q15 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q13 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q7) q14
                                                     have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 7 7 q6) rfl
                                                     have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q15 q16
                                                     have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 14 1 q6) rfl
                                                     have q19 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q17 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q7) q18
                                                     have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 15 15 q6) rfl
                                                     have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q19 q20
                                                     have q22 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ (Eq.trans q5 q21) (@RankCircuits.Cash.Proof.normOne ℝ q3) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                     have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     let q24 := RankCircuits.Cash.Proof.pre q7 30 RankCircuits.Cash.Proof.eps
                                                     have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q26 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                                     have q27 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q23 q25 q26
                                                     have q28 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q2) RankCircuits.Cash.Proof.eps) _ _ q22 q27
                                                     have q29 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 q28 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                     have q31 := @RankCircuits.Cash.Proof.sendCmp ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Schedule.mass σ) (Scale.T P.s ^ 15 :) (@Schedule.mass_le P B r σ)
                                                     have q32 := @RankCircuits.Cash.Rules.castNatPow ℝ q3 (Scale.T P.s) 15
                                                     have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast (Schedule.mass σ)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     let q34 := RankCircuits.Cash.Proof.pre q7 15 RankCircuits.Cash.Proof.eps
                                                     have q35 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q34) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast
                                                       (Schedule.mass σ)) 1 RankCircuits.Cash.Proof.eps))
                                                     have q36 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q32 q19) (RankCircuits.Cash.Proof.normNeg _ _ _ q4 q33) q35
                                                     have q38 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                     have q39 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q38
                                                     have q40 := Grains.Proof.lower _ _ _ q39 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                     have q41 := Grains.Proof.lower _ _ _ q40 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                     have q42 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                     have q43 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                     have q44 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q41 q42) (Grains.Proof.head _ _ _ _ q43)
                                                     have q45 := Grains.Proof.step _ _ _ q44 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail _ _ 64 _ q43)) 15 30 _ 15 _ _ (Grains.Proof.nil q7) rfl
                                                     have q46 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q41 q42) (Grains.Proof.head _ _ _ _ q43) 0 0 _ 15000000 q34 q24 q45 rfl
                                                     have q47 := Grains.Proof.step _ _ _ q41 q42 0 0 _ 960000000 q34 q24 q46 rfl
                                                     have q48 := Grains.Proof.step _ _ _ q40 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                       (Scale.grain P.s))))) 0 0 _ 30720000000 q34 q24 q47 rfl
                                                     have q49 := Grains.Proof.step _ _ _ q39 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 983040000000 q34 q24 q48 rfl
                                                     have q50 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 983040000000 q34 q24 q49 rfl
                                                     have q51 := Grains.Proof.repay 1000000 983040000000 13 q34 q24 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24) (RankCircuits.Cash.Proof.leaf
                                                       ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q34)) (Grains.Proof.b_one 1000000 rfl) q50 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                     have q52 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                     have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q24) rfl
                                                     have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q34) rfl
                                                     have q55 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q24)
                                                       (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
                                                     have q56 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q53 q54 q55
                                                     have q57 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q51 q52 q56
                                                     have q58 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                                     have q59 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q57 q58 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                     have q60 := Grains.Proof.lower _ _ _ q44 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail _ _ 64 _ q43))
                                                     have q61 := Grains.Proof.pre_pos _ 30 _ q60 Grains.Proof.eps_pos
                                                     have q62 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q61 rfl
                                                     have q63 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q24 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                       (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                                     have q64 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24)
                                                     have q65 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                       ⟨1, 0, 0⟩ q24)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
                                                     have q66 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q63 q64) q65
                                                     have q67 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q59 q62 q66
                                                     have q69 := fun (q1 : ¬Schedule.mass σ ≤ q2) => have q30 := (@RankCircuits.Cash.Proof.sendGap ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) q2 (Schedule.mass σ) rfl
                                                       (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q37 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q29 q30)
                                                       (RankCircuits.Cash.Proof.certify _ _ _ _ q36 q31) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q33 (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q68 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q37 q67
                                                       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q24 _ _ rfl) q26) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q34 _ _ rfl) q26) :); (RankCircuits.Cash.Proof.hfalse q68 :)
                                                     exact Classical.byContradiction q69)) σ.dues g.on g.card
  have low := n.collect h.gap h.holds σ.runs_le σ.forces_step b (s.frame rep g.on g.card) rep len
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q3 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Schedule.tank σ)
   have q4 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
   let q5 : ℝ := Nat.cast (Scale.T P.s)
   have q6 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q4) rfl
   have q7 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q6
   have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 1 q4) rfl
   have q9 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q7 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q5) q8
   have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 3 3 q4) rfl
   have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 6 6 q4) rfl
   have q12 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q9 q10) q11
   let q13 := RankCircuits.Cash.Proof.pre q5 12 RankCircuits.Cash.Proof.eps
   have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q3 (RankCircuits.Cash.Proof.normNeg _ _ _ q12 q14) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q16 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q15 (@Schedule.tank_ge P B r σ)
   have q17 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q18 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q17
   have q19 := Grains.Proof.lower _ _ _ q18 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q20 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q21 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   let q22 : ℝ := Nat.cast P.s.G
   have q23 := Grains.Proof.step _ _ _ q20 q21 0 61 _ 61 _ _ (Grains.Proof.nil q22) rfl
   let q24 := RankCircuits.Cash.Proof.pre q22 61 RankCircuits.Cash.Proof.eps
   have q25 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 1952 RankCircuits.Cash.Proof.eps q24 q23 rfl
   have q26 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 62464 RankCircuits.Cash.Proof.eps q24 q25 rfl
   have q27 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 62464 RankCircuits.Cash.Proof.eps q24 q26 rfl
   let q28 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24
   have q29 := Grains.Proof.repay 1000000 62464 13 RankCircuits.Cash.Proof.eps q24 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q28) (Grains.Proof.b_one 1000000 rfl) q27 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q30 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 2, 0⟩) q4 rfl
   have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@RankCircuits.Cash.Proof.epsR ℝ q2 q24) rfl
   have q33 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q24)
   have q34 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q31 q32 q33
   have q35 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q29 q30 q34
   have q36 := Grains.Proof.pre_pos _ 61 _ (Grains.Proof.lower _ _ _ q20 q21) Grains.Proof.eps_pos
   have q37 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q36 rfl
   have q38 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q28
   have q39 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q24 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q40 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q35 q37 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q39 q38)
   have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q13) rfl
   have q42 := RankCircuits.Cash.Proof.preR q22 _ _ _ 61 (@RankCircuits.Cash.Proof.epsR ℝ q2 q13)
   have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q42 rfl
   let q44 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q13
   let q45 := RankCircuits.Cash.Proof.pre q22 61 q13
   let q46 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q45
   have q47 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q41 q43 (@RankCircuits.Cash.Proof.aj ℝ q2 q44 q46)
   let q48 := RankCircuits.Cash.Proof.pre (Schedule.tank σ) 1 RankCircuits.Cash.Proof.eps
   have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q48) rfl
   have q50 := RankCircuits.Cash.Proof.preR q22 _ _ _ 61 (@RankCircuits.Cash.Proof.epsR ℝ q2 q48)
   have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q50 rfl
   let q52 := RankCircuits.Cash.Proof.pre q22 61 q48
   have q53 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q48) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q52)
   have q54 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q49 q51 q53
   have q55 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q47 q54 (@RankCircuits.Cash.Proof.both ℝ _ q44 q46 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q44 _) (@RankCircuits.Cash.Proof.aj ℝ _ q46 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q56 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q16 q40 q55
   have q57 := Grains.Proof.pre_pos _ 3 _ (Grains.Proof.lower _ _ _ q20 q21) Grains.Proof.eps_pos
   have q58 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (State.pot s.base)
   have q59 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (Schedule.mass σ))
   have q60 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (proceeds s r x)
   have q61 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre (proceeds s r x) 1 RankCircuits.Cash.Proof.eps)
   have q62 := RankCircuits.Cash.Proof.preL (Nat.cast (Schedule.mass σ)) _ _ _ 1 q61
   have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 rfl
   have q64 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q59 q60 q63
   have q65 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q58 q64 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q66 := q22 ^ 3
   have q67 := @RankCircuits.Cash.Rules.div_rule ℝ q2 (Schedule.tank σ) q66
   let q68 := RankCircuits.Cash.Proof.pre q66⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q69 := RankCircuits.Cash.Proof.preL (Schedule.tank σ) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q68)
   have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 (@Eq.refl Bool true)
   have q71 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q3 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (q66⁻¹)) q70
   let q72 := RankCircuits.Cash.Proof.pre (Schedule.tank σ) 1 q68
   have q73 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q74 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q67 q71) q73
   have q75 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q65 q74 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q76 := allowance s σ σ.units σ.units σ.runs x
   let q77 := RankCircuits.Cash.Proof.pre q76 1 RankCircuits.Cash.Proof.eps
   have q78 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q79 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q76) q78
   let q80 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q72
   let q81 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q77
   let q82 := RankCircuits.Cash.Proof.pre (State.pot s.base) 1 RankCircuits.Cash.Proof.eps
   let q83 := RankCircuits.Cash.Proof.node q80 q81
   have q84 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q82) q83
   have q85 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q2 q80 q81) q84
   let q86 := RankCircuits.Cash.Proof.pre (Nat.cast (Schedule.mass σ)) 1 (RankCircuits.Cash.Proof.pre (proceeds s r x) 1 RankCircuits.Cash.Proof.eps)
   have q87 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q82) q83) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q86)
   have q88 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q75 q79 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q85 q87)
   have q89 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q88 (@shortfall P E W B s r σ x)
   have q90 := @RankCircuits.Cash.Proof.preR ℝ _ q22 q72 RankCircuits.Cash.Proof.eps q72 3 (@RankCircuits.Cash.Proof.epsR ℝ q2 q72)
   have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q90 (@Eq.refl Bool true)
   have q92 := @RankCircuits.Cash.Proof.preR ℝ _ q22 q77 RankCircuits.Cash.Proof.eps q77 3 (@RankCircuits.Cash.Proof.epsR ℝ q2 q77)
   have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q92 (@Eq.refl Bool true)
   let q94 := RankCircuits.Cash.Proof.pre q22 3 q72
   let q95 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q94
   let q96 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q22 3 q77)
   have q97 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q91 q93 (@RankCircuits.Cash.Proof.ajs ℝ q2 q95 q96)
   have q98 := RankCircuits.Cash.Proof.preR q22 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ q2 q82)
   have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q98 rfl
   let q100 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q22 3 q82)
   let q101 := RankCircuits.Cash.Proof.node q96 q95
   have q102 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q99 q97 (@RankCircuits.Cash.Proof.ajs ℝ q2 q100 q101)
   have q103 := @RankCircuits.Cash.Proof.preR ℝ _ q22 q86 RankCircuits.Cash.Proof.eps q86 3 (@RankCircuits.Cash.Proof.epsR ℝ q2 q86)
   have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q103 (@Eq.refl Bool true)
   let q105 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q22 3 q86)
   have q106 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.node q101 q100) q105
   have q107 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q102 q104 q106
   have q108 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q89 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q57 rfl) q107
   have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q22 _ _ _ 2 1 q4) rfl
   have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q22 _ _ _ 1 1 q4) rfl
   have q111 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q22 _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q22)) q110
   have q112 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q111 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q22) q109
   have q113 := RankCircuits.Cash.Proof.preL q22 _ _ _ 3 (@RankCircuits.Cash.Proof.epsL ℝ q2 q68)
   have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 rfl
   have q115 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q22 3 q68)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q116 := Grains.Proof.invert _ _ _ _ _ q112 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (q66⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q57 rfl) q114 q115
   have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q48) rfl
   have q118 := @RankCircuits.Cash.Proof.preR ℝ _ (Schedule.tank σ) q68 RankCircuits.Cash.Proof.eps q68 1 (@RankCircuits.Cash.Proof.epsR ℝ q2 q68)
   have q119 := @RankCircuits.Cash.Proof.preL ℝ _ q22 q68 q48 q72 3 q118
   have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q119 (@Eq.refl Bool true)
   have q121 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q117 q120 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q122 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q123 := @RankCircuits.Cash.Proof.ajs ℝ q2 q96 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q48)
   let q124 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q48) q96
   have q125 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q123 q122 (@RankCircuits.Cash.Proof.azr ℝ q2 q124)
   have q126 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q125 (@RankCircuits.Cash.Proof.aj ℝ q2 q124 q100)
   have q127 := @RankCircuits.Cash.Proof.aj ℝ q2 q105 (RankCircuits.Cash.Proof.node q124 q100)
   have q128 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q126 q127
   have q129 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q108 (RankCircuits.Cash.Proof.heqMul _ _ _ q116 q121) q128
   have q130 := Grains.Proof.pre_pos _ 64 _ (Grains.Proof.lower _ _ _ q20 q21) Grains.Proof.eps_pos
   have q131 := RankCircuits.Cash.Proof.preR q22 _ _ _ 64 (@RankCircuits.Cash.Proof.epsR ℝ q2 q48)
   have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q131 rfl
   have q133 := RankCircuits.Cash.Proof.preB q22 _ _ _ 3 64 (@RankCircuits.Cash.Proof.epsR ℝ q2 q77)
   have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q133 rfl
   let q135 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q22 64 q48)
   let q136 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q22 67 q77)
   have q137 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q132 q134 (@RankCircuits.Cash.Proof.aj ℝ q2 q135 q136)
   have q138 := RankCircuits.Cash.Proof.preB q22 _ _ _ 3 64 (@RankCircuits.Cash.Proof.epsR ℝ q2 q82)
   have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q138 rfl
   let q140 := RankCircuits.Cash.Proof.node q135 q136
   let q141 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q22 67 q82)
   have q142 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q137 q139 (@RankCircuits.Cash.Proof.aj ℝ q2 q140 q141)
   have q143 := RankCircuits.Cash.Proof.preB q22 _ _ _ 3 64 (@RankCircuits.Cash.Proof.epsR ℝ q2 q86)
   have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q143 rfl
   let q145 := RankCircuits.Cash.Proof.pre q22 67 q86
   let q146 := RankCircuits.Cash.Proof.node q140 q141
   have q147 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q145) q146
   have q148 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q144 q142 q147
   have q149 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q129 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q130 rfl) q148
   have q150 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Bill.claim b x.w)
   let q151 := DFunLike.coe volume σ.last
   let q152 := q22 ^ 64
   let q153 := RankCircuits.Cash.Proof.pre q152⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q154 := RankCircuits.Cash.Proof.preL q151 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q153)
   have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q154 (@Eq.refl Bool true)
   have q156 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q151) (@RankCircuits.Cash.Proof.normAtom ℝ q2 (q152⁻¹)) q155
   have q157 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 q151 q152) q156
   have q158 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q150 q157 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q159 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q158 (@RankCircuits.Cash.Proof.normOne ℝ q2) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q160 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q161 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q86
   have q162 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast (Schedule.mass σ) * proceeds s r x) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q86) q161 q64 q160
   let q163 := RankCircuits.Cash.Proof.pre (Bill.claim b x.w) 1 RankCircuits.Cash.Proof.eps
   let q164 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q163
   let q165 := RankCircuits.Cash.Proof.pre q151 1 q153
   have q166 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q165)) (RankCircuits.Cash.Proof.node q164 q161)
   have q167 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q2 q164 q161) q166
   have q168 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q159 q162 q167
   have q169 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q168 price
   let q170 := RankCircuits.Cash.Proof.pre q22 64 RankCircuits.Cash.Proof.eps
   have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q170) rfl
   have q172 := @RankCircuits.Cash.Proof.preR ℝ _ q22 q165 RankCircuits.Cash.Proof.eps q165 64 (@RankCircuits.Cash.Proof.epsR ℝ q2 q165)
   have q173 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q172 (@Eq.refl Bool true)
   let q174 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q170
   let q175 := RankCircuits.Cash.Proof.pre q22 64 q165
   have q176 := @RankCircuits.Cash.Proof.aj ℝ q2 q174 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q175)
   have q177 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q171 q173 q176
   have q178 := RankCircuits.Cash.Proof.preR q22 _ _ _ 64 (@RankCircuits.Cash.Proof.epsR ℝ q2 q163)
   have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q178 rfl
   have q180 := RankCircuits.Cash.Proof.preR q22 _ _ _ 64 (@RankCircuits.Cash.Proof.epsR ℝ q2 q86)
   have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q180 rfl
   let q182 := RankCircuits.Cash.Proof.pre q22 64 q163
   let q183 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q182
   have q184 := @RankCircuits.Cash.Proof.aj ℝ q2 q183 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q22 64 q86))
   have q185 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q179 q181 q184
   have q186 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q177 q185 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q187 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q169 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q130 rfl) q186
   have q188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q22 _ _ _ 4 4 q4) rfl
   have q189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q22 _ _ _ 2 2 q4) rfl
   have q190 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q111 q189
   have q191 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q190 q188
   have q192 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q22 _ _ _ 8 8 q4) rfl
   have q193 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q191 q192
   have q194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q22 _ _ _ 16 16 q4) rfl
   have q195 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q193 q194
   have q196 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q22 _ _ _ 32 32 q4) rfl
   have q197 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q195 q196
   have q198 := RankCircuits.Cash.Proof.preL q22 _ _ _ 64 (@RankCircuits.Cash.Proof.epsL ℝ q2 q153)
   have q199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q198 rfl
   have q200 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q22 64 q153)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q201 := Grains.Proof.invert _ _ _ _ _ q197 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (q152⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q130 rfl) q199 q200
   have q202 := @RankCircuits.Cash.Proof.preR ℝ _ q151 q153 RankCircuits.Cash.Proof.eps q153 1 (@RankCircuits.Cash.Proof.epsR ℝ q2 q153)
   let q203 := RankCircuits.Cash.Proof.pre q151 1 RankCircuits.Cash.Proof.eps
   have q204 := @RankCircuits.Cash.Proof.preL ℝ _ q22 q153 q203 q165 64 q202
   have q205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q204 (@Eq.refl Bool true)
   have q206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q203) (@Eq.refl Bool true)
   have q207 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q203) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q175)
   have q208 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q206 q205 q207
   have q209 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q187 (RankCircuits.Cash.Proof.heqMul _ _ _ q201 q208) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q174 _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q174 _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q175 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q22 _ _ _ 64 3 q4) rfl
   have q211 := @RankCircuits.Cash.Proof.preR ℝ _ q22 q203 RankCircuits.Cash.Proof.eps q203 3 (@RankCircuits.Cash.Proof.epsR ℝ q2 q203)
   have q212 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q211 (@Eq.refl Bool true)
   let q213 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q22 67 RankCircuits.Cash.Proof.eps)
   let q214 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q22 3 q203)
   have q215 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q210 q212 (@RankCircuits.Cash.Proof.ajs ℝ q2 q213 q214)
   have q216 := RankCircuits.Cash.Proof.preB q22 _ _ _ 64 3 (@RankCircuits.Cash.Proof.epsR ℝ q2 q163)
   have q217 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q216 rfl
   have q218 := RankCircuits.Cash.Proof.preB q22 _ _ _ 64 3 (@RankCircuits.Cash.Proof.epsR ℝ q2 q86)
   have q219 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q218 rfl
   let q220 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q22 67 q163)
   let q221 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q145
   have q222 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q217 q219 (@RankCircuits.Cash.Proof.ajs ℝ q2 q220 q221)
   let q223 := RankCircuits.Cash.Proof.node q214 q213
   have q224 := @RankCircuits.Cash.Proof.ajs ℝ q2 q223 (RankCircuits.Cash.Proof.node q221 q220)
   have q225 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q215 q222 q224
   have q226 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q209 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q57 rfl) q225
   have q227 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q149 q226 (@RankCircuits.Cash.Proof.both ℝ _ _ q146 _ q223 q220 _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q221 q220 _ _ q220
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q145 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q220)) (@RankCircuits.Cash.Proof.ajs ℝ _ q146 q223) (@RankCircuits.Cash.Proof.aj ℝ _ q220 _))
   have q228 := RankCircuits.Cash.Proof.preB q22 _ _ _ 3 61 (@RankCircuits.Cash.Proof.epsL ℝ q2 q48)
   have q229 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q228 rfl
   have q230 := @RankCircuits.Cash.Proof.preB ℝ _ q22 RankCircuits.Cash.Proof.eps q77 q77 3 64 (@RankCircuits.Cash.Proof.epsL ℝ q2 q77)
   have q231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q230 (@Eq.refl Bool true)
   have q232 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q229 q231 (@RankCircuits.Cash.Proof.aj ℝ q2 q135 q136)
   have q233 := RankCircuits.Cash.Proof.preB q22 _ _ _ 3 64 (@RankCircuits.Cash.Proof.epsL ℝ q2 q82)
   have q234 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q233 rfl
   have q235 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q234 q232 (@RankCircuits.Cash.Proof.ajs ℝ q2 q141 q140)
   have q236 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q22 _ _ _ 3 64 q4) rfl
   have q237 := RankCircuits.Cash.Proof.preL q22 _ _ _ 3 (@RankCircuits.Cash.Proof.epsL ℝ q2 q203)
   have q238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q237 rfl
   have q239 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q236 q238 (@RankCircuits.Cash.Proof.ajs ℝ q2 q213 q214)
   have q240 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q239 q235 (@RankCircuits.Cash.Proof.aj ℝ q2 q223 q146)
   have q241 := RankCircuits.Cash.Proof.preB q22 _ _ _ 3 64 (@RankCircuits.Cash.Proof.epsL ℝ q2 q163)
   have q242 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q241 rfl
   have q243 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.node q223 q146) q220
   have q244 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q240 q242 q243
   have q245 := Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.ge _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q57 rfl) q227 q244
   have q246 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q48) rfl
   have q247 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q3 q246
   have q248 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q203 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q249 := @RankCircuits.Cash.Proof.normNeg ℝ _ q151 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q203) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q203) (@RankCircuits.Cash.Proof.normAtom ℝ q2 q151) q248
   let q250 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q48
   have q251 := @RankCircuits.Cash.Proof.ajs ℝ q2 q250 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q203)
   have q252 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q247 q249 q251
   have q253 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q252 (Range.vol g)
   have q254 := @RankCircuits.Cash.Proof.left1 ℝ _ q174 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q203) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q203) RankCircuits.Cash.Proof.z q174 q248 (@RankCircuits.Cash.Proof.azr ℝ q2 q174)
   let q255 := RankCircuits.Cash.Proof.pre q22 64 q82
   let q256 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q255
   let q257 := RankCircuits.Cash.Proof.pre q22 64 q77
   let q258 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q257
   let q259 := RankCircuits.Cash.Proof.node q256 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q52) q258)
   have q260 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q254 (@RankCircuits.Cash.Proof.aj ℝ q2 q174 q259)
   have q261 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node q174 q259) (RankCircuits.Cash.Proof.node q183 q250)
   have q262 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q260 (@RankCircuits.Cash.Proof.aj ℝ q2 q183 q250) q261
   have q263 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q245 q253 q262
   have q264 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q265 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q52) q258 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q52) RankCircuits.Cash.Proof.z q258 q264 (@RankCircuits.Cash.Proof.azl ℝ q2 q258)
   have q266 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q265 (@RankCircuits.Cash.Proof.aj ℝ q2 q256 q258)
   let q267 := RankCircuits.Cash.Proof.node q174 q44
   let q268 := RankCircuits.Cash.Proof.node q256 q258
   have q269 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q2 q44 q174) q266 (@RankCircuits.Cash.Proof.aj ℝ q2 q267 q268)
   have q270 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q48 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q271 := @RankCircuits.Cash.Proof.left1 ℝ _ q46 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q48) q250 RankCircuits.Cash.Proof.z q46 q270 (@RankCircuits.Cash.Proof.azr ℝ q2 q46)
   have q272 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q271 (@RankCircuits.Cash.Proof.aj ℝ q2 q183 q46)
   have q273 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node q267 q268) (RankCircuits.Cash.Proof.node q183 q46)
   have q274 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q269 q272 q273
   have q275 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q56 q263 q274
   have q276 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q277 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q276
   have q278 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ q164 _ q58 q150 (@RankCircuits.Cash.Proof.aj ℝ _ _ q164)) q277 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q164 _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q164))
   have q279 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q163 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q280 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
   have q281 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q282 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q283 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q281 q282 q280
   have q284 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q283 q279 q280
   have q285 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q76) (RankCircuits.Cash.Proof.normNeg _ _ _ q278 q284) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q286 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q285 low
   have q287 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q170) rfl
   have q288 := RankCircuits.Cash.Proof.preR q22 _ _ _ 64 (@RankCircuits.Cash.Proof.epsR ℝ q2 q82)
   have q289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q288 rfl
   have q290 := RankCircuits.Cash.Proof.preR q22 _ _ _ 64 (@RankCircuits.Cash.Proof.epsR ℝ q2 q77)
   have q291 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q290 rfl
   let q292 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q255
   let q293 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q257
   have q294 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q289 q291 (@RankCircuits.Cash.Proof.aj ℝ q2 q292 q293)
   let q295 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q170
   let q296 := RankCircuits.Cash.Proof.node q292 q293
   have q297 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q287 q294 (@RankCircuits.Cash.Proof.aj ℝ q2 q295 q296)
   have q298 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q178 rfl
   have q299 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node q295 q296) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q182)
   have q300 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q297 q298 q299
   have q301 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q286 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q130 rfl) q300
   have q302 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q255 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q303 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q257 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q304 := @RankCircuits.Cash.Proof.both ℝ _ q256 q258 q292 q293 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q302 q303 q280
   have q305 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q170 (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) rfl
   let q306 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ q170
   have q307 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q305 (@RankCircuits.Cash.Proof.aj ℝ q2 q306 q44)
   let q308 := RankCircuits.Cash.Proof.node q306 q44
   have q309 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q307 q304 (@RankCircuits.Cash.Proof.azr ℝ q2 q308)
   have q310 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q182 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q311 := @RankCircuits.Cash.Proof.left0 ℝ _ q183 q46 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q182) RankCircuits.Cash.Proof.z q46 q310 (@RankCircuits.Cash.Proof.azl ℝ q2 q46)
   have q312 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q309 q311 (@RankCircuits.Cash.Proof.aj ℝ q2 q308 q46)
   have q313 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q275 q301 q312
   have q314 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q315 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q20 q21) (Grains.Proof.head _ _ _ _ q314)
   have q316 := Grains.Proof.step _ _ _ q315 (@Grains.Proof.head _ q5 1000000 _ (@Grains.Proof.tail q22 _ 64 _ q314)) 12 12 _ 0 _ _ (Grains.Proof.nil q5) rfl
   have q317 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q20 q21) (Grains.Proof.head _ _ _ _ q314) 0 0 _ 0 q13 q13 q316 rfl
   have q318 := Grains.Proof.step _ _ _ q20 q21 0 61 _ 61 q13 q13 q317 rfl
   have q319 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 1952 q13 q45 q318 rfl
   have q320 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 62464 q13 q45 q319 rfl
   have q321 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q17 0 0 _ 62464 q13 q45 q320 rfl
   let q322 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q45
   have q323 := Grains.Proof.repay 1000000 62464 13 q13 q45 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q13) q322)
     (Grains.Proof.b_one 1000000 rfl) q321 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q324 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q13) rfl
   have q325 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q45) rfl
   let q326 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q13
   have q327 := @RankCircuits.Cash.Proof.aj ℝ q2 q326 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q45)
   have q328 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q324 q325 q327
   have q329 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q323 q30 q328
   have q330 := Grains.Proof.step _ _ _ q315 (@Grains.Proof.head _ q5 1000000 _ (@Grains.Proof.tail q22 _ 64 _ q314)) 0 12 _ 12 _ _ (Grains.Proof.nil q5) rfl
   have q331 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q20 q21) (Grains.Proof.head _ _ _ _ q314) 0 0 _ 12000000 RankCircuits.Cash.Proof.eps q13 q330 rfl
   have q332 := Grains.Proof.step _ _ _ q20 q21 64 61 _ 767999997 RankCircuits.Cash.Proof.eps q13 q331 rfl
   have q333 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 24575999904 q170 q45 q332 rfl
   have q334 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 786431996928 q170 q45 q333 rfl
   have q335 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q17 0 0 _ 786431996928 q170 q45 q334 rfl
   have q336 := Grains.Proof.repay 1000000 786431996928 13 q170 q45 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q170) q322)
     (Grains.Proof.b_one 1000000 rfl) q335 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q322)
   have q337 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 3, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q170) rfl
   have q339 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q45) rfl
   let q340 := RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ q170
   have q341 := @RankCircuits.Cash.Proof.aj ℝ q2 q340 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q45)
   have q342 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q338 q339 q341
   have q343 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q336 q337 q342
   have q344 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q45 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 199999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q345 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node q340 q326) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 199999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q45)
   have q346 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q2 q326 q340) q344 q345
   have q347 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q329 q343 q346
   have q348 := Grains.Proof.lower _ _ _ q315 (@Grains.Proof.head _ q5 1000000 _ (@Grains.Proof.tail q22 _ 64 _ q314))
   have q349 := Grains.Proof.pre_pos _ 12 _ q348 Grains.Proof.eps_pos
   have q350 := Grains.Proof.pre_pos _ 61 _ (Grains.Proof.lower _ _ _ q20 q21) q349
   have q351 := Grains.Proof.pos (⟨199999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 199999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q350 rfl
   have q352 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q347 q351 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ q322 _ (@RankCircuits.Cash.Proof.aLeaf ℝ _ q45 _ _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q322))
   have q353 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q313 q352 (@RankCircuits.Cash.Proof.both ℝ _ q308 q46 _ q322 _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ q306 q44 q340 q326 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q170 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q13 _ _ (@Eq.refl Bool true)) q280)
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q45 _ _ (@Eq.refl Bool true)) q280)
   have q354 := fun (q1 : ¬False) => RankCircuits.Cash.Proof.hfalse q353
   exact Classical.byContradiction q354)

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
