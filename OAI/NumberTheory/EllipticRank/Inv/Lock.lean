-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Lock.Seal
public import OAI.NumberTheory.EllipticRank.Inv.Lock.Tower

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

/-- Prepare a snapshot with the required hierarchy of production labels
and a final price lock. -/
theorem Bank.seal (W : Bank E) (B : P.Book) : Nonempty (Seal W B) := by
  obtain ⟨μ,x,t,l,c,m⟩ := W.stabilize B.toCabinet (B.atoms none)
    (by (set_option backward.isDefEq.respectTransparency false in
         let q2 := Finset.card (Book.atoms B none)
         let q3 := Scale.T P.s ^ 10
         let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
         have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast q2)
         have q6 := @RankCircuits.Cash.Rules.castNatPow ℝ q4 (Scale.T P.s) 10
         have q7 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
         let q8 : ℝ := Nat.cast (Scale.T P.s)
         have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 1 1 q7) rfl
         have q10 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q9
         have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 2 2 q7) rfl
         have q12 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q10 q11
         have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 4 1 q7) rfl
         have q14 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q8) q13
         have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 5 5 q7) rfl
         have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q14 q15
         have q17 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ (Eq.trans q6 q16) (@RankCircuits.Cash.Proof.normOne ℝ q4) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
         have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         let q19 := RankCircuits.Cash.Proof.pre q8 10 RankCircuits.Cash.Proof.eps
         have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q21 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
         have q22 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q18 q20 q21
         have q23 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q3) RankCircuits.Cash.Proof.eps) _ _ q17 q22
         have q24 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q5 q23 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
         let q26 := P.s.M
         have q27 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast q26)
         have q28 := RankCircuits.Cash.Proof.preB (Nat.cast q26) _ _ _ 2 1 q7
         have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
         have q30 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _))
           (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ _ _ _ _ 1 1 q7) rfl)) q27 q29
         have q31 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 q26 3) q30
         have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         let q33 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q26) 3 RankCircuits.Cash.Proof.eps
         have q34 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q33) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps))
         have q35 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q31 (RankCircuits.Cash.Proof.normNeg _ _ _ q5 q32) q34
         have q36 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Finset.card (Book.atoms B none)) (q26 ^ 3 :) (@Book.atoms_card P B none)
         have q38 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
         have q39 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q38
         have q40 := Grains.Proof.lower _ _ _ q39 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
         have q41 := Grains.Proof.lower _ _ _ q40 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
         have q42 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
         have q43 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
         have q44 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q41 q42) (Grains.Proof.head _ _ _ _ q43)
         have q45 := Grains.Proof.step _ _ _ q44 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail _ _ 64 _ q43)) 0 10 _ 10 _ _ (Grains.Proof.nil q8) rfl
         have q46 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q41 q42) (Grains.Proof.head _ _ _ _ q43) 3 0 _ 9999997 RankCircuits.Cash.Proof.eps q19 q45 rfl
         have q47 := Grains.Proof.step _ _ _ q41 q42 0 0 _ 639999808 q33 q19 q46 rfl
         have q48 := Grains.Proof.step _ _ _ q40 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 20479993856 q33 q19 q47 rfl
         have q49 := Grains.Proof.step _ _ _ q39 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 655359803392 q33 q19 q48 rfl
         have q50 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 655359803392 q33 q19 q49 rfl
         have q51 := Grains.Proof.repay 1000000 655359803392 13 q33 q19 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19) (RankCircuits.Cash.Proof.leaf
           ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q33)) (Grains.Proof.b_one 1000000 rfl) q50 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
         have q52 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
         have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
           (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q19) rfl
         have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
           (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q33) rfl
         have q55 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q19) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q33)
         have q56 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q53 q54 q55
         have q57 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q51 q52 q56
         have q58 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
         have q59 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q57 q58 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
         have q60 := Grains.Proof.lower _ _ _ q44 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail _ _ 64 _ q43))
         have q61 := Grains.Proof.pre_pos _ 10 _ q60 Grains.Proof.eps_pos
         have q62 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q61 rfl
         have q63 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q19 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
           (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
         have q64 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19)
         have q65 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19)) (RankCircuits.Cash.Proof.leaf
           ⟨0, 1, 0⟩ q33)
         have q66 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q63 q64) q65
         have q67 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q59 q62 q66
         have q69 := fun (q1 : ¬q2 ≤ q3) => have q25 := (@RankCircuits.Cash.Proof.sendGap ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) q3 q2 rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q37 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _
           (RankCircuits.Cash.Proof.certify _ _ _ _ q24 q25) (RankCircuits.Cash.Proof.certify _ _ _ _ q35 q36) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q32
           (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q68 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q37 q67
           (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q19 _ _ rfl) q21)
           (@RankCircuits.Cash.Proof.cLeaf ℝ _ q33 _ _ rfl) q21) :); (RankCircuits.Cash.Proof.hfalse q68 :)
         exact Classical.byContradiction q69)) (fun _ => B.atom)
  exact ⟨⟨μ,x,t,l,c _,m _⟩⟩

end OAI.NumberTheory.EllipticRank.Inv.Palette
