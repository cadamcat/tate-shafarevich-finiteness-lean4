-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Lock.State

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

namespace State.Safe

variable {x : State W} {d r : ℝ}

/-- Use bank peeling within a controlled radius. -/
theorem peel (sf : x.Safe) (A B : Cold P)
    (rich : x.w.Rich d (A.prod B).slots)
    (size : ((A.prod B).slots.size : ℝ) ≤ d)
    (room : d*(P.s.M : ℝ)^5 ≤ r) (low : r ≤ P.s.H) :
    ∃ y, x.Below r y ∧ x.w.cold A + y.w.cold B ≤ x.w.cold (A.prod B) := by
  have le : (A.slots.size : ℝ) ≤ d := by
    rw [Block.slots_prod,SlotList.size_prod] at size
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q3 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 (SlotList.size (Block.slots B))
     have q4 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
       (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q3
     have q5 := @RankCircuits.Cash.Rules.castNatAdd ℝ q2 (SlotList.size (Block.slots A)) (SlotList.size (Block.slots B))
     have q6 := Eq.trans q5 (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))
     have q7 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (Block.slots B))) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q8 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (Block.slots A))) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q9 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
     have q10 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q7 q8 q9
     have q11 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 d) (RankCircuits.Cash.Proof.normNeg _ _ _ q6 q10) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q12 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q11 size
     have q13 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (SlotList.size (Block.slots A)))
     have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q15 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 d) q14
     have q16 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q13 q15 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q20 := fun (q1 : ¬Nat.cast (SlotList.size (Block.slots A)) ≤ d) => have q17 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q16 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
       have q18 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q12 q17 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q14 (@RankCircuits.Cash.Proof.azl ℝ _ _))
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q19 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q4 q18 q7 :); (RankCircuits.Cash.Proof.hfalse q19 :)
     exact Classical.byContradiction q20)
  obtain ⟨w,good,mv,c⟩ := W.peel x.good A B (rich.has size)
  have has : x.w.Has (A.slots.prod x.bill.target.slots) :=
    ((rich.sub (by rw [Block.slots_prod,SlotList.bag_prod]; exact le_self_add)).combine
      x.has x.owned.special le).swap
  obtain ⟨y,rfl,h⟩ := sf.walk good mv has (by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := Scale.H P.s
                                               have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                               have q4 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                               have q5 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q4
                                               have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                               have q7 := Grains.Proof.lower _ _ _ q6 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                               have q8 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                               have q9 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                               have q10 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q7 q8) (Grains.Proof.head _ _ _ _ q9)
                                               have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q9))
                                               have q12 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q9)))
                                               have q13 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q9)))
                                               have q14 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q9)))
                                               have q15 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.head _ _ _ _ q14)
                                               have q16 := Grains.Proof.pre_pos _ 1 _ q15 Grains.Proof.eps_pos
                                               let q17 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                               have q18 := @RankCircuits.Cash.Proof.normAtom ℝ q17 (Nat.cast (SlotList.size (Block.slots A)))
                                               have q19 := @RankCircuits.Cash.Proof.epsL ℝ q17 RankCircuits.Cash.Proof.eps
                                               have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q19 rfl
                                               have q21 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q17 2) q20
                                               have q22 := @RankCircuits.Cash.Proof.epsR ℝ q17 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)
                                               have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q22 rfl
                                               have q24 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q17 q2) q21 q23
                                               have q25 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q17 q2 2) q24
                                               have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                               have q27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q18 (RankCircuits.Cash.Proof.normNeg _ _ _ q25 q26) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                               have q29 := Grains.Proof.pre_pos _ 5 _ q10 Grains.Proof.eps_pos
                                               have q30 := @RankCircuits.Cash.Proof.epsR ℝ q17 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (Block.slots A))) 1 RankCircuits.Cash.Proof.eps)
                                               let q31 : ℝ := Nat.cast P.s.M
                                               have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q31 _ _ _ 5 q30) rfl
                                               have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (RankCircuits.Cash.Proof.preR q31 _ _ _ 5 q22) rfl
                                               have q34 := @RankCircuits.Cash.Proof.ajs ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q31 5 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size
                                                 (Block.slots A))) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre q31 5 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)))
                                               have q35 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q32 q33 q34
                                               have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (Block.slots A))) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q38 := @RankCircuits.Cash.Proof.ajs ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                                 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (Block.slots A))) 1 RankCircuits.Cash.Proof.eps))
                                               have q39 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q17 d) (RankCircuits.Cash.Proof.normNeg _ _ _ q18 q37) q38
                                               have q40 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q39 le
                                               have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q31 _ _ _ 5 q30) rfl
                                               have q42 := @RankCircuits.Cash.Proof.epsR ℝ q17 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)
                                               have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q31 _ _ _ 5 q42) rfl
                                               have q44 := @RankCircuits.Cash.Proof.ajs ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q31 5 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size
                                                 (Block.slots A))) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q31 5 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)))
                                               have q45 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q41 q43 q44
                                               have q46 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q40 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q29 rfl) q45
                                               have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q31 _ _ _ 2 2 q19) rfl
                                               have q48 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q31 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q31 _
                                                 (@RankCircuits.Cash.Proof.normAtom ℝ _ q31)) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q31 _ _ _ 1 1 q19) rfl)) q47
                                               have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q31 _ _ _ 4 1 q19) rfl
                                               have q50 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q48 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q31) q49
                                               have q51 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q17 d) q50 q43
                                               have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 (RankCircuits.Cash.Proof.pre q31 5 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q53 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q17 r) (RankCircuits.Cash.Proof.normNeg _ _ _ q51 q52) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                               have q54 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q53 room
                                               have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 (RankCircuits.Cash.Proof.pre r 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q56 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q17 r) q55
                                               have q57 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q17 q2) q56 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                               have q58 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q57 low
                                               have q59 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q54 q58 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q55 (@RankCircuits.Cash.Proof.azr ℝ _ _))
                                                 (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                               have q60 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q46 q59 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q52
                                                 (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                               have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
                                               have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (RankCircuits.Cash.Proof.preR q31 _ _ _ 5 q22) rfl
                                               have q64 := @RankCircuits.Cash.Proof.ajs ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩
                                                 (RankCircuits.Cash.Proof.pre q31 5 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)))
                                               have q65 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q62 q63 q64
                                               have q67 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q7 q8) (Grains.Proof.head _ _ _ _ q9) 0 5 _ 5 _ _ (Grains.Proof.nil q31) rfl
                                               let q68 := RankCircuits.Cash.Proof.pre q31 5 RankCircuits.Cash.Proof.eps
                                               have q69 := Grains.Proof.step _ _ _ q7 q8 0 0 _ 320 RankCircuits.Cash.Proof.eps q68 q67 rfl
                                               have q70 := Grains.Proof.step _ _ _ q6 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                 (Scale.grain P.s))))) 0 0 _ 10240 RankCircuits.Cash.Proof.eps q68 q69 rfl
                                               have q71 := Grains.Proof.step _ _ _ q5 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 327680 RankCircuits.Cash.Proof.eps q68 q70 rfl
                                               have q72 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q4 0 0 _ 327680 RankCircuits.Cash.Proof.eps q68 q71 rfl
                                               have q73 := Grains.Proof.repay 1000000 327680 13 RankCircuits.Cash.Proof.eps q68 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                 ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q68))
                                                 (Grains.Proof.b_one 1000000 rfl) q72 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                               have q74 := @RankCircuits.Cash.Proof.hpos ℝ q17 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                               have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q19 rfl
                                               have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q68) rfl
                                               have q77 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                 ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q68)
                                               have q78 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q75 q76 q77
                                               have q79 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q73 q74 q78
                                               have q80 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q29 rfl
                                               have q81 := @RankCircuits.Cash.Proof.aLeaf ℝ q17 q68 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                 (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 1⟩) rfl
                                               have q82 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q68)
                                               have q83 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q79 q80 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q81 q82)
                                               have q85 := fun (q1 : ¬Nat.cast (SlotList.size (Block.slots A)) ≤ q2 / 2) => have q28 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q27
                                                 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q36 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q28 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q29 rfl) q35 :);
                                                 have q61 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q36 q60 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                 have q66 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q16 rfl) q61 q65 :);
                                                 have q84 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q66 q83 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q68 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q84 :)
                                               exact Classical.byContradiction q85))
  exact ⟨y,h.below (by (set_option backward.isDefEq.respectTransparency false in
                        let q2 : ℝ := Nat.cast P.s.M
                        let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                        have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (SlotList.size (Block.slots A)))
                        have q5 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (Block.slots A))) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q6 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                          (Nat.cast (SlotList.size (Block.slots A))) 1 RankCircuits.Cash.Proof.eps))
                        have q7 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 d) (RankCircuits.Cash.Proof.normNeg _ _ _ q4 q5) q6
                        have q8 := @RankCircuits.Cash.Proof.certify _ q3 RankCircuits.Cash.Proof.Kind.ge _ _ _ q7 le
                        have q9 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                        have q10 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q9
                        have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                        have q12 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                        have q13 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                        have q14 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                        have q15 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.head _ _ _ _ q14)
                        have q16 := Grains.Proof.pre_pos _ 5 _ q15 Grains.Proof.eps_pos
                        have q17 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                        have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q17) rfl
                        have q19 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q18
                        have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q17) rfl
                        have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q19 q20
                        have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q17) rfl
                        have q23 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q21 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q22
                        have q24 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)
                        have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 5 q24) rfl
                        have q26 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 d) q23 q25
                        have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre q2 5 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 r) (RankCircuits.Cash.Proof.normNeg _ _ _ q26 q27) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                        have q29 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q28 room
                        have q30 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (Block.slots A))) 1 RankCircuits.Cash.Proof.eps)
                        have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 5 q30) rfl
                        have q32 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q4 q23 q31
                        have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre r 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q34 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 r) q33
                        have q35 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q32 q34 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                        have q38 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)
                        have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 5 q38) rfl
                        have q40 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (Block.slots A))) 1 RankCircuits.Cash.Proof.eps)
                        have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 5 q40) rfl
                        have q42 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 5 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf
                          ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 5 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (Block.slots A))) 1 RankCircuits.Cash.Proof.eps)))
                        have q43 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q39 q41 q42
                        have q46 := fun (q1 : (¬Nat.cast (SlotList.size (Block.slots A)) * q2 ^ 5 ≤ r :)) => have q36 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q35
                          (@RankCircuits.Cash.Proof.negLE ℝ _ _ r q1) :); have q37 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q29 q36 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ q33
                          (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q44 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q16 rfl) q37 q43 :);
                          have q45 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q8 q44 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                          (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q45 :)
                        exact Classical.byContradiction q46)),c⟩

/-- Componentwise lower prices valid throughout a ball sum to a lower price
at center. To lower bound an increment just peel the other blocks as one unit. -/
theorem peel_pi (sf : x.Safe) {ι : Type} [Fintype ι] (A : ι → Cold P)
    (rich : x.w.Rich d (Block.pi A).slots)
    (size : ((Block.pi A).slots.size : ℝ) ≤ d)
    (room : d*(P.s.M : ℝ)^5 ≤ r) (low : r ≤ P.s.H)
    (f : ι → ℝ)
    (price : ∀ i y, x.Below r y → f i ≤ y.w.cold (A i)) :
    ∑ i, f i ≤ x.w.cold (.pi A) := by
  refine le_trans ?_ (Block.sum_lower A _ f (fun _ _ => x.sound.cold_same) ?_)
  · rw [x.sound.cold_nil, zero_add]
  · intro i X h
    obtain ⟨y,b,c⟩ := sf.peel X (A i) (rich.sub h)
      ((Nat.cast_le.mpr (SlotList.size_mono h)).trans size) room low
    exact (add_le_add le_rfl (price i y b)).trans c

/-- In particular calmness controls two-copy loss. -/
theorem loss (sf : x.Safe) (A : Cold P)
    (rich : x.w.Rich d A.slots) {n : ℕ} (hn : 2 ≤ n)
    (size : n * (A.slots.size : ℝ) ≤ d)
    (room : d*(P.s.M : ℝ)^5 ≤ r) (low : r ≤ P.s.H)
    (price : ∀ y, x.Below r y → x.w.cold A ≤ y.w.cold A + (P.s.F : ℝ)⁻¹) :
    x.w.loss A n ≤ 2 / (P.s.F : ℝ) := by
  have step (m : ℕ) (hm : m+1 ≤ n) :
      x.w.cold (A.copies m) + x.w.cold A ≤
        x.w.cold (A.copies (m+1)) + (P.s.F : ℝ)⁻¹ := by
    obtain ⟨y,b,c⟩ := sf.peel (A.copies m) A ((rich_pi (fun _ => rich)).prod rich) (by
      simp only [_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.port_seed, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Inv.Coupon.slots_saw, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Stamp.l_one, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.l_portfolio, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_copies, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_key, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_fuse, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_aux, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := SlotList.size (Block.slots A)
       let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have q4 := @RankCircuits.Cash.Rules.castNatAdd ℝ q3 (m * q2) q2
       have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast m)
       have q6 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast q2)
       have q7 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps)
       have q8 := RankCircuits.Cash.Proof.preL (Nat.cast m) _ _ _ 1 q7
       have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
       have q10 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q5 q6 q9
       have q11 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ q3 m q2) q10
       have q12 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q11 q6 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q14 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 d) q13
       have q15 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q4 q12) q14 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       have q17 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ q6 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _)
         (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Rules.natNonneg ℝ q3 q2)
       have q18 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast n)
       have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast m) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q21 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
       have q22 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q19 q20 q21
       have q23 := RankCircuits.Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castNatAdd ℝ _ m _) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ q5 (@RankCircuits.Cash.Proof.normNat ℝ _ 1)
         (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))) q22
       have q24 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q18 q23 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       have q25 := @RankCircuits.Cash.Proof.sendCmp ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (m + 1) n hm
       have q26 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps)
       have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q26 rfl
       have q28 := RankCircuits.Cash.Proof.preR (Nat.cast m) _ _ _ 1 q26
       have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q28 rfl
       have q30 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps)
       have q31 := RankCircuits.Cash.Proof.preL (Nat.cast q2) _ _ _ 1 q30
       have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
       have q33 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast m) 1 (RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps)))
         (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 (RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps)))
       have q34 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q29 q32 q33
       have q35 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q27 q34 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q36 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q17 (RankCircuits.Cash.Proof.certify _ _ _ _ q24 q25) q35
       have q38 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps)
       have q39 := RankCircuits.Cash.Proof.preR (Nat.cast q2) _ _ _ 1 q38
       have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
       have q41 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q18 q6 q40
       have q42 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 (RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q43 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 d) (RankCircuits.Cash.Proof.normNeg _ _ _ q41 q42) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q44 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q43 size
       have q46 := fun (q1 : ¬Nat.cast (m * q2 + q2) ≤ d) => have q16 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q15 (@RankCircuits.Cash.Proof.negLE ℝ _ _ d q1) :);
         have q37 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q16 q36 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
         (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
         have q45 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q37 q44 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q42 q21) :);
         (RankCircuits.Cash.Proof.hfalse q45 :)
       exact Classical.byContradiction q46)) room low
    have e : ((A.copies m).prod A).Same (A.copies (m+1)) :=
      Block.pile_eq.mp (by simp [Block.copies,add_nsmul])

    rw [x.sound.cold_same e] at c
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := cold x.w (Block.copies A m)
     let q3 := cold x.w (Block.copies A (m + 1))
     let q4 : ℝ := Nat.cast (Scale.F P.s)
     let q5 := q4⁻¹
     let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q7 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (cold y.w A)
     have q8 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q7 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q5) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q9 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (cold x.w A)
     let q10 := RankCircuits.Cash.Proof.pre (cold x.w A) 1 RankCircuits.Cash.Proof.eps
     have q11 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q12 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
     let q13 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12
     let q14 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10
     let q15 := RankCircuits.Cash.Proof.pre (cold y.w A) 1 RankCircuits.Cash.Proof.eps
     have q16 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (RankCircuits.Cash.Proof.node q13 q14)
     have q17 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q13 q14) q16
     have q18 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q8 (RankCircuits.Cash.Proof.normNeg _ _ _ q9 q11) q17
     have q19 := @RankCircuits.Cash.Proof.certify _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ q18 (price _ b)
     have q20 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q21 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q20
     have q22 := Grains.Proof.lower _ _ _ q21 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q23 := Grains.Proof.lower _ _ _ q22 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q24 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q25 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q26 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q23 q24) (Grains.Proof.head _ _ _ _ q25)
     have q27 := Grains.Proof.lower _ _ _ q26 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q25))
     have q28 := Grains.Proof.lower _ _ _ q27 (@Grains.Proof.head _ q4 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q25)))
     have q29 := Grains.Proof.pre_pos _ 1 _ q28 Grains.Proof.eps_pos
     have q30 := RankCircuits.Cash.Proof.preR q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q12)
     have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
     have q32 := RankCircuits.Cash.Proof.preR q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q10)
     have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q32 rfl
     let q34 := RankCircuits.Cash.Proof.pre q4 1 q12
     let q35 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q34
     let q36 := RankCircuits.Cash.Proof.pre q4 1 q10
     let q37 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q36
     have q38 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q31 q33 (@RankCircuits.Cash.Proof.aj ℝ q6 q35 q37)
     have q39 := RankCircuits.Cash.Proof.preR q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q15)
     have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
     let q41 := RankCircuits.Cash.Proof.pre q4 1 q15
     let q42 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q41
     have q43 := @RankCircuits.Cash.Proof.ajs ℝ q6 q42 (RankCircuits.Cash.Proof.node q35 q37)
     have q44 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q40 q38 q43
     have q45 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q19 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q29 rfl) q44
     have q46 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q12)
     have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
     have q48 := @RankCircuits.Cash.Proof.ajs ℝ q6 q35 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q49 := Grains.Proof.invert q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps)) q13 q35 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q35) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q5) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q29 rfl) q47 q48
     have q50 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
     have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q50 rfl
     have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q34) (@Eq.refl Bool true)
     let q53 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34
     have q54 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q53
     have q55 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q51 q52 q54
     have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q57 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q58 := @RankCircuits.Cash.Proof.right1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q53 q35 RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q56 q57
     have q59 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q37
     let q60 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q37
     have q61 := @RankCircuits.Cash.Proof.left0 ℝ _ q35 q37 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q53) (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q60 q58 q59
     have q62 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q61 (@RankCircuits.Cash.Proof.aj ℝ q6 q60 q42)
     have q63 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q45 (RankCircuits.Cash.Proof.heqMul _ _ _ q49 q55) q62
     have q64 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q7 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q66 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
     let q67 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
     have q68 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q69 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q65 q68 q66
     let q70 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
     have q71 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q70) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q15) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q67))
     have q72 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q64 q69) q71
     have q73 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q72 c
     have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q39 rfl
     have q75 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q67 RankCircuits.Cash.Proof.eps q67 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q67)
     have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q75 (@Eq.refl Bool true)
     let q77 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q41
     let q78 := RankCircuits.Cash.Proof.pre q4 1 q67
     let q79 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q78
     have q80 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q74 q76 (@RankCircuits.Cash.Proof.aj ℝ q6 q77 q79)
     have q81 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q70 RankCircuits.Cash.Proof.eps q70 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q70)
     have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 (@Eq.refl Bool true)
     let q83 := RankCircuits.Cash.Proof.pre q4 1 q70
     let q84 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q83
     have q85 := @RankCircuits.Cash.Proof.ajs ℝ q6 q84 (RankCircuits.Cash.Proof.node q77 q79)
     have q86 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q82 q80 q85
     have q87 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q73 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q29 rfl) q86
     have q88 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q89 := @RankCircuits.Cash.Proof.right0 ℝ _ q77 q79 q42 RankCircuits.Cash.Proof.z q79 q88 (@RankCircuits.Cash.Proof.azl ℝ q6 q79)
     have q90 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.node q77 q79) q84 q42 q79 (RankCircuits.Cash.Proof.node q79 q84) q89 (@RankCircuits.Cash.Proof.aj ℝ q6 q79 q84)
     have q91 := @RankCircuits.Cash.Proof.aj ℝ q6 q60 (RankCircuits.Cash.Proof.node q79 q84)
     have q92 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q63 q87 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q90 q91)
     have q93 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q9 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q94 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q5) (@RankCircuits.Cash.Proof.aj ℝ _ _ q13)
     have q95 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q96 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q97 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q70
     let q98 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12
     have q99 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q70) q13 q97 q98 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q95 q96 q66
     let q100 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q67
     let q101 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10
     have q102 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q97 q100) (RankCircuits.Cash.Proof.node q98 q101)
     have q103 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q100 q97) (@RankCircuits.Cash.Proof.ajs ℝ q6 q101 q98) q102
     have q104 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q93 (RankCircuits.Cash.Proof.normNeg _ _ _ q94 q99) q103
     have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q81 rfl
     have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q75 rfl
     let q108 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q83
     let q109 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q78
     have q110 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q106 q107 (@RankCircuits.Cash.Proof.ajs ℝ q6 q108 q109)
     have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q30 rfl
     have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
     let q113 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q36
     have q114 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q111 q112 (@RankCircuits.Cash.Proof.aj ℝ q6 q53 q113)
     let q115 := RankCircuits.Cash.Proof.node q109 q108
     have q116 := @RankCircuits.Cash.Proof.ajs ℝ q6 q115 (RankCircuits.Cash.Proof.node q53 q113)
     have q117 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q110 q114 q116
     have q119 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q120 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q121 := @RankCircuits.Cash.Proof.right1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q35 q53 RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q119 q120
     have q122 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q113
     have q123 := @RankCircuits.Cash.Proof.left0 ℝ _ q53 q113 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q35) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
       (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q113) q121 q122
     have q124 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q113) q115
     have q125 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q123 q124
     have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q50 rfl
     have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q34) rfl
     have q128 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q35
     have q129 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q35 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q35 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q35) q126 q127 q128
     have q132 := fun (q1 : ¬q2 + cold x.w A ≤ q3 + q5) => have q105 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q104 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q118 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q105 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q29 rfl) q117 :); have q130 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q118
       (RankCircuits.Cash.Proof.heqMul _ _ _ q49 q129) q125 :); have q131 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q92 q130 (@RankCircuits.Cash.Proof.both ℝ _ q60 _ _ q115 _ _ _
       (@RankCircuits.Cash.Proof.both ℝ _ _ q37 _ q113 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q36 _ _ (@Eq.refl Bool true)) q66)
       (@RankCircuits.Cash.Proof.both ℝ _ q79 q84 q109 q108 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q78 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q83 _ _ (@Eq.refl Bool true)) q66) q66) :);
       (RankCircuits.Cash.Proof.hfalse q131 :)
     exact Classical.byContradiction q132)
  unfold Wallet.loss
  have a := step (n-2) (by omega)
  have b := step (n-2+1) (by omega)
  rw [show n-2+1+1 = n by omega] at b
  exact max_le (by (set_option backward.isDefEq.respectTransparency false in
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q3 : ℝ := Nat.cast (Scale.F P.s)
                    let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    have q5 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps)
                    have q6 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q5 rfl
                    have q7 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) (@RankCircuits.Cash.Proof.normAtom ℝ q4 (q3⁻¹)) q6
                    have q8 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 2 q3) q7
                    have q9 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                    have q10 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q8 q9) (@RankCircuits.Cash.Proof.azl ℝ _ _)
                    have q12 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                    have q13 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q12
                    have q14 := Grains.Proof.lower _ _ _ q13 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                    have q15 := Grains.Proof.lower _ _ _ q14 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                    have q16 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                    have q17 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                    have q18 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q15 q16) (Grains.Proof.head _ _ _ _ q17)
                    have q19 := Grains.Proof.lower _ _ _ q18 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q17))
                    have q20 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head _ q3 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q17)))
                    have q21 := Grains.Proof.pre_pos _ 1 _ q20 Grains.Proof.eps_pos
                    have q22 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps)
                    have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (RankCircuits.Cash.Proof.preR q3 _ _ _ 1 q22) rfl
                    have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 1 q5) rfl
                    have q26 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf
                      ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                    have q27 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) (@RankCircuits.Cash.Proof.normAtom ℝ q4 (q3⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q21 rfl) q25 q26
                    have q28 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                    have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q28 rfl
                    have q30 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps))
                    have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q30 (@Eq.refl Bool true)
                    have q32 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1
                      (RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps)))
                    have q33 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q29 q31 q32
                    have q35 := Grains.Proof.pos (⟨2, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                    have q36 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q38 := fun (q1 : ¬0 ≤ 2 / q3) => have q11 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q10 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                      have q24 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q11 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q21 rfl) q23 :); have q34 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q24
                      (RankCircuits.Cash.Proof.heqMul _ _ _ q27 q33) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
                      have q37 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q34 q35 q36 :); (RankCircuits.Cash.Proof.hfalse q37 :)
                    exact Classical.byContradiction q38)) (by (set_option backward.isDefEq.respectTransparency false in
                                                               let q2 := cold x.w (Block.copies A (n - 2))
                                                               let q3 := cold x.w (Block.copies A n)
                                                               have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                               let q5 : ℝ := Nat.cast (Scale.F P.s)
                                                               let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                               have q7 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (cold x.w A)
                                                               let q8 := RankCircuits.Cash.Proof.pre (cold x.w A) 1 RankCircuits.Cash.Proof.eps
                                                               have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q8) rfl
                                                               have q10 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 2) q7 q9
                                                               let q11 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                                               let q12 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                                               let q13 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q8
                                                               have q14 := @RankCircuits.Cash.Proof.normAdd _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q10 (@RankCircuits.Cash.Proof.ajs ℝ q6 q12 q13)
                                                               let q15 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                                                               have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q17 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q16
                                                               let q18 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q15
                                                               have q19 := @RankCircuits.Cash.Proof.aj ℝ q6 q13 (RankCircuits.Cash.Proof.node q12 q18)
                                                               have q20 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q12 q18) q19
                                                               have q21 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q14 q17 q20
                                                               let q22 := RankCircuits.Cash.Proof.pre q5⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                               have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q22) rfl
                                                               have q24 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 2) (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q5⁻¹)) q23
                                                               have q25 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 2 q5) q24
                                                               have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q22 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                               have q27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q21 (RankCircuits.Cash.Proof.normNeg _ _ _ q25 q26) (@RankCircuits.Cash.Proof.left0 ℝ _ q13 _ _ _ _
                                                                 (@RankCircuits.Cash.Proof.ajs ℝ _ q13 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                               have q29 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                               have q30 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q29
                                                               have q31 := Grains.Proof.lower _ _ _ q30 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                               have q32 := Grains.Proof.lower _ _ _ q31 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                               have q33 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                               have q34 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                               have q35 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q32 q33) (Grains.Proof.head _ _ _ _ q34)
                                                               have q36 := Grains.Proof.lower _ _ _ q35 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q34))
                                                               have q37 := Grains.Proof.lower _ _ _ q36 (@Grains.Proof.head _ q5 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q34)))
                                                               have q38 := Grains.Proof.pre_pos _ 1 _ q37 Grains.Proof.eps_pos
                                                               have q39 := RankCircuits.Cash.Proof.preR q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q22)
                                                               have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q39 rfl
                                                               have q41 := RankCircuits.Cash.Proof.preR q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q8)
                                                               have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q41 rfl
                                                               let q43 := RankCircuits.Cash.Proof.pre q5 1 q22
                                                               let q44 := RankCircuits.Cash.Proof.pre q5 1 q8
                                                               have q45 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q43) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q44)
                                                               have q46 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q40 q42 q45
                                                               have q47 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q11 RankCircuits.Cash.Proof.eps q11 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q11)
                                                               have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 (@Eq.refl Bool true)
                                                               have q49 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q15 RankCircuits.Cash.Proof.eps q15 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q15)
                                                               have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q49 (@Eq.refl Bool true)
                                                               let q51 := RankCircuits.Cash.Proof.pre q5 1 q11
                                                               let q52 := RankCircuits.Cash.Proof.pre q5 1 q15
                                                               have q53 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q51) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q52)
                                                               have q54 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q48 q50 q53
                                                               have q55 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q46 q54 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                               have q57 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q22)
                                                               have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
                                                               let q59 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                                                               have q60 := @RankCircuits.Cash.Proof.ajs ℝ q6 q59 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                               have q61 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q5) (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q5⁻¹)) (Grains.Proof.pos
                                                                 (⟨1, 0, 0⟩) _ q38 rfl) q58 q60
                                                               have q62 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
                                                               have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q62 rfl
                                                               have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q43) (@Eq.refl Bool true)
                                                               have q65 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q43)
                                                               have q66 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q63 q64 q65
                                                               let q68 := cold x.w (Block.copies A (n - 2 + 1))
                                                               have q69 := RankCircuits.Cash.Proof.invOther _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q5) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q5)
                                                                 (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q5⁻¹))
                                                               let q70 := RankCircuits.Cash.Proof.pre q68 1 RankCircuits.Cash.Proof.eps
                                                               let q71 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q70
                                                               let q72 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q22
                                                               have q73 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q68) q69 (@RankCircuits.Cash.Proof.ajs ℝ q6 q71 q72)
                                                               have q74 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q7 (@RankCircuits.Cash.Proof.ajs ℝ _ q12 _)
                                                               have q75 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q76 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q77 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
                                                               let q78 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                                               have q79 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8) q12 q78 (RankCircuits.Cash.Proof.leaf
                                                                 ⟨0, 1, 0⟩ q11) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q75 q76 q77
                                                               let q80 := RankCircuits.Cash.Proof.node q71 q78
                                                               have q81 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q71 q78) (@RankCircuits.Cash.Proof.aj ℝ q6 q72 q80)
                                                               have q82 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q72 q80) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
                                                               have q83 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q73 (RankCircuits.Cash.Proof.normNeg _ _ _ q74 q79) (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q81 q82)
                                                               have q84 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q83 a
                                                               have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
                                                               have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q41 rfl
                                                               have q87 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q70 RankCircuits.Cash.Proof.eps q70 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q70)
                                                               have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q87 (@Eq.refl Bool true)
                                                               let q89 := RankCircuits.Cash.Proof.pre q5 1 q70
                                                               let q90 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q89
                                                               let q91 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q44
                                                               have q92 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q88 q86 (@RankCircuits.Cash.Proof.aj ℝ q6 q90 q91)
                                                               let q93 := RankCircuits.Cash.Proof.node q90 q91
                                                               have q94 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q85 q92 (@RankCircuits.Cash.Proof.ajs ℝ q6 q59 q93)
                                                               have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q47 rfl
                                                               let q96 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q51
                                                               have q97 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.node q93 q59) q96
                                                               have q98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q94 q95 q97
                                                               have q99 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q84 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q38 rfl) q98
                                                               have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q62 rfl
                                                               have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q43) rfl
                                                               have q102 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
                                                               have q103 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q100 q101 q102
                                                               have q104 := @RankCircuits.Cash.Proof.ajs ℝ q6 q96 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                               have q105 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q106 := @RankCircuits.Cash.Proof.left1 ℝ _ q93 q59 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43) RankCircuits.Cash.Proof.z q93 q105 (@RankCircuits.Cash.Proof.azr ℝ q6 q93)
                                                               have q107 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q96) q93
                                                               have q108 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q104 q106 q107
                                                               have q109 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q99 (RankCircuits.Cash.Proof.heqMul _ _ _ q61 q103) q108
                                                               have q110 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q69 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q72)
                                                               have q111 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q68) q7 (@RankCircuits.Cash.Proof.aj ℝ _ q71 _)
                                                               have q112 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q113 := @RankCircuits.Cash.Proof.both ℝ _ q71 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (RankCircuits.Cash.Proof.leaf
                                                                 ⟨0, 1, 0⟩ q70) q78 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q112 q75 q77
                                                               let q114 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q70) q78
                                                               have q115 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q72 q114) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
                                                               have q116 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q72 q114) q115
                                                               have q117 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q110 (RankCircuits.Cash.Proof.normNeg _ _ _ q111 q113) q116
                                                               have q118 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q117 b
                                                               have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
                                                               have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q87 rfl
                                                               let q121 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q89
                                                               have q122 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q120 q86 (@RankCircuits.Cash.Proof.aj ℝ q6 q121 q91)
                                                               let q123 := RankCircuits.Cash.Proof.node q121 q91
                                                               have q124 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q85 q122 (@RankCircuits.Cash.Proof.ajs ℝ q6 q59 q123)
                                                               let q125 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q52
                                                               have q126 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.node q123 q59) q125
                                                               have q127 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q124 q119 q126
                                                               have q128 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q118 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q38 rfl) q127
                                                               have q129 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q128 (RankCircuits.Cash.Proof.heqMul _ _ _ q61 q103)
                                                                 (@RankCircuits.Cash.Proof.both ℝ _ q125 _ _ _ _ q123 _ (@RankCircuits.Cash.Proof.ajs ℝ _ q125 _) (@RankCircuits.Cash.Proof.left1 ℝ _ q123 q59 _ _ q123 q105
                                                                 (@RankCircuits.Cash.Proof.azr ℝ _ q123)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q123))
                                                               have q130 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                               have q131 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q96
                                                               let q132 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q96
                                                               have q133 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q96 (RankCircuits.Cash.Proof.leaf
                                                                 ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q132 q130 q131
                                                               have q134 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q133 (@RankCircuits.Cash.Proof.aj ℝ q6 q132 q125)
                                                               have q135 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q136 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q44 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                               let q137 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q44
                                                               have q138 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q135 q136 (@RankCircuits.Cash.Proof.azl ℝ q6 q137)
                                                               have q139 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q132 q125) q137
                                                               have q140 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q134 q138 q139
                                                               have q141 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q109 q129 q140
                                                               have q142 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q44 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                               have q143 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q144 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                               have q145 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q146 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q51)
                                                                 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q96 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q144 q145 q77
                                                               have q147 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q146 q143 q77
                                                               have q148 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q147 q142 q77
                                                               have q150 := fun (q1 : ¬q2 + 2 * cold x.w A - q3 ≤ 2 / q5) => have q28 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q27
                                                                 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q56 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q28 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q38 rfl) q55 :);
                                                                 have q67 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q56 (RankCircuits.Cash.Proof.heqMul _ _ _ q61 q66)
                                                                 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q43 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
                                                                 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q149 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q67 q141 q148 :);
                                                                 (RankCircuits.Cash.Proof.hfalse q149 :)
                                                               exact Classical.byContradiction q150))

end State.Safe

end OAI.NumberTheory.EllipticRank.Inv.Palette
