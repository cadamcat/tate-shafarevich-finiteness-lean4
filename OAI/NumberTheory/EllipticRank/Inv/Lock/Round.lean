-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Lock.Mint

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

namespace Tower

variable {C : P.Cabinet} {μ : P.Mask} {x : State W} {d : ℝ}

/-- Mint each requested task, leaving single stamps certified throughout radius u.
Stabilize blueprints on radius r = d/F³ (include kernel side for projection prices).
Mint loop within that ball: steps small relative to r, but could be too big for
stocks of size 2u. Thus also compose exact preservation at radius 2u through the
remaining loop; a final transition of cost u still leaves abundance u. -/
theorem round (t : Tower C μ x d)
    (s : Finset P.Task) (small : s.card ≤ P.s.T^4)
    (feed : ∀ q ∈ s, Feed C q.1)
    (pair : ∀ q ∈ s, (q.1,false) ∈ s)
    (low : x.pot + d ≤ (P.s.R : ℝ)^100)
    (u : ℕ) (big : P.s.T^300 ≤ u) (room : u * (P.s.F : ℝ)^5 ≤ d) :
    ∃ z, x.Below (d/2) z ∧
      ∀ q ∈ s, ∃ a, ∀ v, z.Below u v → Certified μ q.1 q.2 v u a := by
  classical
  obtain ⟨y,c,calm⟩ := t.stabilize (s.image fun q => printBlock q.1 q.2)
    (Finset.card_image_le.trans (by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := Scale.T P.s ^ 10
                                     let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                     have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (Finset.card s))
                                     have q5 := @RankCircuits.Cash.Rules.castNatPow ℝ q3 (Scale.T P.s) 10
                                     have q6 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                     let q7 : ℝ := Nat.cast (Scale.T P.s)
                                     have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q6) rfl
                                     have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q8
                                     have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 2 q6) rfl
                                     have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 4 1 q6) rfl
                                     have q12 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q9 q10) (@RankCircuits.Cash.Proof.normAtom ℝ q3 q7) q11
                                     have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 5 5 q6) rfl
                                     have q14 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q12 q13
                                     have q15 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ (Eq.trans q5 q14) (@RankCircuits.Cash.Proof.normOne ℝ q3) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                     have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     let q17 := RankCircuits.Cash.Proof.pre q7 10 RankCircuits.Cash.Proof.eps
                                     have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q19 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                     have q20 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q16 q18 q19
                                     have q21 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q2) RankCircuits.Cash.Proof.eps) _ _ q15 q20
                                     have q22 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 q21 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                     have q24 := @RankCircuits.Cash.Proof.sendCmp ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Finset.card s) (Scale.T P.s ^ 4 :) small
                                     have q25 := @RankCircuits.Cash.Rules.castNatPow ℝ q3 (Scale.T P.s) 4
                                     have q26 := Eq.trans q25 (RankCircuits.Cash.Proof.powDouble _ _ _ _ q9 q10)
                                     have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast (Finset.card s)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     let q28 := RankCircuits.Cash.Proof.pre q7 4 RankCircuits.Cash.Proof.eps
                                     have q29 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast
                                       (Finset.card s)) 1 RankCircuits.Cash.Proof.eps))
                                     have q30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q26 (RankCircuits.Cash.Proof.normNeg _ _ _ q4 q27) q29
                                     have q32 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                     have q33 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q32
                                     have q34 := Grains.Proof.lower _ _ _ q33 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                     have q35 := Grains.Proof.lower _ _ _ q34 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                     have q36 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                     have q37 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                     have q38 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q35 q36) (Grains.Proof.head _ _ _ _ q37)
                                     have q39 := Grains.Proof.step _ _ _ q38 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail _ _ 64 _ q37)) 4 10 _ 6 _ _ (Grains.Proof.nil q7) rfl
                                     have q40 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q35 q36) (Grains.Proof.head _ _ _ _ q37) 0 0 _ 6000000 q28 q17 q39 rfl
                                     have q41 := Grains.Proof.step _ _ _ q35 q36 0 0 _ 384000000 q28 q17 q40 rfl
                                     have q42 := Grains.Proof.step _ _ _ q34 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                       (Scale.grain P.s))))) 0 0 _ 12288000000 q28 q17 q41 rfl
                                     have q43 := Grains.Proof.step _ _ _ q33 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 393216000000 q28 q17 q42 rfl
                                     have q44 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 393216000000 q28 q17 q43 rfl
                                     have q45 := Grains.Proof.repay 1000000 393216000000 13 q28 q17 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                       ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q28) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17)) (Grains.Proof.b_one 1000000 rfl) q44 rfl
                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q46 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                     have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q28) rfl
                                     have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q17) rfl
                                     have q49 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q28) (RankCircuits.Cash.Proof.leaf
                                       ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q17)
                                     have q50 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q47 q48 q49
                                     have q51 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q45 q46 q50
                                     have q52 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                     have q53 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q51 q52 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     have q54 := Grains.Proof.lower _ _ _ q38 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail _ _ 64 _ q37))
                                     have q55 := Grains.Proof.pre_pos _ 10 _ q54 Grains.Proof.eps_pos
                                     have q56 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q55 rfl
                                     have q57 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q17 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                       (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                     have q58 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q28))
                                       (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17)
                                     have q59 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q53 q56 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q57 q58)
                                     have q61 := fun (q1 : ¬Finset.card s ≤ q2) => have q23 := (@RankCircuits.Cash.Proof.sendGap ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) q2 (Finset.card s) rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                       have q31 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q22 q23) (RankCircuits.Cash.Proof.certify _ _ _ _ q30 q24) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                       (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q27 (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
                                       have q60 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q31 q59 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q28 _ _ rfl) q19)
                                       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q17 _ _ rfl) q19) :); (RankCircuits.Cash.Proof.hfalse q60 :)
                                     exact Classical.byContradiction q61)))
    (by intro _ h; obtain ⟨q,m,rfl⟩ := Finset.mem_image.mp h; exact (feed q m).probe _)
  let r := d / (P.s.F : ℝ)^3
  have score (q) (m : q ∈ s) : Calm μ y r (printBlock q.1 q.2) :=
    calm _ (Finset.mem_image_of_mem _ m)
  have cost_le (n : ℕ) (hn : n ≤ s.card) :
      n * (u * (P.s.T : ℝ)) ≤ r/2 := by
    unfold r
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : ℝ := Nat.cast (Scale.T P.s)
     let q3 : ℝ := Nat.cast (Scale.F P.s)
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q6 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast u)
     have q7 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
     have q8 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q7
     have q9 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))
     have q10 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q6 q8 q9
     have q11 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q10 (@RankCircuits.Cash.Rules.natNonneg ℝ q5 u)
     have q12 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q13 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q12
     have q14 := Grains.Proof.lower _ _ _ q13 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q15 := Grains.Proof.lower _ _ _ q14 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q16 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q17 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q18 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q15 q16) (Grains.Proof.head _ _ _ _ q17)
     have q19 := Grains.Proof.lower _ _ _ q18 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q17))
     have q20 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head q2 q3 1000000 _ (@Grains.Proof.tail _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q17))) 0 2 _ 2 _ _ (Grains.Proof.nil q3) rfl
     let q21 := RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps
     have q22 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q17)) 5 0 _ 1999995 RankCircuits.Cash.Proof.eps q21 q20 rfl
     let q23 := RankCircuits.Cash.Proof.pre q2 5 RankCircuits.Cash.Proof.eps
     have q24 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q15 q16) (Grains.Proof.head _ _ _ _ q17) 0 0 _ 1999995000000 q23 q21 q22 rfl
     have q25 := Grains.Proof.step _ _ _ q15 q16 0 0 _ 127999680000000 q23 q21 q24 rfl
     have q26 := Grains.Proof.step _ _ _ q14 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 4095989760000000 q23 q21 q25 rfl
     have q27 := Grains.Proof.step _ _ _ q13 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 131071672320000000 q23 q21 q26 rfl
     have q28 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 131071672320000000 q23 q21 q27 rfl
     have q29 := Grains.Proof.repay 1000000 131071672320000000 13 q23 q21 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q23)
       (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21)) (Grains.Proof.b_one 1000000 rfl) q28 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q30 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q23) rfl
     have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q21) rfl
     have q33 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q23) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q21)
     have q34 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q31 q32 q33
     have q35 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q29 q30 q34
     have q36 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head q2 q3 1000000 _ (@Grains.Proof.tail _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q17)))
     have q37 := Grains.Proof.pre_pos _ 2 _ q36 Grains.Proof.eps_pos
     have q38 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q37 rfl
     have q39 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q21 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 1⟩) rfl
     have q40 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q23) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q21)
     have q41 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q35 q38 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q39 q40)
     have q42 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)
     have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 5 q42) rfl
     have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (RankCircuits.Cash.Proof.preR q3 _ _ _ 2 q42) rfl
     have q45 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 5 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩
       (RankCircuits.Cash.Proof.pre q3 2 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)))
     have q46 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q43 q44 q45
     have q47 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q11 q41 q46
     have q48 := Grains.Proof.pre_pos _ 3 _ q36 Grains.Proof.eps_pos
     have q49 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
     have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q49) rfl
     have q51 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q50
     have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q49) rfl
     have q53 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q51 q52
     have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 1 q49) rfl
     have q55 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q53 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q54
     have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q3 _ _ _ 5 q42) rfl
     have q57 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q6 q55 q56
     have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre q3 5 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q59 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 d) (RankCircuits.Cash.Proof.normNeg _ _ _ q57 q58) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q60 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q59 room
     have q61 := Grains.Proof.pos (⟨1, 0, 1⟩) _ Grains.Proof.eps_pos rfl
     have q62 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)
     have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q62 rfl
     have q64 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre q3 5 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))
     have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q64 (@Eq.refl Bool true)
     have q66 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre q3 5
       (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)))
     have q67 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q63 q65 q66
     have q68 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q60 q61 q67
     have q69 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast n)
     have q70 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)
     have q71 := RankCircuits.Cash.Proof.preL (Nat.cast n) _ _ _ 1 q70
     have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q71) rfl
     have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q42) rfl
     have q74 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q6 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q73
     have q75 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q69 q74 q72
     have q76 := @RankCircuits.Cash.Rules.div_rule ℝ q5 d (q3 ^ 3 :)
     have q77 := @RankCircuits.Cash.Proof.normAtom ℝ q5 ((q3 ^ 3)⁻¹ :)
     have q78 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (q3 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps :)
     have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL d _ _ _ 1 q78) (@Eq.refl Bool true)
     have q80 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 d) q77 q79
     have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q49 rfl
     have q82 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) q81
     have q83 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre d 1 (RankCircuits.Cash.Proof.pre (q3 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps) :)
     have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q83 (@Eq.refl Bool true)
     have q85 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q76 q80) q82 q84
     have q86 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ _) q85
     have q87 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre d 1 (RankCircuits.Cash.Proof.pre (q3 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps) :) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q88 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q75 (RankCircuits.Cash.Proof.normNeg _ _ _ q86 q87) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q90 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (Nat.cast n) 1 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))
     have q91 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (RankCircuits.Cash.Proof.preR q3 _ _ _ 3 q90)
     have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 (@Eq.refl Bool true)
     have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 _ _ _ 3 q83) rfl
     have q94 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre q3 3 (RankCircuits.Cash.Proof.pre d 1 (RankCircuits.Cash.Proof.pre (q3 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps))) :)
       (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q3 3 (RankCircuits.Cash.Proof.pre (Nat.cast n) 1 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)))))
     have q95 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q93 q92 q94
     have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q49) rfl
     have q98 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q51 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q97
     have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q3 _ _ _ 3 q78) rfl
     have q100 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 3 (RankCircuits.Cash.Proof.pre (q3 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps)) :) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q101 := Grains.Proof.invert _ _ _ _ _ q98 q77 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q48 rfl) q99 q100
     have q102 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)
     have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q102 rfl
     have q104 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (q3 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps :)
     have q105 := RankCircuits.Cash.Proof.preL q3 _ _ _ 3 (RankCircuits.Cash.Proof.preR d _ _ _ 1 q104)
     have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q105 (@Eq.refl Bool true)
     have q107 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q103 q106 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q109 := @RankCircuits.Cash.Rules.castNatPow ℝ q5 (Scale.T P.s) 4
     have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q49) rfl
     have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q49) rfl
     have q112 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2)) q111
     have q113 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q112 q110
     have q114 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q115 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q109 q113) (RankCircuits.Cash.Proof.normNeg _ _ _ q69 q114) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q116 := @RankCircuits.Cash.Proof.sendCmp ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge n (Scale.T P.s ^ 4 :) (LE.le.trans hn small)
     have q117 := RankCircuits.Cash.Proof.certify _ _ _ _ q115 q116
     have q118 := RankCircuits.Cash.Proof.preR (Nat.cast n) _ _ _ 1 q42
     have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q118 rfl
     have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 4 q42) rfl
     have q121 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 4 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
       (RankCircuits.Cash.Proof.pre (Nat.cast n) 1 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)))
     have q122 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q120 q119 q121
     have q123 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q11 q117 q122
     have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q2 _ _ _ 1 (RankCircuits.Cash.Proof.preR q3 _ _ _ 3 q90)) rfl
     have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q2 _ _ _ 4 1 (@RankCircuits.Cash.Proof.preR ℝ _ q3 _ _ _ 3 q42)) rfl
     have q126 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q3 3 (RankCircuits.Cash.Proof.pre (Nat.cast n) 1 (RankCircuits.Cash.Proof.pre
       (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 5 (RankCircuits.Cash.Proof.pre q3 3 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))))
     have q127 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q124 q125 q126
     have q128 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ q19 q48) rfl
     have q129 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q123 q128 q127
     have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q2 _ _ _ 5 (@RankCircuits.Cash.Proof.preL ℝ _ q3 _ _ _ 3 q70)) rfl
     have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 2 q70) rfl
     have q134 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 5 (RankCircuits.Cash.Proof.pre q3 3 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))))
       (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre q3 5 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)))
     have q135 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q132 q133 q134
     have q138 := fun (q1 : (¬Nat.cast n * (Nat.cast u * q2) ≤ d / q3 ^ 3 / 2 :)) => have q89 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q88 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q96 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q89 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q48 rfl) q95 :); have q108 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q96
       (RankCircuits.Cash.Proof.heqMul _ _ _ q101 q107) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
       (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q130 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q108 q129
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
       have q131 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q68 q130 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q136 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _
       (Grains.Proof.pos (⟨1, 0, 0⟩) _ q48 rfl) q131 q135 :); have q137 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q47 q136 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q7) :); (RankCircuits.Cash.Proof.hfalse q137 :)
     exact Classical.byContradiction q138)

  have half : u * (P.s.T : ℝ) ≤ r/2 := by unfold r; (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 : ℝ := Nat.cast (Scale.T P.s)
                                                     let q3 : ℝ := Nat.cast (Scale.F P.s)
                                                     let q4 := q3 ^ 3
                                                     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                     let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                     have q7 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Nat.cast u)
                                                     have q8 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
                                                     have q9 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q8
                                                     let q10 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps
                                                     have q11 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
                                                     have q12 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q7 q9 q11
                                                     have q13 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q12 (@RankCircuits.Cash.Rules.natNonneg ℝ q6 u)
                                                     have q14 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                     have q15 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q14
                                                     have q16 := Grains.Proof.lower _ _ _ q15 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                     have q17 := Grains.Proof.lower _ _ _ q16 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                     have q18 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                     have q19 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                     have q20 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q17 q18) (Grains.Proof.head _ _ _ _ q19)
                                                     have q21 := Grains.Proof.lower _ _ _ q20 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q19))
                                                     have q22 := Grains.Proof.step _ _ _ q21 (@Grains.Proof.head q2 q3 1000000 _ (@Grains.Proof.tail _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q19))) 0 2 _ 2 _ _ (Grains.Proof.nil q3) rfl
                                                     let q23 := RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps
                                                     have q24 := Grains.Proof.step _ _ _ q20 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q19)) 1 0 _ 1999999 RankCircuits.Cash.Proof.eps q23 q22 rfl
                                                     let q25 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                                     have q26 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q17 q18) (Grains.Proof.head _ _ _ _ q19) 0 0 _ 1999999000000 q25 q23 q24 rfl
                                                     have q27 := Grains.Proof.step _ _ _ q17 q18 0 0 _ 127999936000000 q25 q23 q26 rfl
                                                     have q28 := Grains.Proof.step _ _ _ q16 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                       (Scale.grain P.s))))) 0 0 _ 4095997952000000 q25 q23 q27 rfl
                                                     have q29 := Grains.Proof.step _ _ _ q15 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 131071934464000000 q25 q23 q28 rfl
                                                     have q30 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _
                                                       (@Scale.grain _))) 0 0 _ 131071934464000000 q25 q23 q29 rfl
                                                     have q31 := Grains.Proof.repay 1000000 131071934464000000 13 q25 q23 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                       ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q25) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q23)) (Grains.Proof.b_one 1000000 rfl) q30 rfl
                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                     have q32 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                     have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q25) rfl
                                                     have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q23) rfl
                                                     let q35 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q25
                                                     have q36 := @RankCircuits.Cash.Proof.aj ℝ q6 q35 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q23)
                                                     have q37 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q33 q34 q36
                                                     have q38 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q31 q32 q37
                                                     have q39 := Grains.Proof.lower _ _ _ q21 (@Grains.Proof.head q2 q3 1000000 _ (@Grains.Proof.tail _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q19)))
                                                     have q40 := Grains.Proof.pre_pos _ 2 _ q39 Grains.Proof.eps_pos
                                                     have q41 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q40 rfl
                                                     have q42 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q23 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                       (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 1⟩) rfl
                                                     have q43 := @RankCircuits.Cash.Proof.aj ℝ q6 q35 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q23)
                                                     have q44 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q38 q41 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q42 q43)
                                                     have q45 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q10)
                                                     have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q45 rfl
                                                     have q47 := RankCircuits.Cash.Proof.preR q3 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ q6 q10)
                                                     have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q47 rfl
                                                     let q49 := RankCircuits.Cash.Proof.pre q2 1 q10
                                                     have q50 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q49) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ (RankCircuits.Cash.Proof.pre q3 2 q10))
                                                     have q51 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q46 q48 q50
                                                     have q52 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q13 q44 q51
                                                     have q53 := Grains.Proof.pre_pos _ 3 _ q39 Grains.Proof.eps_pos
                                                     have q54 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
                                                     have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q54) rfl
                                                     have q56 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q55
                                                     have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q54) rfl
                                                     have q58 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q56 q57
                                                     have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 1 q54) rfl
                                                     have q60 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q58 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q59
                                                     have q61 := RankCircuits.Cash.Proof.preR q3 _ _ _ 5 (@RankCircuits.Cash.Proof.epsR ℝ q6 q10)
                                                     have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
                                                     have q63 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q7 q60 q62
                                                     let q64 := RankCircuits.Cash.Proof.pre q3 5 q10
                                                     have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q66 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 d) (RankCircuits.Cash.Proof.normNeg _ _ _ q63 q65) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                     have q67 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q66 room
                                                     have q68 := Grains.Proof.pos (⟨1, 0, 1⟩) _ Grains.Proof.eps_pos rfl
                                                     have q69 := @RankCircuits.Cash.Proof.epsR ℝ q6 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)
                                                     have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q69 rfl
                                                     have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q64) (@Eq.refl Bool true)
                                                     let q72 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q64
                                                     have q73 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)) q72
                                                     have q74 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q70 q71 q73
                                                     have q75 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q67 q68 q74
                                                     let q76 := RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                     have q77 := RankCircuits.Cash.Proof.preL d _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q76)
                                                     have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 (@Eq.refl Bool true)
                                                     have q79 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 d) (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q4⁻¹)) q78
                                                     have q80 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 d q4) q79
                                                     have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q54 rfl
                                                     have q82 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 2) q81
                                                     let q83 := RankCircuits.Cash.Proof.pre d 1 q76
                                                     have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q83) (@Eq.refl Bool true)
                                                     have q85 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q80 q82 q84
                                                     have q86 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ _) q85
                                                     have q87 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q83 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                     have q88 := @RankCircuits.Cash.Proof.normNeg ℝ _ (d / q4 / 2) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q83) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q83) q86 q87
                                                     have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
                                                     have q90 := @RankCircuits.Cash.Proof.normMul ℝ _ (Nat.cast u) q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q25) (RankCircuits.Cash.Proof.leaf
                                                       ⟨1, 0, 0⟩ q49) q7 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q89
                                                     have q91 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q49) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q83)
                                                     have q92 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q90 q88 q91
                                                     have q94 := RankCircuits.Cash.Proof.preR q3 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ q6 q10)
                                                     have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q94) (@Eq.refl Bool true)
                                                     have q96 := RankCircuits.Cash.Proof.preR q3 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ q6 q83)
                                                     have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q96 rfl
                                                     let q98 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q3 3 q10))
                                                     have q99 := @RankCircuits.Cash.Proof.ajs ℝ q6 q98 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre q3 3 q83))
                                                     have q100 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q95 q97 q99
                                                     have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q54) rfl
                                                     have q103 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q56 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q102
                                                     have q104 := RankCircuits.Cash.Proof.preL q3 _ _ _ 3 (@RankCircuits.Cash.Proof.epsL ℝ q6 q76)
                                                     have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 rfl
                                                     have q106 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 3 q76)) (RankCircuits.Cash.Proof.leaf
                                                       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                     have q107 := Grains.Proof.invert _ _ _ _ _ q103 (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q4⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q53 rfl) q105 q106
                                                     have q108 := @RankCircuits.Cash.Proof.epsL ℝ q6 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)
                                                     have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q108 rfl
                                                     have q110 := @RankCircuits.Cash.Proof.preR ℝ _ d q76 RankCircuits.Cash.Proof.eps q76 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q76)
                                                     have q111 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q76 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) q83 3 q110
                                                     have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q111 (@Eq.refl Bool true)
                                                     have q113 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q109 q112 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                     have q116 := RankCircuits.Cash.Proof.preL q3 _ _ _ 3 (@RankCircuits.Cash.Proof.epsL ℝ q6 q10)
                                                     have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q116) (@Eq.refl Bool true)
                                                     have q118 := RankCircuits.Cash.Proof.preB q3 _ _ _ 3 2 (@RankCircuits.Cash.Proof.epsL ℝ q6 q10)
                                                     have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q118 rfl
                                                     have q120 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q117 q119 (@RankCircuits.Cash.Proof.aj ℝ q6 q98 q72)
                                                     have q123 := fun (q1 : ¬Nat.cast u * q2 ≤ d / q4 / 2) => have q93 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q92
                                                       (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q101 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q93 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q53 rfl) q100 :);
                                                       have q114 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q101 (RankCircuits.Cash.Proof.heqMul _ _ _ q107 q113) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q98 _ _ _
                                                       (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ q98)) :); have q115 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q75 q114
                                                       (@RankCircuits.Cash.Proof.both ℝ _ _ q72 _ q98 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.ajs ℝ _ q72 q98)
                                                       (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); have q121 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q53 rfl) q115 q120 :);
                                                       have q122 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q52 q121 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q49 _ _
                                                       (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q8) :); (RankCircuits.Cash.Proof.hfalse q122 :)
                                                     exact Classical.byContradiction q123)
  have tiny : r ≤ d/8 := by unfold r; (set_option backward.isDefEq.respectTransparency false in
                                       let q2 : ℝ := Nat.cast (Scale.F P.s)
                                       let q3 := q2 ^ 3
                                       have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                       let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                       have q6 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast u)
                                       have q7 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                                       have q8 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q7
                                       let q9 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps
                                       have q10 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
                                       have q11 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q6 q8 q10
                                       have q12 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q11 (@RankCircuits.Cash.Rules.natNonneg ℝ q5 u)
                                       have q13 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                       have q14 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q13
                                       have q15 := Grains.Proof.lower _ _ _ q14 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                       have q16 := Grains.Proof.lower _ _ _ q15 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                       have q17 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                       have q18 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                       have q19 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q16 q17) (Grains.Proof.head _ _ _ _ q18)
                                       have q20 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q18))
                                       have q21 := Grains.Proof.step _ _ _ q20 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q18))) 0 3 _ 3 _ _ (Grains.Proof.nil q2) rfl
                                       let q22 := RankCircuits.Cash.Proof.pre q2 3 RankCircuits.Cash.Proof.eps
                                       have q23 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q18)) 0 0 _ 3000000 RankCircuits.Cash.Proof.eps q22 q21 rfl
                                       have q24 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q16 q17) (Grains.Proof.head _ _ _ _ q18) 0 0 _ 3000000000000 RankCircuits.Cash.Proof.eps q22 q23 rfl
                                       have q25 := Grains.Proof.step _ _ _ q16 q17 0 0 _ 192000000000000 RankCircuits.Cash.Proof.eps q22 q24 rfl
                                       have q26 := Grains.Proof.step _ _ _ q15 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                         (Scale.grain P.s))))) 0 0 _ 6144000000000000 RankCircuits.Cash.Proof.eps q22 q25 rfl
                                       have q27 := Grains.Proof.step _ _ _ q14 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                         (Scale.grain P.s)))) 0 0 _ 196608000000000000 RankCircuits.Cash.Proof.eps q22 q26 rfl
                                       have q28 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _
                                         (@Scale.grain _))) 0 0 _ 196608000000000000 RankCircuits.Cash.Proof.eps q22 q27 rfl
                                       have q29 := Grains.Proof.repay 1000000 196608000000000000 13 RankCircuits.Cash.Proof.eps q22 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q22))
                                         (Grains.Proof.b_one 1000000 rfl) q28 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q30 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                       have q31 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                                       have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q31 rfl
                                       have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q22) rfl
                                       have q34 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                         ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q22)
                                       have q35 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q32 q33 q34
                                       have q36 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q29 q30 q35
                                       have q37 := Grains.Proof.lower _ _ _ q20 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q18)))
                                       have q38 := Grains.Proof.pre_pos _ 3 _ q37 Grains.Proof.eps_pos
                                       have q39 := Grains.Proof.pos (⟨124999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q38 rfl
                                       have q40 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q22 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                         (⟨124999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 7⟩) rfl
                                       have q41 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q22)
                                       have q42 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q36 q39 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q40 q41)
                                       have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q9) rfl
                                       have q44 := RankCircuits.Cash.Proof.preR q2 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ q5 q9)
                                       have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) q44 rfl
                                       have q46 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q9) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ (RankCircuits.Cash.Proof.pre q2 3 q9))
                                       have q47 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q43 q45 q46
                                       have q48 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q12 q42 q47
                                       have q49 := Grains.Proof.pre_pos _ 5 _ q37 Grains.Proof.eps_pos
                                       have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q31) rfl
                                       have q51 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2))
                                         (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q2 _ _ _ 1 1 q31) rfl)) q50
                                       have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q31) rfl
                                       have q53 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q51 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q52
                                       have q54 := RankCircuits.Cash.Proof.preR q2 _ _ _ 5 (@RankCircuits.Cash.Proof.epsR ℝ q5 q9)
                                       have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
                                       have q56 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q6 q53 q55
                                       let q57 := RankCircuits.Cash.Proof.pre q2 5 q9
                                       have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q59 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 d) (RankCircuits.Cash.Proof.normNeg _ _ _ q56 q58) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q60 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q59 room
                                       let q61 := RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps
                                       have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q61) rfl
                                       have q63 := RankCircuits.Cash.Proof.preR q2 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ q5 q61)
                                       have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) q63 rfl
                                       let q65 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q61
                                       let q66 := RankCircuits.Cash.Proof.pre q2 3 q61
                                       let q67 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q66
                                       have q68 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q62 q64 (@RankCircuits.Cash.Proof.aj ℝ q5 q65 q67)
                                       have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q57) (@Eq.refl Bool true)
                                       have q70 := RankCircuits.Cash.Proof.preB q2 _ _ _ 5 3 (@RankCircuits.Cash.Proof.epsR ℝ q5 q9)
                                       have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) q70 rfl
                                       let q72 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q57
                                       let q73 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ (RankCircuits.Cash.Proof.pre q2 8 q9)
                                       have q74 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q69 q71 (@RankCircuits.Cash.Proof.ajs ℝ q5 q72 q73)
                                       have q75 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q65 q73) (RankCircuits.Cash.Proof.node q72 q67)
                                       have q76 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q65 q73) (@RankCircuits.Cash.Proof.ajs ℝ q5 q67 q72) q75
                                       have q77 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q68 q74 q76
                                       have q78 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q60 q42 q77
                                       let q79 := RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps
                                       have q80 := RankCircuits.Cash.Proof.preL d _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q79)
                                       have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q80 (@Eq.refl Bool true)
                                       have q82 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 d) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q3⁻¹)) q81
                                       have q83 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 d q3) q82
                                       have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) q31 rfl
                                       have q85 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 8) q84
                                       have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q61) rfl
                                       have q87 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 d) q85 q86
                                       have q88 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 d 8) q87
                                       have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q61 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
                                       have q90 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q83 (RankCircuits.Cash.Proof.normNeg _ _ _ q88 q89) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                       have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 7⟩) (⟨1, 0, 0⟩) (⟨0, 1, 7⟩) q63 rfl
                                       let q93 := RankCircuits.Cash.Proof.pre d 1 q79
                                       have q94 := RankCircuits.Cash.Proof.preR q2 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ q5 q93)
                                       have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 (@Eq.refl Bool true)
                                       have q96 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q66) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 3 q93))
                                       have q97 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q92 q95 q96
                                       have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q31) rfl
                                       have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q31) rfl
                                       have q101 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2)) q100
                                       have q102 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q101 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q99
                                       have q103 := RankCircuits.Cash.Proof.preL q2 _ _ _ 3 (@RankCircuits.Cash.Proof.epsL ℝ q5 q79)
                                       have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q103 rfl
                                       have q105 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 3 q79)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                       have q106 := Grains.Proof.invert _ _ _ _ _ q102 (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q3⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q38 rfl) q104 q105
                                       have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q61) rfl
                                       have q108 := @RankCircuits.Cash.Proof.preR ℝ _ d q79 RankCircuits.Cash.Proof.eps q79 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q79)
                                       have q109 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q79 q61 q93 3 q108
                                       have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q109 (@Eq.refl Bool true)
                                       have q111 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q107 q110 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                       have q114 := RankCircuits.Cash.Proof.preL q2 _ _ _ 5 (@RankCircuits.Cash.Proof.epsL ℝ q5 q9)
                                       have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q114 rfl
                                       have q116 := RankCircuits.Cash.Proof.preB q2 _ _ _ 5 3 (@RankCircuits.Cash.Proof.epsL ℝ q5 q9)
                                       have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 7⟩) (⟨0, 1, 7⟩) q116 rfl
                                       have q118 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q115 q117 (@RankCircuits.Cash.Proof.ajs ℝ q5 q72 q73)
                                       have q121 := fun (q1 : ¬d / q3 ≤ d / 8) => have q91 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q90 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                         have q98 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q91 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q38 rfl) q97 :); have q112 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q98
                                         (RankCircuits.Cash.Proof.heqMul _ _ _ q106 q111) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _
                                         (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                         have q113 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q78 q112 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ q73 q72 _
                                         (@RankCircuits.Cash.Proof.left0 ℝ _ q65 q73 _ _ q73 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q61 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q73))
                                         (@RankCircuits.Cash.Proof.left1 ℝ _ q72 q67 _ _ q72 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q66 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q72))
                                         (@RankCircuits.Cash.Proof.aj ℝ _ q73 q72)) :); have q119 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q49 rfl) q113 q118 :);
                                         have q120 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q48 q119 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q9 _ _
                                         (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q7) :); (RankCircuits.Cash.Proof.hfalse q120 :)
                                       exact Classical.byContradiction q121)
  have loop (l : Finset P.Task) (sub : l ⊆ s) :
      ∃ z, y.Below (l.card * (u * (P.s.T : ℝ))) z ∧
        ∀ q ∈ l, ∃ a, ∀ v, y.Below r v → z.w.Preserves (2*u) v.w u →
          Certified μ q.1 q.2 v u a := by
    induction l using Finset.induction with
    | empty => exact ⟨y,y.below_refl.mono (by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                               have q3 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast u)
                                               have q4 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                               have q5 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q4
                                               have q6 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))
                                               have q7 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q3 q5 q6
                                               have q8 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q7 (@RankCircuits.Cash.Rules.natNonneg ℝ q2 u)
                                               have q9 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 (Finset.card (α := Task P) ∅)
                                               have q10 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q5
                                                 (@RankCircuits.Cash.Proof.azr ℝ _ _)) q9
                                               have q11 := @RankCircuits.Cash.Proof.epsR ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)
                                               have q12 := RankCircuits.Cash.Proof.preR (Nat.cast (Finset.card (α := Task P) ∅)) _ _ _ 1 q11
                                               have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                                               have q14 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q8 q10 q13
                                               have q15 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                               have q16 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q15
                                               have q17 := Grains.Proof.lower _ _ _ q16 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                               have q18 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                               have q19 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                               have q20 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                               have q21 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q18 q19) (Grains.Proof.head _ _ _ _ q20)
                                               have q22 := Grains.Proof.lower _ _ _ q21 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q20))
                                               have q23 := Grains.Proof.pre_pos _ 1 _ q22 Grains.Proof.eps_pos
                                               have q24 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (Finset.card (α := Task P) ∅))
                                               have q25 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)
                                               have q26 := RankCircuits.Cash.Proof.preL (Nat.cast (Finset.card (α := Task P) ∅)) _ _ _ 1 q25
                                               have q27 := RankCircuits.Cash.Proof.preR (Nat.cast (Scale.T P.s)) _ _ _ 1 q26
                                               have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 (@Eq.refl Bool true)
                                               have q29 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q24 (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ _ _ _ q3 (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                                 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preR ℝ _ _ _ _ _ 1 q11) rfl)) q28
                                               have q30 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast (Scale.T P.s)) (nat_lit 1) (RankCircuits.Cash.Proof.pre (Nat.cast (Finset.card (α := Task P) ∅))
                                                 (nat_lit 1) (RankCircuits.Cash.Proof.pre (Nat.cast u) (nat_lit 1) RankCircuits.Cash.Proof.eps))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q31 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q29 q30) (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                               have q33 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast (Finset.card (α := Task P) ∅)) (nat_lit 1) (RankCircuits.Cash.Proof.pre (Nat.cast u)
                                                 (nat_lit 1) RankCircuits.Cash.Proof.eps))
                                               have q34 := RankCircuits.Cash.Proof.preL (Nat.cast (Scale.T P.s)) _ _ _ 1 q33
                                               have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q34 (@Eq.refl Bool true)
                                               have q38 := fun (q1 : @Not (@LE.le ℝ _ 0 (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Finset.card (Task P) ∅)) (Nat.cast u * Nat.cast (Scale.T P.s))))) =>
                                                 have q32 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q31 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q36 := (Grains.Proof.reduce _ _ _ _
                                                 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q23 rfl) q32 q35 :); have q37 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q14 q36 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _
                                                 (@Eq.refl Bool true)) :); (RankCircuits.Cash.Proof.hfalse q37 :)
                                               exact Classical.byContradiction q38)),by simp⟩
    | @insert q l hq ih =>
      obtain ⟨m,sub⟩ := Finset.insert_subset_iff.mp sub
      obtain ⟨z,b,saved⟩ := ih sub
      have mid := b.mono (cost_le _ (Finset.card_le_card sub))
      have below : x.Below d z := (c.trans mid).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                          have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                          have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                          let qq4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                          have qq5 := @RankCircuits.Cash.Proof.normAtom ℝ qq4 (Nat.cast u)
                                                          have qq6 := @RankCircuits.Cash.Proof.azl ℝ qq4 RankCircuits.Cash.Proof.z
                                                          have qq7 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq4) qq6
                                                          have qq8 := @RankCircuits.Cash.Proof.azr ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))
                                                          have qq9 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq5 qq7 qq8
                                                          have qq10 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq9 (@RankCircuits.Cash.Rules.natNonneg ℝ qq4 u)
                                                          have qq11 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                          have qq12 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) qq11
                                                          have qq13 := Grains.Proof.lower _ _ _ qq12 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                          have qq14 := Grains.Proof.lower _ _ _ qq13 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                          have qq15 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                          have qq16 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                          have qq17 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ qq14 qq15) (Grains.Proof.head _ _ _ _ qq16)
                                                          have qq18 := Grains.Proof.lower _ _ _ qq17 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq16))
                                                          have qq19 := Grains.Proof.lower _ _ _ qq18 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq16)))
                                                          have qq20 := Grains.Proof.pre_pos _ 3 _ qq19 Grains.Proof.eps_pos
                                                          have qq21 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ qq18 qq20) rfl
                                                          have qq22 := @RankCircuits.Cash.Proof.epsR ℝ qq4 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)
                                                          let qq23 : ℝ := Nat.cast (Scale.F P.s)
                                                          have qq24 := RankCircuits.Cash.Proof.preR (Nat.cast (Scale.T P.s)) _ _ _ 1 (RankCircuits.Cash.Proof.preR qq23 _ _ _ 3 qq22)
                                                          have qq25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq24 (@Eq.refl Bool true)
                                                          have qq26 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq10 qq21 qq25
                                                          have qq27 := @RankCircuits.Cash.Rules.div_rule ℝ qq4 d (qq23 ^ 3 :)
                                                          have qq28 := @RankCircuits.Cash.Proof.normAtom ℝ qq4 ((qq23 ^ 3)⁻¹ :)
                                                          have qq29 := @RankCircuits.Cash.Proof.epsL ℝ qq4 (RankCircuits.Cash.Proof.pre (qq23 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps :)
                                                          have qq30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL d _ _ _ 1 qq29) (@Eq.refl Bool true)
                                                          have qq31 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 d) qq28 qq30
                                                          have qq32 := @RankCircuits.Cash.Proof.epsL ℝ qq4 RankCircuits.Cash.Proof.eps
                                                          have qq33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq32 rfl
                                                          have qq34 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 2) qq33
                                                          have qq35 := @RankCircuits.Cash.Proof.epsR ℝ qq4 (RankCircuits.Cash.Proof.pre d 1 (RankCircuits.Cash.Proof.pre (qq23 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps) :)
                                                          have qq36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq35 (@Eq.refl Bool true)
                                                          have qq37 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans qq27 qq31) qq34 qq36
                                                          have qq38 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq4 r 2) qq37
                                                          have qq39 := @RankCircuits.Cash.Proof.normAtom ℝ qq4 (Nat.cast (Scale.T P.s))
                                                          have qq40 := RankCircuits.Cash.Proof.preR (Nat.cast (Scale.T P.s)) _ _ _ 1 qq22
                                                          have qq41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq40 rfl
                                                          have qq42 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq5 qq39 qq41
                                                          have qq43 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 (RankCircuits.Cash.Proof.pre (Nat.cast (Scale.T P.s)) 1 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))
                                                            (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have qq44 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq38 (RankCircuits.Cash.Proof.normNeg _ _ _ qq42 qq43) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                          have qq45 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq44 half
                                                          have qq46 := RankCircuits.Cash.Proof.preL (Nat.cast (Scale.T P.s)) _ _ _ 1 (RankCircuits.Cash.Proof.preR qq23 _ _ _ 3 qq22)
                                                          have qq47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq46 (@Eq.refl Bool true)
                                                          have qq48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.preR ℝ _ qq23 _ _ _ 3 qq35) rfl
                                                          have qq49 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (Scale.T P.s)) 1 (RankCircuits.Cash.Proof.pre qq23 3
                                                            (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ (RankCircuits.Cash.Proof.pre qq23 3
                                                            (RankCircuits.Cash.Proof.pre d 1 (RankCircuits.Cash.Proof.pre (qq23 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps))) :)
                                                          have qq50 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq47 qq48 qq49
                                                          have qq51 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq45 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq20 rfl) qq50
                                                          have qq52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq23 _ _ _ 2 1 qq32) rfl
                                                          have qq53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq23 _ _ _ 1 1 qq32) rfl
                                                          have qq54 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ qq23 _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq23)) qq53
                                                          have qq55 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq54 (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq23) qq52
                                                          have qq56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ qq23 _ _ _ 3 qq29) rfl
                                                          have qq57 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq23 3 (RankCircuits.Cash.Proof.pre
                                                            (qq23 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps)) :) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                          have qq58 := Grains.Proof.invert _ _ _ _ _ qq55 qq28 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq20 rfl) qq56 qq57
                                                          have qq59 := @RankCircuits.Cash.Proof.epsL ℝ qq4 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)
                                                          have qq60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) qq59 rfl
                                                          have qq61 := @RankCircuits.Cash.Proof.epsR ℝ qq4 (RankCircuits.Cash.Proof.pre (qq23 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps :)
                                                          have qq62 := RankCircuits.Cash.Proof.preL qq23 _ _ _ 3 (RankCircuits.Cash.Proof.preR d _ _ _ 1 qq61)
                                                          have qq63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) qq62 (@Eq.refl Bool true)
                                                          have qq64 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq60 qq63 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                          have qq65 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq51 (RankCircuits.Cash.Proof.heqMul _ _ _ qq58 qq64) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                            (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                                            (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                          have qq66 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq26 qq65 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
                                                            (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
                                                          have qq67 := Grains.Proof.step _ _ _ qq18 (@Grains.Proof.head _ qq23 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq16))) 0 3 _ 3 _ _
                                                            (Grains.Proof.nil qq23) rfl
                                                          let qq68 := RankCircuits.Cash.Proof.pre qq23 3 RankCircuits.Cash.Proof.eps
                                                          have qq69 := Grains.Proof.step _ _ _ qq17 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq16)) 0 0 _ 3000000 RankCircuits.Cash.Proof.eps qq68 qq67 rfl
                                                          have qq70 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ qq14 qq15) (Grains.Proof.head _ _ _ _ qq16) 0 0 _ 3000000000000 RankCircuits.Cash.Proof.eps qq68 qq69 rfl
                                                          have qq71 := Grains.Proof.step _ _ _ qq14 qq15 0 0 _ 192000000000000 RankCircuits.Cash.Proof.eps qq68 qq70 rfl
                                                          have qq72 := Grains.Proof.step _ _ _ qq13 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                            (Scale.grain P.s))))) 0 0 _ 6144000000000000 RankCircuits.Cash.Proof.eps qq68 qq71 rfl
                                                          have qq73 := Grains.Proof.step _ _ _ qq12 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                            (Scale.grain P.s)))) 0 0 _ 196608000000000000 RankCircuits.Cash.Proof.eps qq68 qq72 rfl
                                                          have qq74 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) qq11 0 0 _ 196608000000000000 RankCircuits.Cash.Proof.eps qq68 qq73 rfl
                                                          have qq75 := Grains.Proof.repay 1000000 196608000000000000 13 RankCircuits.Cash.Proof.eps qq68 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                            ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq68))
                                                            (Grains.Proof.b_one 1000000 rfl) qq74 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                          have qq76 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                          have qq77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                            (⟨1, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 1⟩) qq32 rfl
                                                          have qq78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                            (⟨1, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq68) rfl
                                                          have qq79 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                            ⟨1, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ qq68)
                                                          have qq80 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq77 qq78 qq79
                                                          have qq81 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq75 qq76 qq80
                                                          have qq82 := Grains.Proof.pos (⟨1499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ qq20 rfl
                                                          have qq83 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq68 (⟨1, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                            (⟨1499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                            (⟨3, 0, 3⟩) rfl
                                                          have qq84 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨3, 0, 3⟩ qq68)
                                                          have qq85 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq83 qq84
                                                          have qq86 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq81 qq82 qq85
                                                          have qq87 := @RankCircuits.Cash.Proof.epsR ℝ qq4 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)
                                                          have qq88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 3⟩) qq87 rfl
                                                          have qq89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨3, 0, 3⟩) (⟨3, 0, 7⟩) (RankCircuits.Cash.Proof.preR qq23 _ _ _ 3 qq87) rfl
                                                          have qq90 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                                            ⟨3, 0, 7⟩ (RankCircuits.Cash.Proof.pre qq23 3 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)))
                                                          have qq91 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq88 qq89 qq90
                                                          have qq92 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq66 qq86 qq91
                                                          have qq93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) qq32 rfl
                                                          have qq94 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 4) qq93
                                                          have qq95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) qq87 rfl
                                                          have qq96 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 d) qq94 qq95
                                                          have qq97 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq4 d 4) qq96
                                                          have qq98 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq97 qq38 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                          have qq99 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have qq100 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 d) qq99
                                                          have qq101 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) (⟨0, 3, 3⟩) rfl
                                                          have qq102 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 3⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                                            ⟨1, 0, 1⟩ (RankCircuits.Cash.Proof.pre d 1 (RankCircuits.Cash.Proof.pre (qq23 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps)) :)
                                                          have qq103 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq101 qq102
                                                          have qq104 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq98 qq100 qq103
                                                          have qq106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 3, 3⟩) (⟨1, 0, 0⟩) (⟨0, 3, 3⟩) (RankCircuits.Cash.Proof.preR qq23 _ _ _ 3 qq87) rfl
                                                          have qq107 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 3⟩ (RankCircuits.Cash.Proof.pre qq23 3
                                                            (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ (RankCircuits.Cash.Proof.pre qq23 3 (RankCircuits.Cash.Proof.pre d 1
                                                            (RankCircuits.Cash.Proof.pre (qq23 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps))) :)
                                                          have qq108 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq106 qq48 qq107
                                                          have qq111 := Grains.Proof.pos (⟨1, 0, 1⟩) _ Grains.Proof.eps_pos rfl
                                                          have qq112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 3⟩) qq87 rfl
                                                          have qq113 := @RankCircuits.Cash.Proof.epsR ℝ qq4 (RankCircuits.Cash.Proof.pre qq23 3 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps))
                                                          have qq114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 3, 3⟩) (⟨1, 0, 1⟩) (⟨0, 3, 7⟩) qq113 (@Eq.refl Bool true)
                                                          have qq115 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                                            ⟨0, 3, 7⟩ (RankCircuits.Cash.Proof.pre qq23 3 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)))
                                                          have qq116 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq112 qq114 qq115
                                                          have qq119 := fun (qq1 : ¬d / 4 + r / 2 ≤ d) => have qq105 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq104
                                                            (@RankCircuits.Cash.Proof.negLE ℝ _ _ d qq1) :); have qq109 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq105 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq20 rfl) qq108 :);
                                                            have qq110 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq109 (RankCircuits.Cash.Proof.heqMul _ _ _ qq58 qq64)
                                                            (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                                            (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                            have qq117 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq110 qq111 qq116 :);
                                                            have qq118 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq92 qq117 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                            (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) qq6) :); (RankCircuits.Cash.Proof.hfalse qq118 :)
                                                          exact Classical.byContradiction qq119))
      obtain ⟨z',b',p,a,cert⟩ := (t.below below).mint
        (feed q m) q.2 (below.pot.trans low) u
        (by (set_option backward.isDefEq.respectTransparency false in
             let qq2 := Scale.T P.s
             let qq3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
             have qq4 := @RankCircuits.Cash.Proof.normAtom ℝ qq3 (Nat.cast u)
             have qq5 := @RankCircuits.Cash.Rules.castNatPow ℝ qq3 qq2 300
             have qq6 := @RankCircuits.Cash.Proof.epsL ℝ qq3 RankCircuits.Cash.Proof.eps
             let qq7 : ℝ := Nat.cast qq2
             have qq8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq7 _ _ _ 1 1 qq6) rfl
             have qq9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) qq8
             have qq10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq7 _ _ _ 2 2 qq6) rfl
             have qq11 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq9 qq10
             have qq12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq7 _ _ _ 4 4 qq6) rfl
             have qq13 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq11 qq12
             have qq14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq7 _ _ _ 8 1 qq6) rfl
             have qq15 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq13 (@RankCircuits.Cash.Proof.normAtom ℝ qq3 qq7) qq14
             have qq16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq7 _ _ _ 9 9 qq6) rfl
             have qq17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq15 qq16
             have qq18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq7 _ _ _ 18 18 qq6) rfl
             have qq19 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq17 qq18
             have qq20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq7 _ _ _ 36 1 qq6) rfl
             have qq21 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq19 (@RankCircuits.Cash.Proof.normAtom ℝ qq3 qq7) qq20
             have qq22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq7 _ _ _ 37 37 qq6) rfl
             have qq23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq21 qq22
             have qq24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq7 _ _ _ 74 1 qq6) rfl
             have qq25 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq23 (@RankCircuits.Cash.Proof.normAtom ℝ qq3 qq7) qq24
             have qq26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq7 _ _ _ 75 75 qq6) rfl
             have qq27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq25 qq26
             have qq28 := RankCircuits.Cash.Proof.preB qq7 _ _ _ 150 150 qq6
             have qq29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq28 rfl
             have qq30 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq27 qq29
             let qq31 := RankCircuits.Cash.Proof.pre qq7 300 RankCircuits.Cash.Proof.eps
             have qq32 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have qq33 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans qq5 qq30) qq32
             have qq34 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq4 qq33 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
             have qq35 := @RankCircuits.Cash.Proof.sendCmp ℝ qq3 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (qq2 ^ 300 :) u big
             have qq36 := RankCircuits.Cash.Proof.certify _ _ _ _ qq34 qq35
             have qq37 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have qq38 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have qq39 := @RankCircuits.Cash.Proof.azl ℝ qq3 RankCircuits.Cash.Proof.z
             have qq40 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq37 qq38 qq39
             have qq41 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast u) RankCircuits.Cash.Proof.eps) _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ qq4 (@RankCircuits.Cash.Proof.normOne ℝ _)
               (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) qq40
             let qq42 := RankCircuits.Cash.Proof.pre qq7 1 RankCircuits.Cash.Proof.eps
             have qq43 := @RankCircuits.Cash.Proof.ajs ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq42) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))
             have qq44 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
               (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq42))
             have qq45 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq43 qq44
             have qq46 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 qq7) qq41 qq45
             have qq50 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
             have qq51 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) qq50
             have qq52 := Grains.Proof.lower _ _ _ qq51 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
             have qq53 := Grains.Proof.lower _ _ _ qq52 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
             have qq54 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
             have qq55 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
             have qq56 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ qq53 qq54) (Grains.Proof.head _ _ _ _ qq55)
             have qq57 := Grains.Proof.step _ _ _ qq56 (@Grains.Proof.head _ qq7 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq55)) 1 300 _ 299 _ _ (Grains.Proof.nil qq7) rfl
             have qq58 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ qq53 qq54) (Grains.Proof.head _ _ _ _ qq55) 0 0 _ 299000000 qq42 qq31 qq57 rfl
             have qq59 := Grains.Proof.step _ _ _ qq53 qq54 0 0 _ 19136000000 qq42 qq31 qq58 rfl
             have qq60 := Grains.Proof.step _ _ _ qq52 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 612352000000 qq42 qq31 qq59 rfl
             have qq61 := Grains.Proof.step _ _ _ qq51 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 19595264000000 qq42 qq31 qq60 rfl
             have qq62 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 19595264000000 qq42 qq31 qq61 rfl
             have qq63 := Grains.Proof.repay 1000000 19595264000000 13 qq42 qq31 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq31) (RankCircuits.Cash.Proof.leaf
               ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ qq42)) (Grains.Proof.b_one 1000000 rfl) qq62 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
             have qq64 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
             have qq65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
               (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq31) rfl
             have qq66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
               (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq42) rfl
             have qq67 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ qq31) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq42)
             have qq68 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq65 qq66 qq67
             have qq69 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq63 qq64 qq68
             have qq70 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
             have qq71 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq69 qq70 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
             have qq72 := Grains.Proof.lower _ _ _ qq56 (@Grains.Proof.head _ qq7 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq55))
             have qq73 := Grains.Proof.pre_pos _ 300 _ qq72 Grains.Proof.eps_pos
             have qq74 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ qq73 rfl
             have qq75 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq31 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
               (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
             have qq76 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq31)
             have qq77 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq75 qq76
             have qq78 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq31)) (RankCircuits.Cash.Proof.leaf
               ⟨0, 1, 0⟩ qq42)
             have qq79 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq77 qq78
             have qq80 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq71 qq74 qq79
             have qq82 := fun (qq1 : ¬qq2 ≤ u) => have qq47 := (@RankCircuits.Cash.Proof.sendGap ℝ qq3 ℕ (RankCircuits.Cash.embeddingNat ℝ) u qq2 rfl (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :);
               have qq48 := (RankCircuits.Cash.Proof.certify _ _ _ _ qq46 qq47 :); have qq49 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq36 qq48 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
               (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ qq38 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
               have qq81 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq49 qq80 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
               (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq31 _ _ rfl) qq39) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq42 _ _ rfl) qq39) :); (RankCircuits.Cash.Proof.hfalse qq81 :)
             exact Classical.byContradiction qq82)) (by (set_option backward.isDefEq.respectTransparency false in
                                                         let qq2 : ℝ := Nat.cast (Scale.T P.s)
                                                         have qq3 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                         have qq4 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) qq3
                                                         have qq5 := Grains.Proof.lower _ _ _ qq4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                         have qq6 := Grains.Proof.lower _ _ _ qq5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                         have qq7 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                         have qq8 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                         have qq9 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ qq6 qq7) (Grains.Proof.head _ _ _ _ qq8)
                                                         have qq10 := Grains.Proof.lower _ _ _ qq9 (@Grains.Proof.head _ qq2 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq8))
                                                         have qq11 := Grains.Proof.pre_pos _ 1 _ qq10 Grains.Proof.eps_pos
                                                         let qq12 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                         have qq13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                                         have qq14 := @RankCircuits.Cash.Proof.epsL ℝ qq12 RankCircuits.Cash.Proof.eps
                                                         have qq15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) qq14 rfl
                                                         have qq16 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq12 8) qq15
                                                         let qq17 := RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps
                                                         have qq18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq17) rfl
                                                         have qq19 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq12 d) qq16 qq18
                                                         have qq20 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq12 d 8) qq19
                                                         let qq21 : ℝ := Nat.cast (Scale.F P.s)
                                                         let qq22 := qq21 ^ 3
                                                         have qq23 := @RankCircuits.Cash.Proof.normAtom ℝ qq12 (qq22⁻¹)
                                                         let qq24 := RankCircuits.Cash.Proof.pre qq22⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                         have qq25 := RankCircuits.Cash.Proof.preL d _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq24)
                                                         have qq26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq25 (@Eq.refl Bool true)
                                                         have qq27 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq12 d) qq23 qq26
                                                         have qq28 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq12 d qq22) qq27
                                                         let qq29 := RankCircuits.Cash.Proof.pre d 1 qq24
                                                         have qq30 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have qq31 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq20 (RankCircuits.Cash.Proof.normNeg _ _ _ qq28 qq30) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                         have qq32 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq31 tiny
                                                         have qq33 := Grains.Proof.lower _ _ _ qq10 (@Grains.Proof.head qq2 qq21 1000000 _ (@Grains.Proof.tail _ qq2 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq8)))
                                                         have qq34 := Grains.Proof.pre_pos _ 3 _ qq33 Grains.Proof.eps_pos
                                                         have qq35 := @RankCircuits.Cash.Proof.preR ℝ _ qq21 qq29 RankCircuits.Cash.Proof.eps qq29 3 (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq29)
                                                         have qq36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq35 (@Eq.refl Bool true)
                                                         have qq37 := RankCircuits.Cash.Proof.preR qq21 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq17)
                                                         have qq38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) qq37 rfl
                                                         let qq39 := RankCircuits.Cash.Proof.pre qq21 3 qq29
                                                         let qq40 := RankCircuits.Cash.Proof.pre qq21 3 qq17
                                                         have qq41 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq39) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ qq40)
                                                         have qq42 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq36 qq38 qq41
                                                         have qq43 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq32 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq34 rfl) qq42
                                                         have qq44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq21 _ _ _ 2 1 qq14) rfl
                                                         have qq45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq21 _ _ _ 1 1 qq14) rfl
                                                         have qq46 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ qq21 _ (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq21)) qq45
                                                         have qq47 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq46 (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq21) qq44
                                                         have qq48 := RankCircuits.Cash.Proof.preL qq21 _ _ _ 3 (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq24)
                                                         have qq49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq48 rfl
                                                         have qq50 := @RankCircuits.Cash.Proof.ajs ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq21 3 qq24)) (RankCircuits.Cash.Proof.leaf
                                                           ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                         have qq51 := Grains.Proof.invert _ _ _ _ _ qq47 qq23 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq34 rfl) qq49 qq50
                                                         have qq52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq17) rfl
                                                         have qq53 := @RankCircuits.Cash.Proof.preR ℝ _ d qq24 RankCircuits.Cash.Proof.eps qq24 1 (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq24)
                                                         have qq54 := @RankCircuits.Cash.Proof.preL ℝ _ qq21 qq24 qq17 qq29 3 qq53
                                                         have qq55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq54 (@Eq.refl Bool true)
                                                         have qq56 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq52 qq55 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                         have qq57 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq43 (RankCircuits.Cash.Proof.heqMul _ _ _ qq51 qq56) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
                                                           (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq39 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                                           (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                         have qq58 := @RankCircuits.Cash.Proof.normAtom ℝ qq12 (Nat.cast u)
                                                         let qq59 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps
                                                         have qq60 := RankCircuits.Cash.Proof.preR qq2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq59)
                                                         have qq61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq60 rfl
                                                         have qq62 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq58 (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq2) qq61
                                                         have qq63 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have qq64 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq12 d) qq63
                                                         have qq65 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq62 qq64 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                         have qq67 := Grains.Proof.step _ _ _ qq10 (@Grains.Proof.head qq2 qq21 1000000 _ (@Grains.Proof.tail _ qq2 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq8))) 0 3 _ 3 _ _
                                                           (Grains.Proof.nil qq21) rfl
                                                         let qq68 := RankCircuits.Cash.Proof.pre qq21 3 RankCircuits.Cash.Proof.eps
                                                         have qq69 := Grains.Proof.step _ _ _ qq9 (@Grains.Proof.head _ qq2 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq8)) 0 0 _ 3000000 RankCircuits.Cash.Proof.eps qq68 qq67 rfl
                                                         have qq70 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ qq6 qq7) (Grains.Proof.head _ _ _ _ qq8) 0 0 _ 3000000000000 RankCircuits.Cash.Proof.eps qq68 qq69 rfl
                                                         have qq71 := Grains.Proof.step _ _ _ qq6 qq7 0 0 _ 192000000000000 RankCircuits.Cash.Proof.eps qq68 qq70 rfl
                                                         have qq72 := Grains.Proof.step _ _ _ qq5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                           (Scale.grain P.s))))) 0 0 _ 6144000000000000 RankCircuits.Cash.Proof.eps qq68 qq71 rfl
                                                         have qq73 := Grains.Proof.step _ _ _ qq4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                           (Scale.grain P.s)))) 0 0 _ 196608000000000000 RankCircuits.Cash.Proof.eps qq68 qq72 rfl
                                                         have qq74 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) qq3 0 0 _ 196608000000000000 RankCircuits.Cash.Proof.eps qq68 qq73 rfl
                                                         let qq75 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq68
                                                         have qq76 := Grains.Proof.repay 1000000 196608000000000000 13 RankCircuits.Cash.Proof.eps qq68 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                           ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) qq75) (Grains.Proof.b_one 1000000 rfl) qq74 rfl
                                                           (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                         have qq77 := @RankCircuits.Cash.Proof.hpos ℝ qq12 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                         have qq78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                           (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) qq14 rfl
                                                         have qq79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                           (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq68) rfl
                                                         have qq80 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                           ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ qq68)
                                                         have qq81 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq78 qq79 qq80
                                                         have qq82 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq76 qq77 qq81
                                                         have qq83 := Grains.Proof.pos (⟨124999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ qq34 rfl
                                                         have qq84 := @RankCircuits.Cash.Proof.aLeaf ℝ qq12 qq68 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                           (⟨124999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 7⟩) rfl
                                                         have qq85 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ qq68)
                                                         have qq86 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq84 qq85
                                                         have qq87 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq82 qq83 qq86
                                                         let qq88 := RankCircuits.Cash.Proof.pre qq2 1 qq59
                                                         have qq89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq88) (@Eq.refl Bool true)
                                                         have qq90 := RankCircuits.Cash.Proof.preR qq21 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq59)
                                                         have qq91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (RankCircuits.Cash.Proof.preL qq2 _ _ _ 1 qq90) (@Eq.refl Bool true)
                                                         let qq92 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq88
                                                         let qq93 := RankCircuits.Cash.Proof.pre qq21 3 qq59
                                                         let qq94 := RankCircuits.Cash.Proof.pre qq2 1 qq93
                                                         let qq95 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ qq94
                                                         have qq96 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq89 qq91 (@RankCircuits.Cash.Proof.ajs ℝ qq12 qq92 qq95)
                                                         have qq97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq17) rfl
                                                         have qq98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) qq37 rfl
                                                         let qq99 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq17
                                                         let qq100 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ qq40
                                                         have qq101 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq97 qq98 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq99 qq100)
                                                         have qq102 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.node qq95 qq99) (RankCircuits.Cash.Proof.node qq92 qq100)
                                                         have qq103 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq12 qq99 qq95) (@RankCircuits.Cash.Proof.ajs ℝ qq12 qq100 qq92) qq102
                                                         have qq104 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq101 qq96 qq103
                                                         have qq107 := @RankCircuits.Cash.Proof.preL ℝ _ qq2 RankCircuits.Cash.Proof.eps qq93 qq93 1 (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq93)
                                                         have qq108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) qq107 (@Eq.refl Bool true)
                                                         have qq109 := RankCircuits.Cash.Proof.preL qq2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq59)
                                                         have qq110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq109 rfl
                                                         have qq111 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ qq93) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq59) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                           (RankCircuits.Cash.Proof.pre qq2 1 RankCircuits.Cash.Proof.eps)) qq95 qq92 (RankCircuits.Cash.Proof.node qq95 qq92) qq108 qq110 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq95 qq92)
                                                         have qq113 := @RankCircuits.Cash.Proof.hpos ℝ qq12 (⟨1, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                         have qq114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                           (⟨1, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 1⟩) qq14 rfl
                                                         have qq115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                           (⟨1, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq68) rfl
                                                         have qq116 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                           ⟨1, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ qq68)
                                                         have qq117 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq114 qq115 qq116
                                                         have qq118 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq76 qq113 qq117
                                                         have qq119 := Grains.Proof.pos (⟨1999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ qq34 rfl
                                                         have qq120 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) qq75
                                                         have qq121 := @RankCircuits.Cash.Proof.aLeaf ℝ qq12 qq68 (⟨1, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                           (⟨1999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                           (⟨1, 0, 0⟩) rfl
                                                         have qq122 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq121 qq120
                                                         have qq123 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq118 qq119 qq122
                                                         have qq124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 7⟩) (⟨0, 1, 1⟩) (⟨0, 1, 15⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq93) (@Eq.refl Bool true)
                                                         have qq125 := RankCircuits.Cash.Proof.preB qq21 _ _ _ 3 3 (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq59)
                                                         have qq126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) qq125 rfl
                                                         let qq127 := RankCircuits.Cash.Proof.pre qq21 6 qq59
                                                         let qq128 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ qq127
                                                         have qq129 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 15⟩ qq93) qq128
                                                         have qq130 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq124 qq126 qq129
                                                         have qq131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq59) rfl
                                                         have qq132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq90 rfl
                                                         let qq133 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq59
                                                         have qq134 := @RankCircuits.Cash.Proof.ajs ℝ qq12 qq133 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq93)
                                                         have qq135 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq131 qq132 qq134
                                                         have qq136 := @RankCircuits.Cash.Proof.aLeaf ℝ qq12 qq93 (⟨0, 1, 15⟩) (⟨0, 1, 0⟩) (⟨0, 17, 15⟩) rfl
                                                         have qq137 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨0, 17, 15⟩ qq93) (RankCircuits.Cash.Proof.node qq133 qq128)
                                                         have qq138 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq136 (@RankCircuits.Cash.Proof.ajs ℝ qq12 qq128 qq133) qq137
                                                         have qq139 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq130 qq135 qq138
                                                         have qq141 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                         have qq142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq14 rfl
                                                         have qq143 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq12 2) qq142
                                                         have qq144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq29) rfl
                                                         have qq145 := @RankCircuits.Cash.Proof.normMul ℝ _ (d / qq22) ((2)⁻¹) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq29) (RankCircuits.Cash.Proof.leaf
                                                           ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq29) qq28 qq143 qq144
                                                         have qq146 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq12 r 2) qq145
                                                         have qq147 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have qq148 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast u * qq2) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq88) qq92 qq62 qq147
                                                         have qq149 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq29) qq92
                                                         have qq150 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq146 qq148 qq149
                                                         have qq151 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq150 half
                                                         have qq152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) qq35 rfl
                                                         have qq153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL qq2 _ _ _ 1 qq90) rfl
                                                         let qq154 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq94
                                                         have qq155 := @RankCircuits.Cash.Proof.ajs ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq39) qq154
                                                         have qq156 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq152 qq153 qq155
                                                         have qq157 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq151 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq34 rfl) qq156
                                                         have qq158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq17) rfl
                                                         have qq159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) qq54 rfl
                                                         let qq160 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq17
                                                         have qq161 := @RankCircuits.Cash.Proof.aj ℝ qq12 qq160 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq39)
                                                         have qq162 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq158 qq159 qq161
                                                         have qq163 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq39 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                         have qq164 := @RankCircuits.Cash.Proof.azr ℝ qq12 (RankCircuits.Cash.Proof.node qq154 qq160)
                                                         have qq165 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq12 qq154 qq160) qq163 qq164
                                                         have qq166 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq157 (RankCircuits.Cash.Proof.heqMul _ _ _ qq51 qq162) qq165
                                                         have qq167 := Grains.Proof.pos (⟨1, 0, 1⟩) _ Grains.Proof.eps_pos rfl
                                                         have qq168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq17) rfl
                                                         have qq169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq88) rfl
                                                         let qq170 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq88
                                                         have qq171 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq17) qq170
                                                         have qq172 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq168 qq169 qq171
                                                         have qq174 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq17 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                         have qq175 := @RankCircuits.Cash.Proof.left1 ℝ _ qq154 qq160 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq17) RankCircuits.Cash.Proof.z qq154 qq174
                                                           (@RankCircuits.Cash.Proof.azr ℝ qq12 qq154)
                                                         have qq176 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq17) qq170 (RankCircuits.Cash.Proof.node qq154 qq160) qq154
                                                           (RankCircuits.Cash.Proof.node qq154 qq170) qq175 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq154 qq170)
                                                         have qq178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq107 rfl
                                                         have qq179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq109 rfl
                                                         have qq180 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq93) qq133 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                           (RankCircuits.Cash.Proof.pre qq2 1 RankCircuits.Cash.Proof.eps)) qq154 qq170 (RankCircuits.Cash.Proof.node qq154 qq170) qq178 qq179 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq154 qq170)
                                                         have qq182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq93) rfl
                                                         have qq183 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) qq125 rfl
                                                         let qq184 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ qq127
                                                         have qq185 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq93) qq184
                                                         have qq186 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq182 qq183 qq185
                                                         have qq187 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq59) rfl
                                                         have qq188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 7⟩) (⟨1, 0, 15⟩) qq90 rfl
                                                         let qq189 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq59
                                                         have qq190 := @RankCircuits.Cash.Proof.ajs ℝ qq12 qq189 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 15⟩ qq93)
                                                         have qq191 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq187 qq188 qq190
                                                         have qq192 := @RankCircuits.Cash.Proof.aLeaf ℝ qq12 qq93 (⟨1, 0, 0⟩) (⟨1, 0, 15⟩) (⟨17, 0, 15⟩) rfl
                                                         have qq193 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨17, 0, 15⟩ qq93) (RankCircuits.Cash.Proof.node qq189 qq184)
                                                         have qq194 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq192 (@RankCircuits.Cash.Proof.ajs ℝ qq12 qq184 qq189) qq193
                                                         have qq195 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq186 qq191 qq194
                                                         have qq198 := fun (qq1 : ¬Nat.cast u * qq2 ≤ d) => have qq66 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq65
                                                           (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :); have qq105 := (RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq66 qq87 qq104 :);
                                                           have qq106 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq57 qq105 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ qq95 qq92 _
                                                           (@RankCircuits.Cash.Proof.right1 ℝ _ qq95 qq99 _ _ qq95 (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq17 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ qq95))
                                                           (@RankCircuits.Cash.Proof.right1 ℝ _ qq92 qq100 _ _ qq92 (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq40 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ qq92))
                                                           (@RankCircuits.Cash.Proof.aj ℝ _ qq95 qq92)) :); have qq112 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq11 rfl) qq106 qq111 :);
                                                           have qq140 := (RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq112 qq123 qq139 :); have qq173 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq66 qq167 qq172 :);
                                                           have qq177 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq166 qq173 qq176 :);
                                                           have qq181 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq11 rfl) qq177 qq180 :);
                                                           have qq196 := (RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq181 qq87 qq195 :);
                                                           have qq197 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq140 qq196 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                           (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq93 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.both ℝ _ qq133 qq128 qq189 qq184 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq59 _ _
                                                           (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq127 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                                                           (RankCircuits.Cash.Proof.hfalse qq197 :)
                                                         exact Classical.byContradiction qq198))
        (by (set_option backward.isDefEq.respectTransparency false in
             let qq2 : ℝ := Nat.cast (Scale.T P.s)
             have qq3 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
             have qq4 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) qq3
             have qq5 := Grains.Proof.lower _ _ _ qq4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
             have qq6 := Grains.Proof.lower _ _ _ qq5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
             have qq7 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
             have qq8 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
             have qq9 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ qq6 qq7) (Grains.Proof.head _ _ _ _ qq8)
             have qq10 := Grains.Proof.lower _ _ _ qq9 (@Grains.Proof.head _ qq2 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq8))
             have qq11 := Grains.Proof.pre_pos _ 1 _ qq10 Grains.Proof.eps_pos
             let qq12 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
             have qq13 := @RankCircuits.Cash.Proof.normAtom ℝ qq12 (Nat.cast u)
             have qq14 := @RankCircuits.Cash.Proof.epsR ℝ qq12 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)
             have qq15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR qq2 _ _ _ 1 qq14) rfl
             have qq16 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq13 (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq2) qq15
             have qq17 := @RankCircuits.Cash.Proof.normAtom ℝ qq12 (Scale.H P.s)
             let qq18 := RankCircuits.Cash.Proof.pre (Scale.H P.s) 1 RankCircuits.Cash.Proof.eps
             have qq19 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             let qq20 := RankCircuits.Cash.Proof.pre qq2 1 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)
             have qq21 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq20) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq18)
             have qq22 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq16 (RankCircuits.Cash.Proof.normNeg _ _ _ qq17 qq19) qq21
             have qq24 := Grains.Proof.lower _ _ _ qq10 (@Grains.Proof.head qq2 _ 1000000 _ (@Grains.Proof.tail _ qq2 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq8)))
             have qq25 := Grains.Proof.pre_pos _ 3 _ qq24 Grains.Proof.eps_pos
             have qq26 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ qq10 qq25) rfl
             let qq27 : ℝ := Nat.cast (Scale.F P.s)
             have qq28 := RankCircuits.Cash.Proof.preR qq27 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq18)
             have qq29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR qq2 _ _ _ 1 qq28) (@Eq.refl Bool true)
             have qq30 := RankCircuits.Cash.Proof.preB qq2 _ _ _ 1 1 (RankCircuits.Cash.Proof.preR qq27 _ _ _ 3 qq14)
             have qq31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq30 (@Eq.refl Bool true)
             let qq32 := RankCircuits.Cash.Proof.pre qq27 3 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)
             let qq33 := RankCircuits.Cash.Proof.pre qq2 2 qq32
             let qq34 := RankCircuits.Cash.Proof.pre qq27 3 qq18
             let qq35 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre qq2 1 qq34)
             have qq36 := @RankCircuits.Cash.Proof.ajs ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq33) qq35
             have qq37 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq31 qq29 qq36
             have qq39 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
             let qq40 := qq27 ^ 3
             have qq41 := @RankCircuits.Cash.Proof.normAtom ℝ qq12 (qq40⁻¹)
             let qq42 := RankCircuits.Cash.Proof.pre qq40⁻¹ 1 RankCircuits.Cash.Proof.eps
             have qq43 := RankCircuits.Cash.Proof.preL d _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq42)
             have qq44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq43 (@Eq.refl Bool true)
             have qq45 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq12 d) qq41 qq44
             have qq46 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq12 d qq40) qq45
             have qq47 := @RankCircuits.Cash.Proof.epsL ℝ qq12 RankCircuits.Cash.Proof.eps
             have qq48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq47 rfl
             have qq49 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq12 2) qq48
             let qq50 := RankCircuits.Cash.Proof.pre d 1 qq42
             have qq51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq50) (@Eq.refl Bool true)
             have qq52 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq46 qq49 qq51
             have qq53 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq12 r 2) qq52
             have qq54 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have qq55 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast u * qq2) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq20) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq20) qq16 qq54
             have qq56 := @RankCircuits.Cash.Proof.ajs ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq50) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq20)
             have qq57 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq53 qq55 qq56
             have qq58 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq57 half
             have qq59 := RankCircuits.Cash.Proof.preL qq2 _ _ _ 1 (RankCircuits.Cash.Proof.preR qq27 _ _ _ 3 qq14)
             have qq60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq59 (@Eq.refl Bool true)
             have qq61 := RankCircuits.Cash.Proof.preR qq27 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq50)
             have qq62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) qq61 rfl
             have qq63 := @RankCircuits.Cash.Proof.ajs ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre qq2 1 qq32)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ (RankCircuits.Cash.Proof.pre qq27 3 qq50))
             have qq64 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq60 qq62 qq63
             have qq65 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq58 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq25 rfl) qq64
             have qq66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq27 _ _ _ 2 1 qq47) rfl
             have qq67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq27 _ _ _ 1 1 qq47) rfl
             have qq68 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ qq27 _ (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq27)) qq67
             have qq69 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq68 (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq27) qq66
             have qq70 := RankCircuits.Cash.Proof.preL qq27 _ _ _ 3 (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq42)
             have qq71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq70 rfl
             have qq72 := @RankCircuits.Cash.Proof.ajs ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq27 3 qq42)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
             have qq73 := Grains.Proof.invert _ _ _ _ _ qq69 qq41 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq25 rfl) qq71 qq72
             let qq74 := RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps
             have qq75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq74) rfl
             have qq76 := @RankCircuits.Cash.Proof.preR ℝ _ d qq42 RankCircuits.Cash.Proof.eps qq42 1 (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq42)
             have qq77 := @RankCircuits.Cash.Proof.preL ℝ _ qq27 qq42 qq74 qq50 3 qq76
             have qq78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) qq77 (@Eq.refl Bool true)
             have qq79 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq75 qq78 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
             have qq80 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq65 (RankCircuits.Cash.Proof.heqMul _ _ _ qq73 qq79) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _
               (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.azl ℝ _ _))
             have qq81 := RankCircuits.Cash.Proof.preR qq2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq74)
             have qq82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) qq81 rfl
             have qq83 := @RankCircuits.Cash.Proof.preB ℝ _ qq2 qq32 RankCircuits.Cash.Proof.eps qq32 1 1 (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq32)
             have qq84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq83 (@Eq.refl Bool true)
             let qq85 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ (RankCircuits.Cash.Proof.pre qq2 1 qq74)
             have qq86 := @RankCircuits.Cash.Proof.aj ℝ qq12 qq85 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq33)
             have qq87 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq82 qq84 qq86
             have qq88 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq80 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq11 rfl) qq87
             have qq90 := RankCircuits.Cash.Proof.preL qq2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq34)
             have qq91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq90 rfl
             have qq92 := RankCircuits.Cash.Proof.preL qq2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq74)
             have qq93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq92 rfl
             have qq94 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq91 qq93 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq35 qq85)
             have qq96 := @RankCircuits.Cash.Proof.normAtom ℝ qq12 (State.pot x)
             have qq97 := @RankCircuits.Cash.Proof.azl ℝ qq12 RankCircuits.Cash.Proof.z
             have qq98 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq12) qq97
             have qq99 := @RankCircuits.Cash.Proof.azr ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (State.pot x) 1 RankCircuits.Cash.Proof.eps))
             have qq100 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq96 qq98 qq99
             have qq101 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq100 (@State.nn P E W x)
             let qq102 : ℝ := Nat.cast (Scale.R P.s)
             have qq103 := RankCircuits.Cash.Proof.preB qq102 _ _ _ 2 1 qq47
             have qq104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq103 rfl
             have qq105 := RankCircuits.Cash.Proof.preB qq102 _ _ _ 1 1 qq47
             have qq106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq105 rfl
             have qq107 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ qq102 _ (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq102)) qq106
             have qq108 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq107 (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq102) qq104
             have qq109 := RankCircuits.Cash.Proof.preB qq102 _ _ _ 3 3 qq47
             have qq110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq109 rfl
             have qq111 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq108 qq110
             have qq112 := RankCircuits.Cash.Proof.preB qq102 _ _ _ 6 6 qq47
             have qq113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq112 rfl
             have qq114 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq111 qq113
             have qq115 := RankCircuits.Cash.Proof.preB qq102 _ _ _ 12 12 qq47
             have qq116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq115 rfl
             have qq117 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq114 qq116
             have qq118 := RankCircuits.Cash.Proof.preB qq102 _ _ _ 24 1 qq47
             have qq119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq118 rfl
             have qq120 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq117 (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq102) qq119
             have qq121 := RankCircuits.Cash.Proof.preB qq102 _ _ _ 25 25 qq47
             have qq122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq121 rfl
             have qq123 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq120 qq122
             have qq124 := RankCircuits.Cash.Proof.preB qq102 _ _ _ 50 50 qq47
             have qq125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq124 rfl
             have qq126 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq123 qq125
             have qq127 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have qq128 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 (RankCircuits.Cash.Proof.pre (State.pot x) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have qq129 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq127 qq128 qq97
             have qq130 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ d _ _ _ qq96 (@RankCircuits.Cash.Proof.normAtom ℝ qq12 d) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) qq129
             let qq131 := RankCircuits.Cash.Proof.pre qq102 100 RankCircuits.Cash.Proof.eps
             have qq132 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq131) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq74) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
               (RankCircuits.Cash.Proof.pre (State.pot x) 1 RankCircuits.Cash.Proof.eps)))
             have qq133 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq126 qq130 qq132
             have qq134 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq133 low
             have qq135 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq101 qq134 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ qq128 (@RankCircuits.Cash.Proof.azr ℝ _ _))
               (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
             have qq136 := Grains.Proof.pos (⟨1, 0, 1⟩) _ Grains.Proof.eps_pos rfl
             have qq137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq131) rfl
             have qq138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq74) rfl
             have qq139 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq137 qq138 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
             have qq140 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq135 qq136 qq139
             have qq142 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail qq2 qq27 1000000 _ (@Grains.Proof.tail _ qq2 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq8)))
             have qq143 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail qq2 qq27 1000000 _ (@Grains.Proof.tail _ qq2 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq8)))
             have qq144 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ qq24 qq142) (Grains.Proof.head _ _ _ _ qq143) 0 1 _ 1 _ _ (Grains.Proof.nil (Scale.H P.s)) rfl
             have qq145 := Grains.Proof.step _ _ _ qq24 qq142 100 0 _ 999900 RankCircuits.Cash.Proof.eps qq18 qq144 rfl
             have qq146 := Grains.Proof.step _ _ _ qq10 (@Grains.Proof.head qq2 qq27 1000000 _ (@Grains.Proof.tail _ qq2 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq8))) 0 3 _ 999900000003 qq131 qq18 qq145 rfl
             have qq147 := Grains.Proof.step _ _ _ qq9 (@Grains.Proof.head _ qq2 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq8)) 0 0 _ 999900000003000000 qq131 qq34 qq146 rfl
             have qq148 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ qq6 qq7) (Grains.Proof.head _ _ _ _ qq8) 0 0 _ 999900000003000000000000 qq131 qq34 qq147 rfl
             have qq149 := Grains.Proof.step _ _ _ qq6 qq7 0 0 _ 63993600000192000000000000 qq131 qq34 qq148 rfl
             have qq150 := Grains.Proof.step _ _ _ qq5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
               (Scale.grain P.s))))) 0 0 _ 2047795200006144000000000000 qq131 qq34 qq149 rfl
             have qq151 := Grains.Proof.step _ _ _ qq4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65529446400196608000000000000 qq131 qq34 qq150 rfl
             have qq152 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) qq3 0 0 _ 65529446400196608000000000000 qq131 qq34 qq151 rfl
             let qq153 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq34
             have qq154 := Grains.Proof.repay 1000000 65529446400196608000000000000 13 qq131 qq34 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
               ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ qq131) qq153) (Grains.Proof.b_one 1000000 rfl) qq152 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
             have qq155 := @RankCircuits.Cash.Proof.hpos ℝ qq12 (⟨1, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
             have qq156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
               (⟨1, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq131) rfl
             have qq157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
               (⟨1, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq34) rfl
             let qq158 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq131
             have qq159 := @RankCircuits.Cash.Proof.aj ℝ qq12 qq158 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ qq34)
             have qq160 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq156 qq157 qq159
             have qq161 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq154 qq155 qq160
             have qq162 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ qq24 qq142) (Grains.Proof.head _ _ _ _ qq143)
             have qq163 := Grains.Proof.pre_pos _ 1 _ qq162 Grains.Proof.eps_pos
             have qq164 := Grains.Proof.pos (⟨1999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _
               (Grains.Proof.pre_pos _ 3 _ qq24 qq163) rfl
             have qq165 := @RankCircuits.Cash.Proof.aLeaf ℝ qq12 qq34 (⟨1, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
               (⟨1999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
             have qq166 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq165 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq158 qq153)
             have qq167 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq161 qq164 qq166
             have qq169 := fun (qq1 : ¬Nat.cast u * qq2 ≤ Scale.H P.s) => have qq23 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq22 (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :);
               have qq38 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq23 qq26 qq37 :); have qq89 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq38 qq88
               (@RankCircuits.Cash.Proof.left1 ℝ _ qq35 _ _ qq85 _ (@RankCircuits.Cash.Proof.right1 ℝ _ qq85 _ _ _ qq85 (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq33 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ qq85))
               (@RankCircuits.Cash.Proof.aj ℝ _ qq35 qq85)) :); have qq95 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq11 rfl) qq89 qq94 :);
               have qq141 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq95 qq140 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
               (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq74 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
               have qq168 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq141 qq167 (@RankCircuits.Cash.Proof.both ℝ _ _ _ qq158 qq153 _ _ _
               (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq131 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq34 _ _ (@Eq.refl Bool true)) qq97) :); (RankCircuits.Cash.Proof.hfalse qq168 :)
             exact Classical.byContradiction qq169)) ((score q m).sub mid (by (set_option backward.isDefEq.respectTransparency false in
                                                                               have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                               let qq3 : ℝ := Nat.cast (Scale.T P.s)
                                                                               let qq4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                               let qq5 : ℝ := Nat.cast (Scale.F P.s)
                                                                               let qq6 := qq5 ^ 3
                                                                               let qq7 := RankCircuits.Cash.Proof.pre qq6⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                                               have qq8 := RankCircuits.Cash.Proof.preL d _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq7)
                                                                               have qq9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq8 (@Eq.refl Bool true)
                                                                               have qq10 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 d) (@RankCircuits.Cash.Proof.normAtom ℝ qq4 (qq6⁻¹)) qq9
                                                                               have qq11 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq4 d qq6) qq10
                                                                               have qq12 := @RankCircuits.Cash.Proof.epsL ℝ qq4 RankCircuits.Cash.Proof.eps
                                                                               have qq13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq12 rfl
                                                                               have qq14 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 2) qq13
                                                                               let qq15 := RankCircuits.Cash.Proof.pre d 1 qq7
                                                                               have qq16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq15) (@Eq.refl Bool true)
                                                                               have qq17 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq11 qq14 qq16
                                                                               have qq18 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq4 r 2) qq17
                                                                               have qq19 := @RankCircuits.Cash.Proof.normAtom ℝ qq4 (Nat.cast u)
                                                                               have qq20 := @RankCircuits.Cash.Proof.epsR ℝ qq4 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)
                                                                               have qq21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR qq3 _ _ _ 1 qq20) rfl
                                                                               have qq22 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq19 (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq3) qq21
                                                                               let qq23 := RankCircuits.Cash.Proof.pre qq3 1 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)
                                                                               have qq24 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have qq25 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq18 (RankCircuits.Cash.Proof.normNeg _ _ _ qq22 qq24) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                               have qq26 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq25 half
                                                                               have qq27 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                               have qq28 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) qq27
                                                                               have qq29 := Grains.Proof.lower _ _ _ qq28 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                               have qq30 := Grains.Proof.lower _ _ _ qq29 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                 (Scale.grain P.s)))))
                                                                               have qq31 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                 (Scale.grain P.s)))))
                                                                               have qq32 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                 (Scale.grain P.s)))))
                                                                               have qq33 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ qq30 qq31) (Grains.Proof.head _ _ _ _ qq32)
                                                                               have qq34 := Grains.Proof.lower _ _ _ qq33 (@Grains.Proof.head _ qq3 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq32))
                                                                               have qq35 := Grains.Proof.lower _ _ _ qq34 (@Grains.Proof.head qq3 qq5 1000000 _ (@Grains.Proof.tail _ qq3 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq32)))
                                                                               have qq36 := Grains.Proof.pre_pos _ 3 _ qq35 Grains.Proof.eps_pos
                                                                               have qq37 := RankCircuits.Cash.Proof.preL qq3 _ _ _ 1 (RankCircuits.Cash.Proof.preR qq5 _ _ _ 3 qq20)
                                                                               have qq38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq37 (@Eq.refl Bool true)
                                                                               have qq39 := RankCircuits.Cash.Proof.preR qq5 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq15)
                                                                               have qq40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) qq39 (@Eq.refl Bool true)
                                                                               let qq41 := RankCircuits.Cash.Proof.pre qq3 1 (RankCircuits.Cash.Proof.pre qq5 3 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))
                                                                               let qq42 := RankCircuits.Cash.Proof.pre qq5 3 qq15
                                                                               let qq43 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq42
                                                                               have qq44 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq41) qq43
                                                                               have qq45 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq38 qq40 qq44
                                                                               have qq46 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq26 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq36 rfl) qq45
                                                                               have qq47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq5 _ _ _ 2 1 qq12) rfl
                                                                               have qq48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq5 _ _ _ 1 1 qq12) rfl
                                                                               have qq49 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ qq5 _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq5)) qq48
                                                                               have qq50 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq49 (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq5) qq47
                                                                               have qq51 := RankCircuits.Cash.Proof.preL qq5 _ _ _ 3 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq7)
                                                                               have qq52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq51 (@Eq.refl Bool true)
                                                                               have qq53 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq5 3 qq7)) (RankCircuits.Cash.Proof.leaf
                                                                                 ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                               have qq54 := Grains.Proof.invert _ _ _ _ _ qq50 (@RankCircuits.Cash.Proof.normAtom ℝ qq4 (qq6⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq36 rfl) qq52 qq53
                                                                               have qq55 := @RankCircuits.Cash.Proof.epsL ℝ qq4 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)
                                                                               have qq56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) qq55 rfl
                                                                               have qq57 := @RankCircuits.Cash.Proof.preR ℝ _ d qq7 RankCircuits.Cash.Proof.eps qq7 1 (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq7)
                                                                               have qq58 := @RankCircuits.Cash.Proof.preL ℝ _ qq5 qq7 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) qq15 3 qq57
                                                                               have qq59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) qq58 (@Eq.refl Bool true)
                                                                               have qq60 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq56 qq59 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                               have qq61 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq46 (RankCircuits.Cash.Proof.heqMul _ _ _ qq54 qq60)
                                                                                 (@RankCircuits.Cash.Proof.left0 ℝ _ qq43 _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ qq43 _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq42 _ _
                                                                                 (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                               have qq62 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq18 qq22 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                               have qq63 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have qq64 := @RankCircuits.Cash.Proof.normNeg ℝ _ (d / qq6) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq15) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq15) qq11 qq63
                                                                               have qq65 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq15 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                                                                               have qq66 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq23) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq15)
                                                                               have qq67 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq65 qq66
                                                                               have qq68 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq62 qq64 qq67
                                                                               have qq70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq37 rfl
                                                                               have qq71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) qq39 rfl
                                                                               let qq72 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq41
                                                                               have qq73 := @RankCircuits.Cash.Proof.ajs ℝ qq4 qq72 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq42)
                                                                               have qq74 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq70 qq71 qq73
                                                                               have qq76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq55 rfl
                                                                               let qq77 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)
                                                                               have qq78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq58 rfl
                                                                               have qq79 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq76 qq78 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq77 qq43)
                                                                               have qq80 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq42 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                               have qq81 := @RankCircuits.Cash.Proof.right0 ℝ _ qq43 qq77 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq42) RankCircuits.Cash.Proof.z qq77 qq80
                                                                                 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq77)
                                                                               have qq82 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq81 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq77 qq72)
                                                                               have qq85 := fun (qq1 : ¬r / 2 + Nat.cast u * qq3 ≤ r) => have qq69 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq68
                                                                                 (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :); have qq75 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq69 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq36 rfl) qq74 :);
                                                                                 have qq83 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq75 (RankCircuits.Cash.Proof.heqMul _ _ _ qq54 qq79) qq82 :);
                                                                                 have qq84 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq61 qq83
                                                                                 (@RankCircuits.Cash.Proof.both ℝ _ _ _ qq77 qq72 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                                                                 (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq41 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse qq84 :)
                                                                               exact Classical.byContradiction qq85)))
      rw [Finset.card_insert_of_notMem hq]
      refine ⟨z',(b.trans b').mono (by (set_option backward.isDefEq.respectTransparency false in
                                        let qq2 : ℝ := Nat.cast u * Nat.cast (Scale.T P.s)
                                        let qq3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                        have qq4 := @RankCircuits.Cash.Proof.normAtom ℝ qq3 (Nat.cast (Finset.card l))
                                        have qq5 := @RankCircuits.Cash.Proof.normAtom ℝ qq3 (Nat.cast u)
                                        have qq6 := @RankCircuits.Cash.Proof.normAtom ℝ qq3 (Nat.cast (Scale.T P.s))
                                        have qq7 := @RankCircuits.Cash.Proof.epsR ℝ qq3 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)
                                        have qq8 := RankCircuits.Cash.Proof.preR (Nat.cast (Scale.T P.s)) _ _ _ 1 qq7
                                        have qq9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq8 rfl
                                        have qq10 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq5 qq6 qq9
                                        have qq11 := @RankCircuits.Cash.Proof.epsL ℝ qq3 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)
                                        have qq12 := RankCircuits.Cash.Proof.preL (Nat.cast (Finset.card l)) _ _ _ 1 qq11
                                        have qq13 := RankCircuits.Cash.Proof.preR (Nat.cast (Scale.T P.s)) _ _ _ 1 qq12
                                        have qq14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq13 (@Eq.refl Bool true)
                                        have qq15 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq4 qq10 qq14
                                        have qq16 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq15 qq10 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                        have qq17 := @RankCircuits.Cash.Rules.castNatAdd ℝ qq3 (Finset.card l) 1
                                        have qq18 := Eq.trans qq17 (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ qq4 (@RankCircuits.Cash.Proof.normNat ℝ _ 1) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))
                                        have qq19 := @RankCircuits.Cash.Proof.epsL ℝ qq3 (RankCircuits.Cash.Proof.pre (Nat.cast (Scale.T P.s)) 1 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))
                                        have qq20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq19 (@Eq.refl Bool true)
                                        have qq21 := @RankCircuits.Cash.Proof.ajs ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (Scale.T P.s)) 1 (RankCircuits.Cash.Proof.pre
                                          (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (Scale.T P.s)) 1 (RankCircuits.Cash.Proof.pre (Nat.cast
                                          (Finset.card l)) 1 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))))
                                        have qq22 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq20 qq14 qq21
                                        have qq23 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq18 qq10 qq22
                                        have qq24 := @RankCircuits.Cash.Proof.azl ℝ qq3 RankCircuits.Cash.Proof.z
                                        have qq25 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 (RankCircuits.Cash.Proof.pre (Nat.cast (Scale.T P.s)) 1 (RankCircuits.Cash.Proof.pre (Nat.cast (Finset.card l)) 1 (RankCircuits.Cash.Proof.pre
                                          (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq26 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 (RankCircuits.Cash.Proof.pre (Nat.cast (Scale.T P.s)) 1 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)) (⟨1, 0, 0⟩)
                                          (⟨0, 1, 0⟩) rfl
                                        have qq27 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq25 qq26 qq24
                                        have qq28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq16 (RankCircuits.Cash.Proof.normNeg _ _ _ qq23 qq27) qq27
                                        have qq30 := fun (qq1 : ¬Nat.cast (Finset.card l) * qq2 + qq2 ≤ Nat.cast (Finset.card l + 1) * qq2) => have qq29 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq28
                                          (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ qq1) :); (RankCircuits.Cash.Proof.hfalse qq29 :)
                                        exact Classical.byContradiction qq30)),?_⟩
      intro q' h'
      rcases Finset.mem_insert.mp h' with h|h

      · subst q'
        refine ⟨a, fun v cv pv => cert v pv ?_⟩
        have calm₀ : Calm μ y r (printBlock q.1 false) := score _ (pair q m)
        have cz : y.Below r z := mid.mono (by (set_option backward.isDefEq.respectTransparency false in
                                               have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                               let qq3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                               have qq4 := @RankCircuits.Cash.Proof.normAtom ℝ qq3 (Nat.cast u)
                                               have qq5 := @RankCircuits.Cash.Proof.azl ℝ qq3 RankCircuits.Cash.Proof.z
                                               have qq6 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq3) qq5
                                               let qq7 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps
                                               have qq8 := @RankCircuits.Cash.Proof.azr ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq7)
                                               have qq9 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq4 qq6 qq8
                                               have qq10 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq9 (@RankCircuits.Cash.Rules.natNonneg ℝ qq3 u)
                                               have qq11 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                               have qq12 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) qq11
                                               have qq13 := Grains.Proof.lower _ _ _ qq12 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                               have qq14 := Grains.Proof.lower _ _ _ qq13 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                               have qq15 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                               have qq16 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                               have qq17 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ qq14 qq15) (Grains.Proof.head _ _ _ _ qq16)
                                               have qq18 := Grains.Proof.lower _ _ _ qq17 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq16))
                                               have qq19 := Grains.Proof.lower _ _ _ qq18 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq16)))
                                               have qq20 := Grains.Proof.pre_pos _ 3 _ qq19 Grains.Proof.eps_pos
                                               have qq21 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ qq18 qq20) rfl
                                               let qq22 : ℝ := Nat.cast (Scale.F P.s)
                                               let qq23 := qq22 ^ 3
                                               let qq24 := RankCircuits.Cash.Proof.pre qq23⁻¹ 1 RankCircuits.Cash.Proof.eps
                                               have qq25 := RankCircuits.Cash.Proof.preL d _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq24)
                                               have qq26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq25 (@Eq.refl Bool true)
                                               have qq27 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 d) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 (qq23⁻¹)) qq26
                                               have qq28 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq3 d qq23) qq27
                                               have qq29 := @RankCircuits.Cash.Proof.epsL ℝ qq3 RankCircuits.Cash.Proof.eps
                                               have qq30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq29 rfl
                                               have qq31 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq3 2) qq30
                                               let qq32 := RankCircuits.Cash.Proof.pre d 1 qq24
                                               have qq33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq32) (@Eq.refl Bool true)
                                               have qq34 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq28 qq31 qq33
                                               have qq35 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq3 r 2) qq34
                                               let qq36 : ℝ := Nat.cast (Scale.T P.s)
                                               have qq37 := RankCircuits.Cash.Proof.preR qq36 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq7)
                                               have qq38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq37 rfl
                                               have qq39 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq4 (@RankCircuits.Cash.Proof.normAtom ℝ qq3 qq36) qq38
                                               have qq40 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 (RankCircuits.Cash.Proof.pre qq36 1 qq7) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have qq41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq35 (RankCircuits.Cash.Proof.normNeg _ _ _ qq39 qq40) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                               have qq42 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq41 half
                                               have qq43 := RankCircuits.Cash.Proof.preR qq22 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq7)
                                               have qq44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL qq36 _ _ _ 1 qq43) (@Eq.refl Bool true)
                                               have qq45 := RankCircuits.Cash.Proof.preR qq22 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq32)
                                               have qq46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) qq45 (@Eq.refl Bool true)
                                               let qq47 := RankCircuits.Cash.Proof.pre qq22 3 qq32
                                               let qq48 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq47
                                               have qq49 := @RankCircuits.Cash.Proof.ajs ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre qq36 1 (RankCircuits.Cash.Proof.pre qq22 3 qq7))) qq48
                                               have qq50 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq44 qq46 qq49
                                               have qq51 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq42 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq20 rfl) qq50
                                               have qq52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq22 _ _ _ 2 1 qq29) rfl
                                               have qq53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq22 _ _ _ 1 1 qq29) rfl
                                               have qq54 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ qq22 _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 qq22)) qq53
                                               have qq55 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq54 (@RankCircuits.Cash.Proof.normAtom ℝ qq3 qq22) qq52
                                               have qq56 := RankCircuits.Cash.Proof.preL qq22 _ _ _ 3 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq24)
                                               have qq57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq56 (@Eq.refl Bool true)
                                               have qq58 := @RankCircuits.Cash.Proof.ajs ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq22 3 qq24)) (RankCircuits.Cash.Proof.leaf
                                                 ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                               have qq59 := Grains.Proof.invert _ _ _ _ _ qq55 (@RankCircuits.Cash.Proof.normAtom ℝ qq3 (qq23⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq20 rfl) qq57 qq58
                                               have qq60 := @RankCircuits.Cash.Proof.epsL ℝ qq3 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)
                                               have qq61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) qq60 rfl
                                               have qq62 := @RankCircuits.Cash.Proof.preR ℝ _ d qq24 RankCircuits.Cash.Proof.eps qq24 1 (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq24)
                                               have qq63 := @RankCircuits.Cash.Proof.preL ℝ _ qq22 qq24 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) qq32 3 qq62
                                               have qq64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) qq63 (@Eq.refl Bool true)
                                               have qq65 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq61 qq64 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                               have qq66 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq51 (RankCircuits.Cash.Proof.heqMul _ _ _ qq59 qq65) (@RankCircuits.Cash.Proof.left0 ℝ _ qq48 _ _ _ _
                                                 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ qq48 _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq47 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                                 (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                               have qq67 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq32 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                                               have qq68 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have qq69 := @RankCircuits.Cash.Proof.normNeg ℝ _ (d / qq23) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq32) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq32) qq28 qq68
                                               have qq70 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq35 qq69 qq67
                                               have qq72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) qq45 rfl
                                               have qq74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq60 rfl
                                               have qq75 := @RankCircuits.Cash.Proof.ajs ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)) qq48
                                               have qq76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq63 rfl
                                               have qq77 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq74 qq76 qq75
                                               have qq78 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq47 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                               have qq79 := @RankCircuits.Cash.Proof.azl ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps))
                                               have qq80 := @RankCircuits.Cash.Proof.right0 ℝ _ qq48 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                                 ⟨0, 1, 1⟩ qq47) RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)) qq78 qq79
                                               have qq83 := RankCircuits.Cash.Proof.preL qq22 _ _ _ 3 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq7)
                                               have qq84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL qq36 _ _ _ 1 qq83) (@Eq.refl Bool true)
                                               have qq86 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have qq88 := fun (qq1 : ¬r / 2 ≤ r) => have qq71 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq70 (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :);
                                                 have qq73 := (@RankCircuits.Cash.Proof.hmul ℝ _ RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq32) (RankCircuits.Cash.Proof.leaf
                                                 ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq22 3 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq47) qq71 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq20 rfl) qq72 :);
                                                 have qq81 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq73 (RankCircuits.Cash.Proof.heqMul _ _ _ qq59 qq77) qq80 :);
                                                 have qq82 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq66 qq81 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                                                 have qq85 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ qq21 qq82 qq84 :); have qq87 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq10 qq85 qq86 :);
                                                 (RankCircuits.Cash.Proof.hfalse qq87 :)
                                               exact Classical.byContradiction qq88))
        (set_option backward.isDefEq.respectTransparency false in
         let qq2 := printBlock q.1 false
         let qq3 := State.value z μ qq2
         let qq4 := State.value v μ qq2
         let qq5 := qq3 - qq4
         let qq6 := |qq5|
         let qq7 : ℝ := Nat.cast (Scale.F P.s)
         let qq8 := qq7⁻¹
         let qq10 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
         let qq11 := |qq5|
         let qq12 := RankCircuits.Cash.Proof.pre qq4 1 RankCircuits.Cash.Proof.eps
         have qq13 := @RankCircuits.Cash.Proof.cLeaf ℝ qq10 qq12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq14 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq10 qq4) qq13
         let qq15 := RankCircuits.Cash.Proof.pre qq3 1 RankCircuits.Cash.Proof.eps
         let qq16 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq15
         let qq17 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq12
         have qq18 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq10 qq3) qq14 (@RankCircuits.Cash.Proof.aj ℝ qq10 qq16 qq17)
         let qq19 := RankCircuits.Cash.Proof.pre qq6 1 RankCircuits.Cash.Proof.eps
         have qq20 := @RankCircuits.Cash.Proof.cLeaf ℝ qq10 qq19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq21 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq10 qq6) qq20
         let qq22 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq19
         let qq23 := RankCircuits.Cash.Proof.node qq22 qq17
         have qq24 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq10 qq17 qq22) (@RankCircuits.Cash.Proof.aj ℝ qq10 qq16 qq23)
         have qq25 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq18 qq21 qq24
         have qq27 := fun (qq9 : qq11 = qq5) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq25 qq9
         have qq29 := @RankCircuits.Cash.Proof.cLeaf ℝ qq10 qq15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq30 := @RankCircuits.Cash.Proof.cLeaf ℝ qq10 qq12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq31 := @RankCircuits.Cash.Proof.azl ℝ qq10 RankCircuits.Cash.Proof.z
         have qq32 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq29 qq30 qq31
         let qq33 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq12
         let qq34 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq15
         let qq35 := RankCircuits.Cash.Proof.node qq22 qq33
         have qq36 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq10 qq33 qq22) (@RankCircuits.Cash.Proof.aj ℝ qq10 qq34 qq35)
         have qq37 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ qq18 qq32) qq21 qq36
         have qq39 := fun (qq28 : qq11 = -qq5) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq37 qq28
         have qq40 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ qq10 qq5)
         let qq42 := RankCircuits.Cash.Proof.pre qq8 1 RankCircuits.Cash.Proof.eps
         have qq43 := @RankCircuits.Cash.Proof.cLeaf ℝ qq10 qq42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq44 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq10 qq8) qq43
         let qq45 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq19
         have qq46 := @RankCircuits.Cash.Proof.ajs ℝ qq10 qq45 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq42)
         have qq47 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq10 qq6) qq44 qq46
         have qq49 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
         have qq50 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) qq49
         have qq51 := Grains.Proof.lower _ _ _ qq50 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
         have qq52 := Grains.Proof.lower _ _ _ qq51 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
         have qq53 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
         have qq54 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
         have qq55 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ qq52 qq53) (Grains.Proof.head _ _ _ _ qq54)
         have qq56 := Grains.Proof.lower _ _ _ qq55 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq54))
         have qq57 := Grains.Proof.lower _ _ _ qq56 (@Grains.Proof.head _ qq7 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq54)))
         have qq58 := Grains.Proof.pre_pos _ 1 _ qq57 Grains.Proof.eps_pos
         have qq59 := RankCircuits.Cash.Proof.preR qq7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq10 qq42)
         have qq60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq59 rfl
         have qq61 := @RankCircuits.Cash.Proof.preR ℝ _ qq7 qq19 RankCircuits.Cash.Proof.eps qq19 1 (@RankCircuits.Cash.Proof.epsR ℝ qq10 qq19)
         have qq62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq61 (@Eq.refl Bool true)
         let qq63 := RankCircuits.Cash.Proof.pre qq7 1 qq42
         let qq64 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq63
         let qq65 := RankCircuits.Cash.Proof.pre qq7 1 qq19
         have qq66 := @RankCircuits.Cash.Proof.ajs ℝ qq10 qq64 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq65)
         have qq67 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq60 qq62 qq66
         have qq69 := RankCircuits.Cash.Proof.preL qq7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq10 qq42)
         have qq70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq69 rfl
         let qq71 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq63
         have qq72 := @RankCircuits.Cash.Proof.ajs ℝ qq10 qq71 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
         have qq73 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq10 qq7) (@RankCircuits.Cash.Proof.normAtom ℝ qq10 qq8) (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq58 rfl) qq70 qq72
         have qq74 := @RankCircuits.Cash.Proof.epsL ℝ qq10 RankCircuits.Cash.Proof.eps
         have qq75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq74 rfl
         have qq76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq10 qq63) (@Eq.refl Bool true)
         have qq77 := @RankCircuits.Cash.Proof.aj ℝ qq10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq71
         have qq78 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq71 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
           ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq71 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq71) qq75 qq76 qq77
         have qq80 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ qq3 _ qq34 _ (@RankCircuits.Cash.Proof.normAdd ℝ _ qq4 qq8 qq33 _ _
           (@RankCircuits.Cash.Proof.normAtom ℝ qq10 qq4) (@RankCircuits.Cash.Proof.normAtom ℝ qq10 qq8) (@RankCircuits.Cash.Proof.ajs ℝ _ qq33 _)) (@RankCircuits.Cash.Proof.normNeg ℝ _ qq3 qq16 qq34
           (@RankCircuits.Cash.Proof.normAtom ℝ qq10 qq3) qq29) (@RankCircuits.Cash.Proof.left0 ℝ _ _ qq33 qq34 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ qq34) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq33))) (@calm₀ _ _ cz cv)
         have qq81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq59 rfl
         have qq82 := RankCircuits.Cash.Proof.preR qq7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq10 qq15)
         have qq83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq82 rfl
         let qq84 := RankCircuits.Cash.Proof.pre qq7 1 qq15
         let qq85 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq84
         have qq86 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq81 qq83 (@RankCircuits.Cash.Proof.ajs ℝ qq10 qq71 qq85)
         have qq87 := RankCircuits.Cash.Proof.preR qq7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq10 qq12)
         have qq88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq87 rfl
         let qq89 := RankCircuits.Cash.Proof.pre qq7 1 qq12
         let qq90 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq89
         have qq91 := @RankCircuits.Cash.Proof.ajs ℝ qq10 (RankCircuits.Cash.Proof.node qq85 qq71) qq90
         have qq92 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq86 qq88 qq91
         have qq93 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq80 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq58 rfl) qq92
         have qq94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq74 rfl
         have qq95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq10 qq63) rfl
         have qq96 := @RankCircuits.Cash.Proof.aj ℝ qq10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq64
         have qq97 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq71 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
           ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq64 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq64) qq94 qq95 qq96
         have qq98 := @RankCircuits.Cash.Proof.ajs ℝ qq10 qq90 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
         have qq99 := @RankCircuits.Cash.Proof.cLeaf ℝ qq10 qq63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq100 := @RankCircuits.Cash.Proof.left1 ℝ _ qq85 qq71 qq64 RankCircuits.Cash.Proof.z qq85 qq99 (@RankCircuits.Cash.Proof.azr ℝ qq10 qq85)
         have qq101 := @RankCircuits.Cash.Proof.aj ℝ qq10 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq90) qq85
         have qq102 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq98 qq100 qq101
         have qq103 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq93 (RankCircuits.Cash.Proof.heqMul _ _ _ qq73 qq97) qq102
         have qq104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq82 rfl
         have qq105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq61 rfl
         have qq106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq87 rfl
         let qq107 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq65
         let qq108 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq89
         have qq109 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq105 qq106 (@RankCircuits.Cash.Proof.aj ℝ qq10 qq107 qq108)
         have qq110 := @RankCircuits.Cash.Proof.ajs ℝ qq10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq84) (RankCircuits.Cash.Proof.node qq107 qq108)
         have qq111 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq104 qq109 qq110
         have qq116 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ qq4 _ qq17 _ (@RankCircuits.Cash.Proof.normAdd ℝ _ qq3 qq8 qq16 _ _
           (@RankCircuits.Cash.Proof.normAtom ℝ qq10 qq3) (@RankCircuits.Cash.Proof.normAtom ℝ qq10 qq8) (@RankCircuits.Cash.Proof.ajs ℝ _ qq16 _)) qq14 (@RankCircuits.Cash.Proof.aj ℝ _ _ qq17)) (@calm₀ _ _ cv cz)
         have qq117 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq116 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq58 rfl) (@RankCircuits.Cash.Proof.mulL ℝ _ _ qq17 _ _ qq108 _ (@RankCircuits.Cash.Proof.mulL ℝ _ _ qq16 _ qq71 _ _ qq81 qq104
           (@RankCircuits.Cash.Proof.ajs ℝ _ qq71 _)) qq106 (@RankCircuits.Cash.Proof.ajs ℝ _ _ qq108))
         have qq118 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq117 (RankCircuits.Cash.Proof.heqMul _ _ _ qq73 qq97) (@RankCircuits.Cash.Proof.both ℝ _ qq108 _ _ qq64 _ _ _
           (@RankCircuits.Cash.Proof.ajs ℝ _ qq108 _) (@RankCircuits.Cash.Proof.left1 ℝ _ _ qq71 qq64 _ _ qq99 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
         have qq119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq10 qq15) rfl
         have qq120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq10 qq19) rfl
         have qq121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq10 qq12) rfl
         have qq122 := @RankCircuits.Cash.Proof.mulL ℝ _ qq22 qq33 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq45 qq17 (RankCircuits.Cash.Proof.node qq45 qq17) qq120 qq121
           (@RankCircuits.Cash.Proof.aj ℝ qq10 qq45 qq17)
         have qq123 := @RankCircuits.Cash.Proof.aj ℝ qq10 qq16 (RankCircuits.Cash.Proof.node qq45 qq17)
         have qq124 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq119 qq122 qq123
         have qq125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq82 rfl
         have qq126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq61 rfl
         have qq127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq87 rfl
         have qq128 := @RankCircuits.Cash.Proof.mulL ℝ _ qq45 qq17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre qq7 1 RankCircuits.Cash.Proof.eps)) qq107 qq90 (RankCircuits.Cash.Proof.node qq107 qq90) qq126 qq127
           (@RankCircuits.Cash.Proof.aj ℝ qq10 qq107 qq90)
         have qq129 := @RankCircuits.Cash.Proof.ajs ℝ qq10 qq85 (RankCircuits.Cash.Proof.node qq107 qq90)
         have qq130 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq125 qq128 qq129
         have qq136 := fun (qq1 : ¬qq6 ≤ qq8) => have qq48 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq47 (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :);
           have qq68 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq48 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq58 rfl) qq67 :); have qq79 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq68
           (RankCircuits.Cash.Proof.heqMul _ _ _ qq73 qq78) (@RankCircuits.Cash.Proof.both ℝ _ _ qq64 _ qq71 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq63 _ _ (@Eq.refl Bool true))
           (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have qq114 := (fun (qq41 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node qq16 qq23)) =>
           have qq112 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq103 (RankCircuits.Cash.Proof.heqMul _ _ _ qq41 qq111) (@RankCircuits.Cash.Proof.both ℝ _ _ qq85 _ _ _ _ _
           (@RankCircuits.Cash.Proof.both ℝ _ _ qq90 qq107 qq108 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ qq107) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq89 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
           (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq84 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
           have qq113 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq79 qq112 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ qq107 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _
           (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq65 _ _ (@Eq.refl Bool true)) qq31) :); (RankCircuits.Cash.Proof.hfalse qq113 :) :); have qq134 := (fun
           (qq115 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node qq34 qq35)) => have qq131 := (RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ qq115 qq124) qq130 :);
           have qq132 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq118 qq131 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ qq85 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ qq108 qq107 qq90 _ _ _
           (@RankCircuits.Cash.Proof.aj ℝ _ _ qq107) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq89 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq84 _ _ (@Eq.refl Bool true))
           (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have qq133 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq79 qq132 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ qq107 _ _ _
           (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq65 _ _ (@Eq.refl Bool true)) qq31) :); (RankCircuits.Cash.Proof.hfalse qq133 :) :);
           (Or.elim (Or.imp qq27 qq39 (And.right (And.right qq40))) qq114 qq134 :)
         exact Classical.byContradiction qq136)
      · obtain ⟨a',old⟩ := saved q' h
        exact ⟨a',fun v cv pv => old v cv (p.trans pv)⟩
  obtain ⟨z,b,saved⟩ := loop s (by rfl)
  have mid := b.mono (cost_le _ le_rfl)
  refine ⟨z,(c.trans mid).mono (by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                    have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                    have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast u)
                                    have q6 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                    have q7 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q6
                                    have q8 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))
                                    have q9 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q5 q7 q8
                                    have q10 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q9 (@RankCircuits.Cash.Rules.natNonneg ℝ q4 u)
                                    have q11 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                    have q12 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q11
                                    have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                    have q14 := Grains.Proof.lower _ _ _ q13 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                    have q15 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                    have q16 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                    have q17 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q14 q15) (Grains.Proof.head _ _ _ _ q16)
                                    have q18 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q16))
                                    have q19 := Grains.Proof.lower _ _ _ q18 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q16)))
                                    have q20 := Grains.Proof.pre_pos _ 3 _ q19 Grains.Proof.eps_pos
                                    have q21 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ q18 q20) rfl
                                    have q22 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)
                                    let q23 : ℝ := Nat.cast (Scale.F P.s)
                                    have q24 := RankCircuits.Cash.Proof.preR (Nat.cast (Scale.T P.s)) _ _ _ 1 (RankCircuits.Cash.Proof.preR q23 _ _ _ 3 q22)
                                    have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 (@Eq.refl Bool true)
                                    have q26 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q10 q21 q25
                                    have q27 := @RankCircuits.Cash.Rules.div_rule ℝ q4 d (q23 ^ 3 :)
                                    have q28 := @RankCircuits.Cash.Proof.normAtom ℝ q4 ((q23 ^ 3)⁻¹ :)
                                    have q29 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (q23 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps :)
                                    have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL d _ _ _ 1 q29) (@Eq.refl Bool true)
                                    have q31 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 d) q28 q30
                                    have q32 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                    have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q32 rfl
                                    have q34 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q33
                                    have q35 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre d 1 (RankCircuits.Cash.Proof.pre (q23 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps) :)
                                    have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q35 (@Eq.refl Bool true)
                                    have q37 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q27 q31) q34 q36
                                    have q38 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 r 2) q37
                                    have q39 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast (Scale.T P.s))
                                    have q40 := RankCircuits.Cash.Proof.preR (Nat.cast (Scale.T P.s)) _ _ _ 1 q22
                                    have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                                    have q42 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q5 q39 q41
                                    have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast (Scale.T P.s)) 1 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)) (⟨1, 0, 0⟩)
                                      (⟨0, 1, 0⟩) rfl
                                    have q44 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q38 (RankCircuits.Cash.Proof.normNeg _ _ _ q42 q43) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                    have q45 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q44 half
                                    have q46 := RankCircuits.Cash.Proof.preL (Nat.cast (Scale.T P.s)) _ _ _ 1 (RankCircuits.Cash.Proof.preR q23 _ _ _ 3 q22)
                                    have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q46 (@Eq.refl Bool true)
                                    have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q23 _ _ _ 3 q35) rfl
                                    have q49 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (Scale.T P.s)) 1 (RankCircuits.Cash.Proof.pre q23 3
                                      (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ (RankCircuits.Cash.Proof.pre q23 3 (RankCircuits.Cash.Proof.pre d 1
                                      (RankCircuits.Cash.Proof.pre (q23 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps))) :)
                                    have q50 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q47 q48 q49
                                    have q51 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q45 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q20 rfl) q50
                                    have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q23 _ _ _ 2 1 q32) rfl
                                    have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q23 _ _ _ 1 1 q32) rfl
                                    have q54 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q23 _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q23)) q53
                                    have q55 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q54 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q23) q52
                                    have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q23 _ _ _ 3 q29) rfl
                                    have q57 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q23 3 (RankCircuits.Cash.Proof.pre (q23 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps)) :)
                                      (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                    have q58 := Grains.Proof.invert _ _ _ _ _ q55 q28 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q20 rfl) q56 q57
                                    have q59 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)
                                    have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) q59 rfl
                                    have q61 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (q23 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps :)
                                    have q62 := RankCircuits.Cash.Proof.preL q23 _ _ _ 3 (RankCircuits.Cash.Proof.preR d _ _ _ 1 q61)
                                    have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q62 (@Eq.refl Bool true)
                                    have q64 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q60 q63 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                    have q65 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q51 (RankCircuits.Cash.Proof.heqMul _ _ _ q58 q64) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                      (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    have q66 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q26 q65 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
                                      (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
                                    have q67 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ q23 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q16))) 0 3 _ 3 _ _ (Grains.Proof.nil q23) rfl
                                    let q68 := RankCircuits.Cash.Proof.pre q23 3 RankCircuits.Cash.Proof.eps
                                    have q69 := Grains.Proof.step _ _ _ q17 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q16)) 0 0 _ 3000000 RankCircuits.Cash.Proof.eps q68 q67 rfl
                                    have q70 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q14 q15) (Grains.Proof.head _ _ _ _ q16) 0 0 _ 3000000000000 RankCircuits.Cash.Proof.eps q68 q69 rfl
                                    have q71 := Grains.Proof.step _ _ _ q14 q15 0 0 _ 192000000000000 RankCircuits.Cash.Proof.eps q68 q70 rfl
                                    have q72 := Grains.Proof.step _ _ _ q13 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                      (Scale.grain P.s))))) 0 0 _ 6144000000000000 RankCircuits.Cash.Proof.eps q68 q71 rfl
                                    have q73 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                      (Scale.grain P.s)))) 0 0 _ 196608000000000000 RankCircuits.Cash.Proof.eps q68 q72 rfl
                                    have q74 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q11 0 0 _ 196608000000000000 RankCircuits.Cash.Proof.eps q68 q73 rfl
                                    have q75 := Grains.Proof.repay 1000000 196608000000000000 13 RankCircuits.Cash.Proof.eps q68 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                      ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q68))
                                      (Grains.Proof.b_one 1000000 rfl) q74 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q76 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                    have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                      (⟨1, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 1⟩) q32 rfl
                                    have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                      (⟨1, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q68) rfl
                                    have q79 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                      ⟨1, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q68)
                                    have q80 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q77 q78 q79
                                    have q81 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q75 q76 q80
                                    have q82 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q20 rfl
                                    have q83 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q68 (⟨1, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                      (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 1999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 3⟩) rfl
                                    have q84 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ q68)
                                    have q85 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q81 q82 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q83 q84)
                                    have q86 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)
                                    have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 3⟩) q86 rfl
                                    have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 3⟩) (⟨1, 0, 7⟩) (RankCircuits.Cash.Proof.preR q23 _ _ _ 3 q86) rfl
                                    have q89 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩
                                      (RankCircuits.Cash.Proof.pre q23 3 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)))
                                    have q90 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q87 q88 q89
                                    have q91 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q66 q85 q90
                                    have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) q32 rfl
                                    have q93 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 4) q92
                                    have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) q86 rfl
                                    have q95 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 d) q93 q94
                                    have q96 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 d 4) q95
                                    have q97 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q96 q38 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q86 rfl
                                    have q99 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 d) q34 q98
                                    have q100 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 d 2) q99
                                    have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                    have q102 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 3⟩) (⟨0, 1, 1⟩) (⟨0, 1, 3⟩) rfl
                                    have q103 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩
                                      (RankCircuits.Cash.Proof.pre d 1 (RankCircuits.Cash.Proof.pre (q23 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps)) :)
                                    have q104 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q102 q103
                                    have q105 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q97 (RankCircuits.Cash.Proof.normNeg _ _ _ q100 q101) q104
                                    have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) (RankCircuits.Cash.Proof.preR q23 _ _ _ 3 q86) rfl
                                    have q108 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ (RankCircuits.Cash.Proof.pre q23 3 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)))
                                      (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ (RankCircuits.Cash.Proof.pre q23 3 (RankCircuits.Cash.Proof.pre d 1 (RankCircuits.Cash.Proof.pre (q23 ^ 3)⁻¹ 1 RankCircuits.Cash.Proof.eps))) :)
                                    have q109 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q107 q48 q108
                                    have q112 := Grains.Proof.pos (⟨1, 0, 1⟩) _ Grains.Proof.eps_pos rfl
                                    have q113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 3⟩) q86 rfl
                                    have q114 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre q23 3 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps))
                                    have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨1, 0, 1⟩) (⟨0, 1, 7⟩) q114 (@Eq.refl Bool true)
                                    have q116 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩
                                      (RankCircuits.Cash.Proof.pre q23 3 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)))
                                    have q117 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q113 q115 q116
                                    have q120 := fun (q1 : ¬d / 4 + r / 2 ≤ d / 2) => have q106 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q105 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                      have q110 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q106 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q20 rfl) q109 :); have q111 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q110
                                      (RankCircuits.Cash.Proof.heqMul _ _ _ q58 q64) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _
                                      (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                      have q118 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q111 q112 q117 :);
                                      have q119 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q91 q118 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                      (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q6) :); (RankCircuits.Cash.Proof.hfalse q119 :)
                                    exact Classical.byContradiction q120)),?_⟩
  intro q h
  obtain ⟨a,cert⟩ := saved q h
  exact ⟨a,fun v cv => cert v ((mid.trans cv).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                        have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                        let qq3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                        have qq4 := @RankCircuits.Cash.Proof.normAtom ℝ qq3 (Nat.cast u)
                                                        have qq5 := @RankCircuits.Cash.Proof.azl ℝ qq3 RankCircuits.Cash.Proof.z
                                                        have qq6 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq3) qq5
                                                        let qq7 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps
                                                        have qq8 := @RankCircuits.Cash.Proof.azr ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq7)
                                                        have qq9 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq4 qq6 qq8
                                                        have qq10 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq9 (@RankCircuits.Cash.Rules.natNonneg ℝ qq3 u)
                                                        have qq11 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                        have qq12 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) qq11
                                                        have qq13 := Grains.Proof.lower _ _ _ qq12 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                        have qq14 := Grains.Proof.lower _ _ _ qq13 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                        have qq15 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                        have qq16 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                        have qq17 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ qq14 qq15) (Grains.Proof.head _ _ _ _ qq16)
                                                        let qq18 : ℝ := Nat.cast (Scale.T P.s)
                                                        have qq19 := Grains.Proof.step _ _ _ qq17 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq16)) 0 1 _ 1 _ _ (Grains.Proof.nil qq18) rfl
                                                        let qq20 := RankCircuits.Cash.Proof.pre qq18 1 RankCircuits.Cash.Proof.eps
                                                        have qq21 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ qq14 qq15) (Grains.Proof.head _ _ _ _ qq16) 0 0 _ 1000000 RankCircuits.Cash.Proof.eps qq20 qq19 rfl
                                                        have qq22 := Grains.Proof.step _ _ _ qq14 qq15 0 0 _ 64000000 RankCircuits.Cash.Proof.eps qq20 qq21 rfl
                                                        have qq23 := Grains.Proof.step _ _ _ qq13 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                          (Scale.grain P.s))))) 0 0 _ 2048000000 RankCircuits.Cash.Proof.eps qq20 qq22 rfl
                                                        have qq24 := Grains.Proof.step _ _ _ qq12 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                          (Scale.grain P.s)))) 0 0 _ 65536000000 RankCircuits.Cash.Proof.eps qq20 qq23 rfl
                                                        have qq25 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _
                                                          (@Scale.grain _))) 0 0 _ 65536000000 RankCircuits.Cash.Proof.eps qq20 qq24 rfl
                                                        let qq26 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq20
                                                        have qq27 := Grains.Proof.repay 1000000 65536000000 13 RankCircuits.Cash.Proof.eps qq20 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                          ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) qq26) (Grains.Proof.b_one 1000000 rfl) qq25 rfl
                                                          (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                        have qq28 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                        have qq29 := @RankCircuits.Cash.Proof.epsL ℝ qq3 RankCircuits.Cash.Proof.eps
                                                        have qq30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                          (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) qq29 rfl
                                                        have qq31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                          (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq20) rfl
                                                        have qq32 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                          ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ qq20)
                                                        have qq33 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq30 qq31 qq32
                                                        have qq34 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq27 qq28 qq33
                                                        have qq35 := Grains.Proof.lower _ _ _ qq17 (@Grains.Proof.head _ qq18 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq16))
                                                        have qq36 := Grains.Proof.pre_pos _ 1 _ qq35 Grains.Proof.eps_pos
                                                        have qq37 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ qq36 rfl
                                                        have qq38 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq26
                                                        have qq39 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq20 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                          (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                                        have qq40 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq39 qq38
                                                        have qq41 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq34 qq37 qq40
                                                        have qq42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq7) rfl
                                                        have qq43 := RankCircuits.Cash.Proof.preR qq18 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq7)
                                                        have qq44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq43 rfl
                                                        let qq45 := RankCircuits.Cash.Proof.pre qq18 1 qq7
                                                        have qq46 := @RankCircuits.Cash.Proof.ajs ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq7) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq45)
                                                        have qq47 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq42 qq44 qq46
                                                        have qq48 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq10 qq41 qq47
                                                        have qq49 := Grains.Proof.lower _ _ _ qq35 (@Grains.Proof.head qq18 _ 1000000 _ (@Grains.Proof.tail _ qq18 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq16)))
                                                        have qq50 := Grains.Proof.pre_pos _ 3 _ qq49 Grains.Proof.eps_pos
                                                        let qq51 : ℝ := Nat.cast (Scale.F P.s)
                                                        let qq52 := qq51 ^ 3
                                                        let qq53 := RankCircuits.Cash.Proof.pre qq52⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                        have qq54 := RankCircuits.Cash.Proof.preL d _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq53)
                                                        have qq55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq54 (@Eq.refl Bool true)
                                                        have qq56 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 d) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 (qq52⁻¹)) qq55
                                                        have qq57 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq3 d qq52) qq56
                                                        have qq58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq29 rfl
                                                        have qq59 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq3 2) qq58
                                                        let qq60 := RankCircuits.Cash.Proof.pre d 1 qq53
                                                        have qq61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq60) (@Eq.refl Bool true)
                                                        have qq62 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq57 qq59 qq61
                                                        have qq63 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq3 r 2) qq62
                                                        have qq64 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have qq65 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq4 (@RankCircuits.Cash.Proof.normAtom ℝ qq3 qq18) qq44
                                                        have qq66 := @RankCircuits.Cash.Proof.ajs ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq60) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq45)
                                                        have qq67 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq63 (RankCircuits.Cash.Proof.normNeg _ _ _ qq65 qq64) qq66
                                                        have qq68 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq67 half
                                                        have qq69 := RankCircuits.Cash.Proof.preR qq51 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq7)
                                                        have qq70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL qq18 _ _ _ 1 qq69) (@Eq.refl Bool true)
                                                        have qq71 := RankCircuits.Cash.Proof.preR qq51 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq60)
                                                        have qq72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) qq71 (@Eq.refl Bool true)
                                                        let qq73 := RankCircuits.Cash.Proof.pre qq51 3 qq7
                                                        let qq74 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre qq18 1 qq73)
                                                        let qq75 := RankCircuits.Cash.Proof.pre qq51 3 qq60
                                                        let qq76 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq75
                                                        have qq77 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq70 qq72 (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq74 qq76)
                                                        have qq78 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq68 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq50 rfl) qq77
                                                        have qq79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq51 _ _ _ 2 1 qq29) rfl
                                                        have qq80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq51 _ _ _ 1 1 qq29) rfl
                                                        have qq81 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ qq51 _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 qq51)) qq80
                                                        have qq82 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq81 (@RankCircuits.Cash.Proof.normAtom ℝ qq3 qq51) qq79
                                                        have qq83 := RankCircuits.Cash.Proof.preL qq51 _ _ _ 3 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq53)
                                                        have qq84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq83 (@Eq.refl Bool true)
                                                        have qq85 := @RankCircuits.Cash.Proof.ajs ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq51 3 qq53)) (RankCircuits.Cash.Proof.leaf
                                                          ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                        have qq86 := Grains.Proof.invert _ _ _ _ _ qq82 (@RankCircuits.Cash.Proof.normAtom ℝ qq3 (qq52⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq50 rfl) qq84 qq85
                                                        have qq87 := @RankCircuits.Cash.Proof.epsL ℝ qq3 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)
                                                        have qq88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) qq87 rfl
                                                        have qq89 := @RankCircuits.Cash.Proof.preR ℝ _ d qq53 RankCircuits.Cash.Proof.eps qq53 1 (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq53)
                                                        have qq90 := @RankCircuits.Cash.Proof.preL ℝ _ qq51 qq53 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) qq60 3 qq89
                                                        have qq91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) qq90 (@Eq.refl Bool true)
                                                        have qq92 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq88 qq91 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                        have qq93 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq78 (RankCircuits.Cash.Proof.heqMul _ _ _ qq86 qq92)
                                                          (@RankCircuits.Cash.Proof.left0 ℝ _ qq76 qq74 _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ qq76 _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq75 _ _ (@Eq.refl Bool true))
                                                          (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq74))
                                                        have qq94 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq63 qq4 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                        have qq95 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have qq96 := @RankCircuits.Cash.Proof.normNeg ℝ _ (d / qq52) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq60) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq60) qq57 qq95
                                                        have qq97 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq60 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                                                        have qq98 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq7) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq60)
                                                        have qq99 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq97 qq98
                                                        have qq100 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq94 qq96 qq99
                                                        have qq102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq69 rfl
                                                        have qq103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) qq71 rfl
                                                        let qq104 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq73
                                                        have qq105 := @RankCircuits.Cash.Proof.ajs ℝ qq3 qq104 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq75)
                                                        have qq106 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq102 qq103 qq105
                                                        have qq108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq87 rfl
                                                        let qq109 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps)
                                                        have qq110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq90 rfl
                                                        have qq111 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq108 qq110 (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq109 qq76)
                                                        have qq112 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq75 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                        have qq113 := @RankCircuits.Cash.Proof.right0 ℝ _ qq76 qq109 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq75) RankCircuits.Cash.Proof.z qq109 qq112
                                                          (@RankCircuits.Cash.Proof.azl ℝ qq3 qq109)
                                                        have qq114 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq113 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq109 qq104)
                                                        have qq117 := RankCircuits.Cash.Proof.preL qq51 _ _ _ 3 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq7)
                                                        have qq118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR qq18 _ _ _ 1 qq117) (@Eq.refl Bool true)
                                                        have qq119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq117 rfl
                                                        have qq120 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq45) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq7) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                          (RankCircuits.Cash.Proof.pre qq51 3 RankCircuits.Cash.Proof.eps)) qq74 qq104 (RankCircuits.Cash.Proof.node qq74 qq104) qq118 qq119 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq74 qq104)
                                                        have qq123 := fun (qq1 : ¬r / 2 + Nat.cast u ≤ r) => have qq101 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq100
                                                          (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :); have qq107 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq101 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq50 rfl) qq106 :);
                                                          have qq115 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq107 (RankCircuits.Cash.Proof.heqMul _ _ _ qq86 qq111) qq114 :);
                                                          have qq116 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq93 qq115
                                                          (@RankCircuits.Cash.Proof.both ℝ _ _ qq74 qq109 qq104 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.aj ℝ _ qq74 qq104)
                                                          (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); have qq121 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq50 rfl) qq116 qq120 :);
                                                          have qq122 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq48 qq121 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ qq64
                                                          (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq7 _ _ (@Eq.refl Bool true)) qq5) :); (RankCircuits.Cash.Proof.hfalse qq122 :)
                                                        exact Classical.byContradiction qq123)))
    (cv.gap.preserves (by (set_option backward.isDefEq.respectTransparency false in
                           have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           let qq3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                           have qq4 := @RankCircuits.Cash.Proof.normAtom ℝ qq3 (Nat.cast u)
                           have qq5 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                           have qq6 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq4 qq4 qq5
                           have qq7 := @RankCircuits.Cash.Proof.epsL ℝ qq3 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)
                           have qq8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq7 rfl
                           have qq9 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq3 2) qq4 qq8
                           have qq10 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                           have qq11 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq6 (RankCircuits.Cash.Proof.normNeg _ _ _ qq9 qq10) qq10
                           have qq13 := fun (qq1 : ¬HAdd.hAdd (α := ℝ) (Nat.cast u) (Nat.cast u) ≤ OfNat.ofNat (nat_lit 2) * Nat.cast u) => have qq12 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq11
                             (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :); (RankCircuits.Cash.Proof.hfalse qq12 :)
                           exact Classical.byContradiction qq13)))⟩

end Tower

end OAI.NumberTheory.EllipticRank.Inv.Palette
