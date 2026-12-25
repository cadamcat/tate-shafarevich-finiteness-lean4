-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Filing

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

namespace Filing
open scoped Classical

def Licensed (C : P.Cabinet) : P.Ticket → Prop
  | .menu m => m.keys ⊆ C.tokens
  | .cut f _ => C.Knows f
  | .trade t => t.input.All (· ∈ C.tokens) ∧ t.output.All (· ∈ C.tokens)
  | .add j => ∀ i, (j.list.slot i).slots.All (Catalog.Slot.All (· ∈ C.tokens))

private theorem footprint (x : SlotList P.C.tokens.Slot)
    (h : x.All (Catalog.Slot.All P.Good)) :
    ∃ s : Finset P.C.Tok,
      s.card ≤ x.size ∧ (∀ t ∈ s, P.Good t) ∧
      ∀ s' : Finset P.C.Tok, s ⊆ s' → x.All (Catalog.Slot.All (· ∈ s')) := by
  let k : P.C.tokens.Slot → Finset P.C.Tok
    | .key t => {t}
    | .aux _ => ∅
  refine ⟨Finset.univ.biUnion (fun i => k (x.slot i)),?_,?_,?_⟩
  · refine (bi_size _ _ (n := 1) (fun i _ => ?_)).trans ?_
    · cases x.slot i <;> simp [k]
    · rw [mul_one,Finset.card_univ]; exact le_rfl
  · intro t ht
    obtain ⟨i,_,m⟩ := Finset.mem_biUnion.mp ht
    specialize h i
    change t ∈ k (x.slot i) at m
    revert h m
    cases x.slot i <;> simp [k,_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi]
    rintro h rfl; exact h

  · intro s h i
    have sub : k (x.slot i) ⊆ s := fun t m =>
      h (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,m⟩)
    revert sub
    cases x.slot i <;> simp [k,_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi]

/-- Collect tokens needed by one ticket. -/
private theorem distill (q : P.Ticket) :
    ∃ s : Finset P.C.Tok, s.card ≤ P.s.M ^ 5 ∧ (∀ t ∈ s, P.Good t) ∧
      ∀ C : P.Cabinet, s ⊆ C.tokens → Licensed C q := by
  cases q with
  | menu m => exact ⟨m.keys,by (set_option backward.isDefEq.respectTransparency false in
                                let q2 := P.s.M ^ 5
                                let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (Finset.card m.keys))
                                have q5 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                let q6 : ℝ := Nat.cast P.s.M
                                have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 1 q5) rfl
                                have q8 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q7
                                have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 2 2 q5) rfl
                                have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 4 1 q5) rfl
                                have q11 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q8 q9) (@RankCircuits.Cash.Proof.normAtom ℝ q3 q6) q10
                                have q12 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q3 P.s.M 5) q11
                                have q13 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q12 (@RankCircuits.Cash.Proof.normOne ℝ q3) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                let q15 := RankCircuits.Cash.Proof.pre q6 5 RankCircuits.Cash.Proof.eps
                                have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q17 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                have q18 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q14 q16 q17
                                have q19 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q2) RankCircuits.Cash.Proof.eps) _ _ q13 q18
                                have q20 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 q19 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                have q22 := @RankCircuits.Cash.Proof.sendCmp ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Finset.card m.keys) P.s.M (@Menu.card P m)
                                have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast (Finset.card m.keys)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                let q24 := RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps
                                have q25 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast
                                  (Finset.card m.keys)) 1 RankCircuits.Cash.Proof.eps))
                                have q26 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q6) (RankCircuits.Cash.Proof.normNeg _ _ _ q4 q23) q25
                                have q28 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                have q29 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q28
                                have q30 := Grains.Proof.lower _ _ _ q29 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                have q31 := Grains.Proof.lower _ _ _ q30 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                have q32 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                have q33 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                have q34 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q31 q32) (Grains.Proof.head _ _ _ _ q33) 1 5 _ 4 _ _ (Grains.Proof.nil q6) rfl
                                have q35 := Grains.Proof.step _ _ _ q31 q32 0 0 _ 256 q24 q15 q34 rfl
                                have q36 := Grains.Proof.step _ _ _ q30 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 8192 q24 q15 q35 rfl
                                have q37 := Grains.Proof.step _ _ _ q29 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 262144 q24 q15 q36 rfl
                                have q38 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 262144 q24 q15 q37 rfl
                                have q39 := Grains.Proof.repay 1000000 262144 13 q24 q15 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (RankCircuits.Cash.Proof.leaf
                                  ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q24)) (Grains.Proof.b_one 1000000 rfl) q38 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                have q40 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                  (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q15) rfl
                                have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                  (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q24) rfl
                                have q43 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q15) (RankCircuits.Cash.Proof.leaf
                                  ⟨0, 1, 0⟩ q24)
                                have q44 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q41 q42 q43
                                have q45 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q39 q40 q44
                                have q46 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                have q47 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q45 q46 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                have q48 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q31 q32) (Grains.Proof.head _ _ _ _ q33)
                                have q49 := Grains.Proof.pre_pos _ 5 _ q48 Grains.Proof.eps_pos
                                have q50 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q49 rfl
                                have q51 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q15 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                  (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                have q52 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q24)
                                have q53 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
                                  (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q24))
                                have q54 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q51 q52) q53
                                have q55 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q47 q50 q54
                                have q57 := fun (q1 : ¬Finset.card m.keys ≤ q2) => have q21 := (@RankCircuits.Cash.Proof.sendGap ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) q2 (Finset.card m.keys) rfl
                                  (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q27 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q20 q21) (RankCircuits.Cash.Proof.certify _ _ _ _ q26 q22)
                                  (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q23 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                  (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q56 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q27 q55
                                  (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q15 _ _ rfl)
                                  (@RankCircuits.Cash.Proof.cLeaf ℝ _ q24 _ _ rfl) q17) q17) :); (RankCircuits.Cash.Proof.hfalse q56 :)
                                exact Classical.byContradiction q57),m.good,fun _ h => h⟩
  | cut f g =>
    exact ⟨{f.k},by rw [Finset.card_singleton]; (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 := P.s.M ^ 5
                                                 have q3 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                 have q4 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q3
                                                 have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                 have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                 have q7 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                 have q8 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                 have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8)
                                                 have q10 := Grains.Proof.pre_pos _ 5 _ q9 Grains.Proof.eps_pos
                                                 let q11 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                 have q12 := @RankCircuits.Cash.Rules.castNatPow ℝ q11 P.s.M 5
                                                 have q13 := @RankCircuits.Cash.Proof.epsL ℝ q11 RankCircuits.Cash.Proof.eps
                                                 let q14 : ℝ := Nat.cast P.s.M
                                                 have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 1 1 q13) rfl
                                                 have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q15
                                                 have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 2 2 q13) rfl
                                                 have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q17
                                                 have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 4 1 q13) rfl
                                                 have q20 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q18 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q14) q19
                                                 have q21 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ (Eq.trans q12 q20) (@RankCircuits.Cash.Proof.normOne ℝ q11) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                 have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 (RankCircuits.Cash.Proof.pre q14 5 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q24 := @RankCircuits.Cash.Proof.azl ℝ q11 RankCircuits.Cash.Proof.z
                                                 have q25 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q22 q23 q24
                                                 have q26 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q2) RankCircuits.Cash.Proof.eps) _ _ q21 q25
                                                 have q27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q11 1) q26 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q22 (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                                 have q29 := @RankCircuits.Cash.Proof.epsR ℝ q11 (RankCircuits.Cash.Proof.pre q14 5 RankCircuits.Cash.Proof.eps)
                                                 have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q29 rfl
                                                 have q32 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                                 have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q35 := fun (q1 : ¬1 ≤ q2) => have q28 := (@RankCircuits.Cash.Proof.sendGap ℝ q11 ℕ (RankCircuits.Cash.embeddingNat ℝ) q2 1 rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                   have q31 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q10 rfl) (RankCircuits.Cash.Proof.certify _ _ _ _ q27 q28) q30 :);
                                                   have q34 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q31 q32 q33 :); (RankCircuits.Cash.Proof.hfalse q34 :)
                                                 exact Classical.byContradiction q35),
      by simpa using g.child false,fun _ h => h (Finset.mem_singleton_self _)⟩
  | trade t =>
    obtain ⟨s,l,g,r⟩ := footprint ((t.input.prod t.output).map .key) (by
      simpa only [_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi] using And.intro t.in_good.2 t.out_good.2)
    simp only [_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi] at l r
    exact ⟨s,by (set_option backward.isDefEq.respectTransparency false in
                 let q2 := P.s.M
                 let q3 := q2 ^ 5
                 let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                 have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast (Finset.card s))
                 have q6 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                 let q7 : ℝ := Nat.cast q2
                 have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q6) rfl
                 have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q8
                 have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 2 q6) rfl
                 have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 4 1 q6) rfl
                 have q12 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q9 q10) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q7) q11
                 have q13 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 q2 5) q12
                 have q14 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q13 (@RankCircuits.Cash.Proof.normOne ℝ q4) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                 have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 let q16 := RankCircuits.Cash.Proof.pre q7 5 RankCircuits.Cash.Proof.eps
                 have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q18 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                 have q19 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q15 q17 q18
                 have q20 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q3) RankCircuits.Cash.Proof.eps) _ _ q14 q19
                 have q21 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q5 q20 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                 let q23 := SlotList.size (Trade.input t)
                 let q24 := SlotList.size (Trade.output t)
                 have q25 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q4 q23 q24) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                   (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))
                 let q26 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Finset.card s)) 1 RankCircuits.Cash.Proof.eps
                 have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 let q28 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q24) 1 RankCircuits.Cash.Proof.eps
                 let q29 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q28
                 have q30 := @RankCircuits.Cash.Proof.ajs ℝ q4 q29 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q26)
                 let q31 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q23) 1 RankCircuits.Cash.Proof.eps
                 let q32 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q31
                 have q33 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q26) q29) q32
                 have q34 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q25 (RankCircuits.Cash.Proof.normNeg _ _ _ q5 q27) (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q30 q33)
                 have q35 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Finset.card s) (q23 + q24) l
                 have q36 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q29
                 have q37 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q26) q29 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26) RankCircuits.Cash.Proof.z q29 q27 (@RankCircuits.Cash.Proof.azl ℝ q4 q29)
                 let q38 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q16
                 have q39 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q29) (RankCircuits.Cash.Proof.node q32 q38)
                 have q40 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q37 q36) (@RankCircuits.Cash.Proof.ajs ℝ q4 q38 q32) q39
                 have q42 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q24 q2 (And.left (@Trade.out_good P t))
                 have q43 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast q24)
                 have q44 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q45 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast q24) q29 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q28) q43 q44
                 let q46 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
                 let q47 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q46
                 have q48 := @RankCircuits.Cash.Proof.ajs ℝ q4 q47 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q28)
                 have q49 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q7) q45 q48
                 have q51 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q23 q2 (And.left (@Trade.in_good P t))
                 have q52 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast q23)
                 have q53 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q54 := @RankCircuits.Cash.Proof.ajs ℝ q4 q47 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q31)
                 have q55 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q7) (RankCircuits.Cash.Proof.normNeg _ _ _ q52 q53) q54
                 have q56 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q46 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                 let q57 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q46
                 have q58 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q56 (@RankCircuits.Cash.Proof.aj ℝ q4 q38 q57)
                 let q59 := RankCircuits.Cash.Proof.node q38 q57
                 have q60 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q53 q58 (@RankCircuits.Cash.Proof.azl ℝ q4 q59)
                 have q61 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q59
                 have q63 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                 have q64 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q63
                 have q65 := Grains.Proof.lower _ _ _ q64 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                 have q66 := Grains.Proof.lower _ _ _ q65 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                 have q67 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                 have q68 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                 have q69 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q66 q67) (Grains.Proof.head _ _ _ _ q68) 1 5 _ 4 _ _ (Grains.Proof.nil q7) rfl
                 have q70 := Grains.Proof.step _ _ _ q66 q67 0 0 _ 256 q46 q16 q69 rfl
                 have q71 := Grains.Proof.step _ _ _ q65 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 8192 q46 q16 q70 rfl
                 have q72 := Grains.Proof.step _ _ _ q64 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 262144 q46 q16 q71 rfl
                 have q73 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 262144 q46 q16 q72 rfl
                 let q74 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q16
                 have q75 := Grains.Proof.repay 1000000 262144 13 q46 q16 (RankCircuits.Cash.Proof.node q74 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q46))
                   (Grains.Proof.b_one 1000000 rfl) q73 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                 have q76 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                 have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                   (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q16) rfl
                 have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                   (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q46) rfl
                 let q79 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q46
                 have q80 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q16) q79
                 have q81 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q77 q78 q80
                 have q82 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q75 q76 q81
                 have q83 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                 have q84 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q82 q83 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                 have q85 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q66 q67) (Grains.Proof.head _ _ _ _ q68)
                 have q86 := Grains.Proof.pre_pos _ 5 _ q85 Grains.Proof.eps_pos
                 have q87 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q86 rfl
                 have q88 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q16 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                   (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                 have q89 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q88 (@RankCircuits.Cash.Proof.aj ℝ q4 q74 q79)
                 have q90 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q74 q79)
                 have q91 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q84 q87 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q89 q90)
                 have q93 := fun (q1 : ¬Finset.card s ≤ q3) => have q22 := (@RankCircuits.Cash.Proof.sendGap ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) q3 (Finset.card s) rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                   have q41 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q21 q22) (RankCircuits.Cash.Proof.certify _ _ _ _ q34 q35) q40 :);
                   have q50 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q41 (RankCircuits.Cash.Proof.certify _ _ _ _ q49 q42) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q47 _ _ _
                   (@RankCircuits.Cash.Proof.left1 ℝ _ _ q29 _ _ _ q44 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.left1 ℝ _ q32 q38 q47 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q38 q47)
                   (@RankCircuits.Cash.Proof.aj ℝ _ q32 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q62 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q50 (RankCircuits.Cash.Proof.certify _ _ _ _ q55 q51)
                   (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q60 q61) :); have q92 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q62 q91
                   (@RankCircuits.Cash.Proof.both ℝ _ _ q59 _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.both ℝ _ q38 q57 q74 q79 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q16 _ _ rfl)
                   (@RankCircuits.Cash.Proof.cLeaf ℝ _ q46 _ _ rfl) q18) q18) :); (RankCircuits.Cash.Proof.hfalse q92 :)
                 exact Classical.byContradiction q93),g,fun _ h => r _ h⟩
  | add j =>
    obtain ⟨s,l,g,r⟩ := footprint (Block.pi j.list.slot).slots (by
      simpa only [_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi] using j.good)
    simp only [_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi] at r
    exact ⟨s,l.trans j.total,g,fun _ h => r _ h⟩

def txs : P.Ticket → Finset P.Trade
  | .trade t => {t}
  | _ => ∅

def adds : P.Ticket → Finset P.Joint
  | .add j => {j}
  | _ => ∅

end Filing

open Filing

/-- Reduce to solving books: collect tokens required by given tickets,
close cabinet, ensure trades nonempty. -/
theorem of_books {E : P.Extra} (hs : ∀ B : P.Book, B.Solved E) : Contract E := by
  classical
  intro s card
  choose u bd g lic using distill (P := P)
  obtain ⟨C,h⟩ := cabinet (s.biUnion u) (by
    refine (bi_size _ _ (fun q _ => bd q)).trans ?_
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := P.s.M
     let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q4 := @RankCircuits.Cash.Rules.castNatMul ℝ q3 (Finset.card s) (q2 ^ 5 :)
     have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (Finset.card s))
     have q6 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
     let q7 : ℝ := Nat.cast q2
     have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q6) rfl
     have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q8
     have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 2 q6) rfl
     have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 4 1 q6) rfl
     have q12 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q9 q10) (@RankCircuits.Cash.Proof.normAtom ℝ q3 q7) q11
     have q13 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q3 q2 5) q12
     have q14 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast (Finset.card s)) 1 RankCircuits.Cash.Proof.eps)
     have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q7 _ _ _ 5 q14) rfl
     have q16 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q5 q13 q15
     have q17 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (Scale.T P.s))
     have q18 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q17 (@RankCircuits.Cash.Proof.normOne ℝ q3) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q20 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Scale.T P.s)) 1 RankCircuits.Cash.Proof.eps
     have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q22 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
     have q23 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q19 q21 q22
     have q24 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast (Scale.T P.s)) RankCircuits.Cash.Proof.eps) _ _ q18 q23
     have q25 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 5 (RankCircuits.Cash.Proof.pre (Nat.cast (Finset.card s)) 1 RankCircuits.Cash.Proof.eps)))
       (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q20))
     have q26 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q4 q16) q24 q25
     have q28 := @RankCircuits.Cash.Proof.sendCmp ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Finset.card s) q2 card
     have q29 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast (Finset.card s)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q30 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast
       (Finset.card s)) 1 RankCircuits.Cash.Proof.eps))
     have q31 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q7) (RankCircuits.Cash.Proof.normNeg _ _ _ q5 q29) q30
     have q32 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q33 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q32
     have q34 := Grains.Proof.lower _ _ _ q33 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q35 := Grains.Proof.lower _ _ _ q34 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q36 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q37 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q38 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q35 q36) (Grains.Proof.head _ _ _ _ q37)
     have q39 := Grains.Proof.pre_pos _ 5 _ q38 Grains.Proof.eps_pos
     have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 5 q6) rfl
     have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q7 _ _ _ 5 q14) rfl
     let q42 := RankCircuits.Cash.Proof.pre q7 6 RankCircuits.Cash.Proof.eps
     have q43 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q7 5 (RankCircuits.Cash.Proof.pre (Nat.cast (Finset.card s)) 1 RankCircuits.Cash.Proof.eps)))
       (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q42)
     have q44 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q41 q40 q43
     have q45 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q31 q28) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q39 rfl) q44
     have q47 := Grains.Proof.step _ _ _ q38 (@Grains.Proof.head q7 _ 1000000 _ (@Grains.Proof.tail _ q7 64 _ q37)) 0 1 _ 1 _ _ (Grains.Proof.nil (Nat.cast (Scale.T P.s))) rfl
     have q48 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q35 q36) (Grains.Proof.head _ _ _ _ q37) 6 0 _ 999994 RankCircuits.Cash.Proof.eps q20 q47 rfl
     have q49 := Grains.Proof.step _ _ _ q35 q36 0 0 _ 63999616 q42 q20 q48 rfl
     have q50 := Grains.Proof.step _ _ _ q34 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2047987712 q42 q20 q49 rfl
     have q51 := Grains.Proof.step _ _ _ q33 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535606784 q42 q20 q50 rfl
     have q52 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q32 0 0 _ 65535606784 q42 q20 q51 rfl
     have q53 := Grains.Proof.repay 1000000 65535606784 13 q42 q20 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q20) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q42)) (Grains.Proof.b_one 1000000 rfl) q52 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q54 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q20) rfl
     have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q42) rfl
     have q57 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q20) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q42)
     have q58 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q55 q56 q57
     have q59 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q53 q54 q58
     have q60 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
     have q61 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q59 q60 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q62 := Grains.Proof.lower _ _ _ q38 (@Grains.Proof.head q7 _ 1000000 _ (@Grains.Proof.tail _ q7 64 _ q37))
     have q63 := Grains.Proof.pre_pos _ 1 _ q62 Grains.Proof.eps_pos
     have q64 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q63 rfl
     have q65 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q20 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
     have q66 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q20) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q42)
     have q67 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q20) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q42))
     have q68 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q65 q66) q67
     have q69 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q61 q64 q68
     have q71 := fun (q1 : (¬Finset.card s * q2 ^ 5 ≤ Scale.T P.s :)) => have q27 := (RankCircuits.Cash.Proof.certify _ _ _ _ q26 (@RankCircuits.Cash.Proof.sendGap ℝ _ ℕ _ _ _ rfl (@RankCircuits.Cash.Proof.negLE ℕ _ _ _ q1)) :);
       have q46 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q27 q45 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
       have q70 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q46 q69 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q20 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q42 _ _ rfl) q22) q22) :); (RankCircuits.Cash.Proof.hfalse q70 :)
     exact Classical.byContradiction q71)) (by
      intro t m
      obtain ⟨q,_,m⟩ := Finset.mem_biUnion.mp m
      exact g q _ m)
  have L {q} (hq : q ∈ s) : Licensed C q :=
    lic q C (fun _ m => h (Finset.mem_biUnion.mpr ⟨q,hq,m⟩))
  let J := s.biUnion adds
  let T := insert (Trade.idle P) (s.biUnion txs)
  have jint : ∀ j ∈ J, Licensed C (.add j) := by
    intro j m
    obtain ⟨q,hq,hj⟩ := Finset.mem_biUnion.mp m
    cases q <;> simp [adds] at hj
    subst j; exact L hq
  have tr : ∀ t ∈ T, Licensed C (.trade t) := by
    intro t m
    rcases Finset.mem_insert.mp m with e|m
    · subst t; exact ⟨SlotList.all_nil,SlotList.all_nil⟩
    obtain ⟨q,hq,ht⟩ := Finset.mem_biUnion.mp m
    cases q <;> simp [txs] at ht
    subst t; exact L hq
  let B : P.Book := {
    toCabinet := C
    joints := J
    nj := (bi_size s adds (n := 1) (by intro q _; cases q <;> simp [adds])).trans (by rwa [mul_one])
    joint := jint _
    trades := T

    nt := by
      have st := bi_size s txs (n := 1) (by intro q _; cases q <;> simp [txs])
      exact (Finset.card_insert_le ..).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 := P.s.M
                                                  have q3 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                  have q4 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q3
                                                  have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                  have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                  have q7 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                  have q8 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                  have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8)
                                                  have q10 := Grains.Proof.pre_pos _ 1 _ q9 Grains.Proof.eps_pos
                                                  let q11 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                  have q12 := @RankCircuits.Cash.Proof.epsL ℝ q11 RankCircuits.Cash.Proof.eps
                                                  have q13 := RankCircuits.Cash.Proof.preB (Nat.cast q2) _ _ _ 1 1 q12
                                                  have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
                                                  have q15 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q14
                                                  have q16 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q11 q2 2) q15
                                                  have q17 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q16 (@RankCircuits.Cash.Proof.normOne ℝ q11) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                  have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 (RankCircuits.Cash.Proof.pre (Nat.cast q2) 2 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q20 := @RankCircuits.Cash.Proof.azl ℝ q11 RankCircuits.Cash.Proof.z
                                                  have q21 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q18 q19 q20
                                                  have q22 := RankCircuits.Cash.Proof.normNeg ((RankCircuits.Cash.Proof.node (Nat.cast (q2 ^ 2)) RankCircuits.Cash.Proof.eps : ℝ) :) _ _ q17 q21
                                                  have q23 := @RankCircuits.Cash.Rules.castNatAdd ℝ q11 (Finset.card (Finset.biUnion s txs)) 1
                                                  have q24 := Eq.trans q23 (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNat ℝ _ 1)
                                                    (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))
                                                  have q25 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (Finset.card
                                                    (Finset.biUnion s txs))) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast q2) 2 RankCircuits.Cash.Proof.eps))
                                                  have q26 := @RankCircuits.Cash.Proof.azl ℝ q11 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (Finset.card
                                                    (Finset.biUnion s txs))) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast q2) 2 RankCircuits.Cash.Proof.eps)))
                                                  have q27 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q18 q25 q26
                                                  have q28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q24 q22 q27
                                                  have q30 := @RankCircuits.Cash.Rules.castNatMul ℝ q11 (Finset.card s) 1
                                                  have q31 := @RankCircuits.Cash.Proof.normAtom ℝ q11 (Nat.cast (Finset.card s))
                                                  have q32 := @RankCircuits.Cash.Proof.epsR ℝ q11 (RankCircuits.Cash.Proof.pre (Nat.cast (Finset.card s)) 1 RankCircuits.Cash.Proof.eps)
                                                  have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
                                                  have q34 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q31 (@RankCircuits.Cash.Proof.normNat ℝ q11 1) q33
                                                  have q35 := @RankCircuits.Cash.Proof.normAtom ℝ q11 (Nat.cast (Finset.card (Finset.biUnion s txs)))
                                                  have q36 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 (RankCircuits.Cash.Proof.pre (Nat.cast (Finset.card (Finset.biUnion s txs))) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q37 := @RankCircuits.Cash.Proof.ajs ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (Finset.card s)) 1 RankCircuits.Cash.Proof.eps))
                                                    (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (Finset.card (Finset.biUnion s txs))) 1 RankCircuits.Cash.Proof.eps))
                                                  have q38 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q30 q34) (RankCircuits.Cash.Proof.normNeg _ _ _ q35 q36) q37
                                                  have q39 := @RankCircuits.Cash.Proof.sendCmp ℝ q11 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Finset.card (Finset.biUnion s txs)) (Finset.card s * 1) st
                                                  have q41 := @RankCircuits.Cash.Proof.sendCmp ℝ q11 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Finset.card s) q2 card
                                                  have q42 := @RankCircuits.Cash.Proof.normAtom ℝ q11 (Nat.cast q2)
                                                  have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 (RankCircuits.Cash.Proof.pre (Nat.cast (Finset.card s)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  let q44 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps
                                                  have q45 := @RankCircuits.Cash.Proof.ajs ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q44) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast
                                                    (Finset.card s)) 1 RankCircuits.Cash.Proof.eps))
                                                  have q46 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q42 (RankCircuits.Cash.Proof.normNeg _ _ _ q31 q43) q45
                                                  have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q44) rfl
                                                  have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q13 rfl
                                                  have q50 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q48 q49 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                  have q52 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8) 0 1 _ 1 _ _ (Grains.Proof.nil (Nat.cast q2)) rfl
                                                  have q53 := Grains.Proof.step _ _ _ q6 q7 0 0 _ 64 RankCircuits.Cash.Proof.eps q44 q52 rfl
                                                  have q54 := Grains.Proof.step _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                    (Scale.grain P.s))))) 0 0 _ 2048 RankCircuits.Cash.Proof.eps q44 q53 rfl
                                                  have q55 := Grains.Proof.step _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                    (Scale.grain P.s)))) 0 0 _ 65536 RankCircuits.Cash.Proof.eps q44 q54 rfl
                                                  have q56 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q3 0 0 _ 65536 RankCircuits.Cash.Proof.eps q44 q55 rfl
                                                  have q57 := Grains.Proof.repay 1000000 65536 13 RankCircuits.Cash.Proof.eps q44 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                    ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q44))
                                                    (Grains.Proof.b_one 1000000 rfl) q56 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                  have q58 := @RankCircuits.Cash.Proof.hpos ℝ q11 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                  have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                    (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q12 rfl
                                                  have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                    (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q11 q44) rfl
                                                  have q61 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                    ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q44)
                                                  have q62 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q59 q60 q61
                                                  have q63 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q57 q58 q62
                                                  have q64 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q10 rfl
                                                  have q65 := @RankCircuits.Cash.Proof.aLeaf ℝ q11 q44 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                    (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                                  have q66 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q44)
                                                  have q67 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q63 q64 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q65 q66)
                                                  have q69 := fun (q1 : (¬Finset.card (Finset.biUnion s txs) + 1 ≤ q2 ^ 2 :)) => have q29 := (RankCircuits.Cash.Proof.certify _ _ _ _ q28 (@RankCircuits.Cash.Proof.sendGap ℝ _ ℕ _ _ _ rfl
                                                    (@RankCircuits.Cash.Proof.negLE ℕ _ _ _ q1)) :); have q40 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q29 (RankCircuits.Cash.Proof.certify _ _ _ _ q38 q39)
                                                    (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q36 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                    have q47 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q40 (RankCircuits.Cash.Proof.certify _ _ _ _ q46 q41) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                    (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q43 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                    have q51 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.ge _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q10 rfl) q47 q50 :);
                                                    have q68 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q51 q67 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q18
                                                    (@RankCircuits.Cash.Proof.cLeaf ℝ _ q44 _ _ rfl) q20) :); (RankCircuits.Cash.Proof.hfalse q68 :)
                                                  exact Classical.byContradiction q69))
    ne := Finset.insert_nonempty ..
    input m := (tr _ m).1
    output m := (tr _ m).2 }
  obtain ⟨p,r,hp,hr,honest⟩ := hs B
  refine ⟨p,r,hp.blanket,hr,fun q m => ?_⟩
  cases q with
  | menu => exact hp.menu (L m)
  | cut => exact hp.cut (L m)
  | trade t =>
    exact honest t (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨_,m,Finset.mem_singleton_self _⟩))
  | add j =>
    have : j ∈ J := Finset.mem_biUnion.mpr ⟨_,m,Finset.mem_singleton_self _⟩
    exact hp.joint this

end OAI.NumberTheory.EllipticRank.Inv.Palette
