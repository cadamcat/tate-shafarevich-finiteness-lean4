-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Quote.Aligned
public import OAI.NumberTheory.EllipticRank.Inv.Game.Play

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

/-- Coupon value using rate-minus-error, before fee. -/
def Wallet.face (w : P.Wallet) (d : Coupon P.C P.roll) (a : Bundle P.W d.src) :=
  (P.s.L * (wr a - we a) - 2 * P.s.L * d.ask P.supply w.q a - d.S) / (1 + P.s.disc)

namespace Book.Sale
variable (j : B.Sale)

theorem small : B.Small j.x.slots :=
  ⟨j.good.1.trans (by (set_option backward.isDefEq.respectTransparency false in
                       let q2 := P.s.M
                       let q3 := q2 ^ 5
                       let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                       let q5 : ℝ := Nat.cast q2
                       have q6 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                       have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q6) rfl
                       have q8 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q5 _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5)) q7
                       have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 2 q6) rfl
                       have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 4 1 q6) rfl
                       have q11 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q8 q9) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q10
                       have q12 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 q2 5) q11
                       have q13 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q12 (@RankCircuits.Cash.Proof.normOne ℝ q4) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                       have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       let q15 := RankCircuits.Cash.Proof.pre q5 5 RankCircuits.Cash.Proof.eps
                       have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q17 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                       have q18 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q14 q16 q17
                       have q19 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q3) RankCircuits.Cash.Proof.eps) _ _ q13 q18
                       have q20 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q19 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                       have q22 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                       have q23 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q22
                       have q24 := Grains.Proof.lower _ _ _ q23 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                       have q25 := Grains.Proof.lower _ _ _ q24 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q26 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q27 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q28 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q25 q26) (Grains.Proof.head _ _ _ _ q27) 1 5 _ 4 _ _ (Grains.Proof.nil q5) rfl
                       let q29 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
                       have q30 := Grains.Proof.step _ _ _ q25 q26 0 0 _ 256 q29 q15 q28 rfl
                       have q31 := Grains.Proof.step _ _ _ q24 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 8192 q29 q15 q30 rfl
                       have q32 := Grains.Proof.step _ _ _ q23 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 262144 q29 q15 q31 rfl
                       have q33 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 262144 q29 q15 q32 rfl
                       have q34 := Grains.Proof.repay 1000000 262144 13 q29 q15 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (RankCircuits.Cash.Proof.leaf
                         ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q29)) (Grains.Proof.b_one 1000000 rfl) q33 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                       have q35 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                       have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q15) rfl
                       have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q29) rfl
                       have q38 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q15) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q29)
                       have q39 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q36 q37 q38
                       have q40 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q34 q35 q39
                       have q41 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                       have q42 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q40 q41 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                       have q43 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q25 q26) (Grains.Proof.head _ _ _ _ q27)
                       have q44 := Grains.Proof.pre_pos _ 5 _ q43 Grains.Proof.eps_pos
                       have q45 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q44 rfl
                       have q46 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q15 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                         (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                       have q47 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q29)
                       have q48 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q29))
                       have q49 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q46 q47) q48
                       have q50 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q42 q45 q49
                       have q52 := fun (q1 : ¬q2 ≤ q3) => have q21 := (@RankCircuits.Cash.Proof.sendGap ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) q3 q2 rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                         have q51 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q20 q21) q50 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                         (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q15 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q29 _ _ rfl) q17) q17) :);
                         (RankCircuits.Cash.Proof.hfalse q51 :)
                       exact Classical.byContradiction q52)),Cabinet.fits_of_lot (B.input j.mem)⟩

theorem small_ask : B.Small (j.x.slots.prod (j.d.noise.slots.map P.C.offer.slot)) := by
  refine ⟨?_,j.small.fits.prod (B.fits_fresh _)⟩
  simp only [_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.port_seed, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Inv.Coupon.slots_saw, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Stamp.l_one, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.l_portfolio, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_copies, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_key, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_fuse, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_aux, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := SlotList.size j.x.l
   let q3 := SlotList.size j.d.noise.l
   let q4 := P.s.M
   let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q6 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
   let q7 : ℝ := Nat.cast q4
   have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q6) rfl
   have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q8
   have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 2 q6) rfl
   have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 4 1 q6) rfl
   have q12 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q9 q10) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q11
   have q13 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q5 q4 5) q12
   have q14 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q13 (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q16 := RankCircuits.Cash.Proof.pre q7 5 RankCircuits.Cash.Proof.eps
   have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q18 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
   have q19 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q15 q17 q18
   have q20 := RankCircuits.Cash.Proof.normNeg ((RankCircuits.Cash.Proof.node (Nat.cast (q4 ^ 5)) RankCircuits.Cash.Proof.eps : ℝ) :) _ _ q14 q19
   have q21 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q5 q2 q3) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q22 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps
   let q23 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q22
   have q24 := @RankCircuits.Cash.Proof.ajs ℝ q5 q23 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   let q25 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q3) 1 RankCircuits.Cash.Proof.eps
   let q26 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q25
   let q27 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q16
   have q28 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q23) (RankCircuits.Cash.Proof.node q26 q27)
   have q29 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q24 (@RankCircuits.Cash.Proof.aj ℝ q5 q26 q27) q28
   have q30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q21 q20 q29
   have q32 := @RankCircuits.Cash.Proof.sendCmp ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q2 q4 (@And.left _ _ (@good P B j))
   have q33 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast q2)
   have q34 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q35 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast q2) q23 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q22) q33 q34
   let q36 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
   let q37 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q36
   have q38 := @RankCircuits.Cash.Proof.ajs ℝ q5 q37 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q22)
   have q39 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q35 q38
   have q41 := @RankCircuits.Cash.Proof.sendCmp ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q3 q4 (noise_le _ (@accept P B j))
   have q42 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast q3)
   have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q44 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast q3) q26 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q25) q42 q43
   have q45 := @RankCircuits.Cash.Proof.ajs ℝ q5 q37 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q25)
   have q46 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q44 q45
   have q47 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q36 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q48 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q36
   have q49 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q47 (@RankCircuits.Cash.Proof.aj ℝ q5 q27 q48)
   let q50 := RankCircuits.Cash.Proof.node q27 q48
   have q51 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q43 q49 (@RankCircuits.Cash.Proof.azl ℝ q5 q50)
   have q52 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q50
   have q54 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q55 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q54
   have q56 := Grains.Proof.lower _ _ _ q55 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q57 := Grains.Proof.lower _ _ _ q56 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q58 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q59 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q60 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q57 q58) (Grains.Proof.head _ _ _ _ q59) 1 5 _ 4 _ _ (Grains.Proof.nil q7) rfl
   have q61 := Grains.Proof.step _ _ _ q57 q58 0 0 _ 256 q36 q16 q60 rfl
   have q62 := Grains.Proof.step _ _ _ q56 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 8192 q36 q16 q61 rfl
   have q63 := Grains.Proof.step _ _ _ q55 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 262144 q36 q16 q62 rfl
   have q64 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 262144 q36 q16 q63 rfl
   let q65 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q16
   have q66 := Grains.Proof.repay 1000000 262144 13 q36 q16 (RankCircuits.Cash.Proof.node q65 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q36))
     (Grains.Proof.b_one 1000000 rfl) q64 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q67 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@RankCircuits.Cash.Proof.epsR ℝ q5 q16) rfl
   have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q36) rfl
   let q70 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q36
   have q71 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q16) q70
   have q72 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q68 q69 q71
   have q73 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q66 q67 q72
   have q74 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q75 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q73 q74 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q76 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q57 q58) (Grains.Proof.head _ _ _ _ q59)
   have q77 := Grains.Proof.pre_pos _ 5 _ q76 Grains.Proof.eps_pos
   have q78 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q77 rfl
   have q79 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q16 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q80 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q79 (@RankCircuits.Cash.Proof.aj ℝ q5 q65 q70)
   have q81 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q65 q70)
   have q82 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q75 q78 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q80 q81)
   have q84 := fun (q1 : (¬q2 + q3 ≤ q4 ^ 5 :)) => have q31 := (RankCircuits.Cash.Proof.certify _ _ _ _ q30 (@RankCircuits.Cash.Proof.sendGap ℝ _ ℕ _ _ _ rfl (@RankCircuits.Cash.Proof.negLE ℕ _ _ _ q1)) :);
     have q40 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q31 (RankCircuits.Cash.Proof.certify _ _ _ _ q39 q32) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q37 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ q23 _ _ _ q34
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.left1 ℝ _ q26 q27 q37 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q27 q37) (@RankCircuits.Cash.Proof.aj ℝ _ q26 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q53 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q40 (RankCircuits.Cash.Proof.certify _ _ _ _ q46 q41) (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q51 q52) :);
     have q83 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q53 q82 (@RankCircuits.Cash.Proof.both ℝ _ _ q50 _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
     (@RankCircuits.Cash.Proof.both ℝ _ q27 q48 q65 q70 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q16 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q36 _ _ rfl) q18) q18) :); (RankCircuits.Cash.Proof.hfalse q83 :)
   exact Classical.byContradiction q84)

end Book.Sale

namespace Seal

/-- Face value at reference input. -/
def sale (s : Seal W B) (x : State W) (j : B.Sale) :=
  x.w.face j.d (s.mask.portfolio j.x)

/-- Total reference sale value at state x. -/
def proceeds (s : Seal W B) (r : B.Play) (x : State W) := r.sale.total (s.sale x)

variable {s : Seal W B} {p : P.Table} {x y : State W}

theorem Near.we_small (n : s.Near x) {α} (a : Bundle P.C.tokens α) (h : B.Small a.slots) :
    we (s.mask.portfolio a) ≤ 1 / (P.s.T : ℝ)^400 :=
  (n.ready.total_err h.fits).trans (by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 : ℝ := Nat.cast (SlotList.size (Bundle.slots a))
                                        let q3 : ℝ := Nat.cast (Scale.T P.s)
                                        let q4 := q3 ^ 500
                                        let q5 := q3 ^ 400
                                        have q6 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                        have q7 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q6
                                        have q8 := Grains.Proof.lower _ _ _ q7 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                        have q9 := Grains.Proof.lower _ _ _ q8 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                        have q10 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                        have q11 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                        have q12 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q9 q10) (Grains.Proof.head _ _ _ _ q11)
                                        have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ q3 1000000 _ (@Grains.Proof.tail _ _ 64 _ q11))
                                        have q14 := Grains.Proof.pre_pos _ 400 _ q13 Grains.Proof.eps_pos
                                        let q15 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                        let q16 := RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps
                                        have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q16) (@Eq.refl Bool true)
                                        have q18 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q15) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q4⁻¹)) q17
                                        have q19 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q15 1 q4) q18
                                        have q20 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q16)
                                        have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 (@Eq.refl Bool true)
                                        have q22 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q2) q19 q21
                                        let q23 := RankCircuits.Cash.Proof.pre q5⁻¹ 1 RankCircuits.Cash.Proof.eps
                                        have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q23) (@Eq.refl Bool true)
                                        have q25 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q15) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q5⁻¹)) q24
                                        have q26 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q15 1 q5) q25
                                        have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q28 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q5) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q23) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q23) q26 q27
                                        have q29 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q22 q28 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                        have q31 := Grains.Proof.pre_pos _ 500 _ q13 Grains.Proof.eps_pos
                                        have q32 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q23 RankCircuits.Cash.Proof.eps q23 500 (@RankCircuits.Cash.Proof.epsR ℝ q15 q23)
                                        have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q32 (@Eq.refl Bool true)
                                        let q34 := RankCircuits.Cash.Proof.pre q2 1 q16
                                        have q35 := RankCircuits.Cash.Proof.preR q3 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q15 q34)
                                        have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 (@Eq.refl Bool true)
                                        let q37 := RankCircuits.Cash.Proof.pre q3 500 q34
                                        have q38 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 500 q23)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q37)
                                        have q39 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q33 q36 q38
                                        have q41 := @RankCircuits.Cash.Proof.epsL ℝ q15 RankCircuits.Cash.Proof.eps
                                        have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q41) rfl
                                        have q43 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q42
                                        have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q41) rfl
                                        have q45 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q43 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) q44
                                        have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 3 q41) rfl
                                        have q47 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q45 q46
                                        have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 1 q41) rfl
                                        have q49 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q47 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) q48
                                        have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 7 7 q41) rfl
                                        have q51 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q49 q50
                                        have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 14 1 q41) rfl
                                        have q53 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q51 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) q52
                                        have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 15 15 q41) rfl
                                        have q55 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q53 q54
                                        have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 30 1 q41) rfl
                                        have q57 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q55 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) q56
                                        have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 31 31 q41) rfl
                                        have q59 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q57 q58
                                        have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 62 62 q41) rfl
                                        have q61 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q59 q60
                                        have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 124 1 q41) rfl
                                        have q63 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q61 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) q62
                                        have q64 := RankCircuits.Cash.Proof.preB q3 _ _ _ 125 125 q41
                                        have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
                                        have q66 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q63 q65
                                        have q67 := RankCircuits.Cash.Proof.preB q3 _ _ _ 250 250 q41
                                        have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
                                        have q69 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q66 q68
                                        have q70 := RankCircuits.Cash.Proof.preL q3 _ _ _ 500 (@RankCircuits.Cash.Proof.epsL ℝ q15 q16)
                                        have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
                                        have q72 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 500 q16)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                        have q73 := Grains.Proof.invert _ _ _ _ _ q69 (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q4⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q31 rfl) q71 q72
                                        have q74 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q16 RankCircuits.Cash.Proof.eps q16 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q16)
                                        let q75 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                        have q76 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q16 q75 q34 500 q74
                                        have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q76 (@Eq.refl Bool true)
                                        have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q75) (@Eq.refl Bool true)
                                        have q79 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q75) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q37)
                                        have q80 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q78 q77 q79
                                        have q82 := RankCircuits.Cash.Proof.preB q3 _ _ _ 500 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q23)
                                        have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q82 rfl
                                        have q84 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q75 RankCircuits.Cash.Proof.eps q75 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q75)
                                        have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 (@Eq.refl Bool true)
                                        let q86 := RankCircuits.Cash.Proof.pre q3 900 q23
                                        let q87 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 400 q75)
                                        have q88 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q86) q87
                                        have q89 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q83 q85 q88
                                        have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 12 12 q41) rfl
                                        have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 6 q41) rfl
                                        have q93 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q47 q92
                                        have q94 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q93 q91
                                        have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 24 1 q41) rfl
                                        have q96 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q94 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) q95
                                        have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 25 25 q41) rfl
                                        have q98 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q96 q97
                                        have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 50 50 q41) rfl
                                        have q100 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q98 q99
                                        have q101 := RankCircuits.Cash.Proof.preB q3 _ _ _ 100 100 q41
                                        have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q101 rfl
                                        have q103 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q100 q102
                                        have q104 := RankCircuits.Cash.Proof.preB q3 _ _ _ 200 200 q41
                                        have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 rfl
                                        have q106 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q103 q105
                                        have q107 := RankCircuits.Cash.Proof.preL q3 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q15 q23)
                                        have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q107 rfl
                                        have q109 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 400 q23)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                        have q110 := Grains.Proof.invert _ _ _ _ _ q106 (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q5⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q14 rfl) q108 q109
                                        have q111 := @RankCircuits.Cash.Proof.epsL ℝ q15 (RankCircuits.Cash.Proof.pre q3 500 RankCircuits.Cash.Proof.eps)
                                        have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q111 rfl
                                        have q113 := RankCircuits.Cash.Proof.preB q3 _ _ _ 400 500 (@RankCircuits.Cash.Proof.epsR ℝ q15 q23)
                                        have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 rfl
                                        let q115 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 500 RankCircuits.Cash.Proof.eps)
                                        have q116 := @RankCircuits.Cash.Proof.aj ℝ q15 q115 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q86)
                                        have q117 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q112 q114 q116
                                        have q119 := RankCircuits.Cash.Proof.preB q3 _ _ _ 400 100 q41
                                        have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q119 rfl
                                        have q121 := RankCircuits.Cash.Proof.preL q3 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q15 q75)
                                        have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q121 rfl
                                        have q123 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q120 q122 (@RankCircuits.Cash.Proof.aj ℝ q15 q115 q87)
                                        have q125 := @RankCircuits.Cash.Rules.castNatPow ℝ q15 P.s.M 5
                                        let q126 : ℝ := Nat.cast P.s.M
                                        have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q126 _ _ _ 2 2 q41) rfl
                                        have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q126 _ _ _ 1 1 q41) rfl
                                        have q129 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q126 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q126)) q128
                                        have q130 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q129 q127
                                        have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q126 _ _ _ 4 1 q41) rfl
                                        have q132 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q130 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q126) q131
                                        have q133 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q134 := @RankCircuits.Cash.Proof.normNeg ℝ _ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q75) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q75) (@RankCircuits.Cash.Proof.normAtom ℝ q15 q2) q133
                                        let q135 := RankCircuits.Cash.Proof.pre q126 5 RankCircuits.Cash.Proof.eps
                                        have q136 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q135) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q75)
                                        have q137 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q125 q132) q134 q136
                                        have q138 := @RankCircuits.Cash.Proof.sendCmp ℝ q15 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size (Bundle.slots a)) (P.s.M ^ 5 :) (Cabinet.Small.size h)
                                        have q139 := RankCircuits.Cash.Proof.certify _ _ _ _ q137 q138
                                        have q141 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head q126 q3 1000000 _ (@Grains.Proof.tail _ q126 64 _ q11)) 0 100 _ 100 _ _ (Grains.Proof.nil q3) rfl
                                        let q142 := RankCircuits.Cash.Proof.pre q3 100 RankCircuits.Cash.Proof.eps
                                        have q143 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q9 q10) (Grains.Proof.head _ _ _ _ q11) 5 0 _ 99999995 RankCircuits.Cash.Proof.eps q142 q141 rfl
                                        have q144 := Grains.Proof.step _ _ _ q9 q10 0 0 _ 6399999680 q135 q142 q143 rfl
                                        have q145 := Grains.Proof.step _ _ _ q8 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                          (Scale.grain P.s))))) 0 0 _ 204799989760 q135 q142 q144 rfl
                                        have q146 := Grains.Proof.step _ _ _ q7 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 6553599672320 q135 q142 q145 rfl
                                        have q147 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q6 0 0 _ 6553599672320 q135 q142 q146 rfl
                                        let q148 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q142
                                        have q149 := Grains.Proof.repay 1000000 6553599672320 13 q135 q142 (RankCircuits.Cash.Proof.node q148 (RankCircuits.Cash.Proof.leaf
                                          ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q135)) (Grains.Proof.b_one 1000000 rfl) q147 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                        have q150 := @RankCircuits.Cash.Proof.hpos ℝ q15 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                        have q151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                          (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q142) rfl
                                        have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                          (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q135) rfl
                                        let q153 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q135
                                        have q154 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q142) q153
                                        have q155 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q151 q152 q154
                                        have q156 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q149 q150 q155
                                        have q157 := Grains.Proof.pre_pos _ 100 _ q13 Grains.Proof.eps_pos
                                        have q158 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q157 rfl
                                        have q159 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 q142 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                          (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                        have q160 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q159 (@RankCircuits.Cash.Proof.aj ℝ q15 q148 q153)
                                        have q161 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q156 q158 q160
                                        have q163 := fun (q1 : ¬q2 * (1 / q4) ≤ 1 / q5) => have q30 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q29 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                          have q40 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q30 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q31 rfl) q39 :); have q81 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q40
                                          (RankCircuits.Cash.Proof.heqMul _ _ _ q73 q80) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q37 _ _
                                          (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q90 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q81
                                          (Grains.Proof.pos (⟨1, 0, 0⟩) _ q14 rfl) q89 :); have q118 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q90 (RankCircuits.Cash.Proof.heqMul _ _ _ q110 q117)
                                          (@RankCircuits.Cash.Proof.left0 ℝ _ _ q87 _ q115 _ (@RankCircuits.Cash.Proof.right1 ℝ _ q115 _ _ _ q115 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q86 _ _ (@Eq.refl Bool true))
                                          (@RankCircuits.Cash.Proof.azr ℝ _ q115)) (@RankCircuits.Cash.Proof.aj ℝ _ q115 q87)) :); have q124 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
                                          (⟨1, 0, 0⟩) _ q14 rfl) q118 q123 :); have q140 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q124 q139 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q133
                                          (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                          have q162 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q140 q161 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q148 q153 _ _ _
                                          (@RankCircuits.Cash.Proof.cLeaf ℝ _ q142 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q135 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                                          (RankCircuits.Cash.Proof.hfalse q162 :)
                                        exact Classical.byContradiction q163))

theorem Aligned.sale (e : s.Aligned x p) (n : s.Near x) (j : B.Sale) :
    j.trade.payoff p ≤ s.sale x j + 1 / (P.s.T : ℝ)^300 := by
  unfold Seal.sale Wallet.face
  change (P.s.L * j.x.l.total p.rkey -
    2 * P.s.L * j.d.ask P.C.offer p j.x - j.d.S) / (1+P.s.disc) ≤ _
  rw [e.ask _ _ j.small_ask]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := P.s.L
   let q3 := SlotList.total j.x.l (Db.rkey p)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 := Mask.portfolio s.mask j.x
   let q6 := Coupon.ask j.d (supply P) x.w.q q5
   let q7 := 2 * q2 * q6
   let q8 := j.d.S
   let q9 := 1 + Scale.disc P.s
   let q10 := wr q5
   let q11 := we q5
   let q12 : ℝ := Nat.cast (Scale.T P.s)
   let q13 := q12 ^ 300
   have q14 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q15 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q14
   have q16 := Grains.Proof.lower _ _ _ q15 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q17 := Grains.Proof.lower _ _ _ q16 (@Grains.Proof.head _ q2 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q18 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ q2 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q19 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ q2 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q20 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q17 q18) (Grains.Proof.head _ _ _ _ q19)
   have q21 := Grains.Proof.lower _ _ _ q20 (@Grains.Proof.head _ q12 1000000 _ (@Grains.Proof.tail _ _ 64 _ q19))
   have q22 := Grains.Proof.pre_pos _ 400 _ q21 Grains.Proof.eps_pos
   have q23 := Grains.Proof.pre_pos _ 300 _ q21 Grains.Proof.eps_pos
   let q24 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q25 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   have q26 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q24 q25)
   have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 (@Eq.refl Bool true)
   have q28 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q24 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q24 q3) q27
   let q29 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q24 q29) rfl
   have q31 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q24 2) (@RankCircuits.Cash.Proof.normAtom ℝ q24 q2) q30
   let q32 := RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps
   have q33 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q24 q32)
   have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q33 (@Eq.refl Bool true)
   have q35 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q31 (@RankCircuits.Cash.Proof.normAtom ℝ q24 q6) q34
   let q36 := RankCircuits.Cash.Proof.pre q2 1 q32
   have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q24 q36 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q38 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q28 (RankCircuits.Cash.Proof.normNeg _ _ _ q35 q37) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   let q39 := RankCircuits.Cash.Proof.pre q8 1 RankCircuits.Cash.Proof.eps
   have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q24 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q41 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q24 q8) q40
   let q42 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q25)
   have q43 := @RankCircuits.Cash.Proof.ajs ℝ q24 q42 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
   have q44 := @RankCircuits.Cash.Proof.aj ℝ q24 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q36) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q39) q42)
   have q45 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q38 q41 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q43 q44)
   let q46 := q9⁻¹
   let q47 := RankCircuits.Cash.Proof.pre q46 1 RankCircuits.Cash.Proof.eps
   have q48 := RankCircuits.Cash.Proof.preL q6 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q24 q47)
   have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q48) (@Eq.refl Bool true)
   have q50 := @RankCircuits.Cash.Proof.preR ℝ _ q46 q25 RankCircuits.Cash.Proof.eps q25 1 (@RankCircuits.Cash.Proof.epsR ℝ q24 q25)
   let q51 := RankCircuits.Cash.Proof.pre q46 1 q25
   have q52 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q25 q47 q51 1 q50
   have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 (@Eq.refl Bool true)
   have q54 := RankCircuits.Cash.Proof.preL q8 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q24 q47)
   have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q54 (@Eq.refl Bool true)
   let q56 := RankCircuits.Cash.Proof.pre q8 1 q47
   let q57 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q56
   let q58 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q51)
   have q59 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q55 q53 (@RankCircuits.Cash.Proof.ajs ℝ q24 q57 q58)
   have q60 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q49 q59 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q61 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q45 (@RankCircuits.Cash.Proof.normAtom ℝ q24 q46) q60
   have q62 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q9) q61
   let q63 := RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps
   have q64 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q24 q63)
   have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 (@Eq.refl Bool true)
   let q66 := RankCircuits.Cash.Proof.pre q11 1 RankCircuits.Cash.Proof.eps
   have q67 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q24 q66)
   have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q67 (@Eq.refl Bool true)
   have q69 := @RankCircuits.Cash.Proof.aj ℝ q24 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q63)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q66))
   have q70 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q65 q68 q69
   have q71 := @RankCircuits.Cash.Proof.cLeaf ℝ q24 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q72 := @RankCircuits.Cash.Proof.normNeg ℝ _ q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q66) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q66) (@RankCircuits.Cash.Proof.normAtom ℝ q24 q11) q71
   let q73 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q63
   have q74 := @RankCircuits.Cash.Proof.aj ℝ q24 q73 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q66)
   have q75 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q24 q10) q72 q74
   have q76 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q24 q2) q75 q70
   have q77 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q76 (RankCircuits.Cash.Proof.normNeg _ _ _ q35 q37) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q78 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q77 q41 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q79 := RankCircuits.Cash.Proof.preL q10 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q24 q47)
   let q80 := RankCircuits.Cash.Proof.pre q10 1 q47
   have q81 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q63 q47 q80 1 q79
   have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 (@Eq.refl Bool true)
   let q83 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q6 1 q47)
   let q84 := RankCircuits.Cash.Proof.pre q2 1 q80
   have q85 := @RankCircuits.Cash.Proof.ajs ℝ q24 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q83) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q84)
   have q86 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q49 q82 q85
   have q87 := RankCircuits.Cash.Proof.preL q11 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q24 q47)
   let q88 := RankCircuits.Cash.Proof.pre q11 1 q47
   have q89 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q66 q47 q88 1 q87
   have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q89 (@Eq.refl Bool true)
   let q91 := RankCircuits.Cash.Proof.pre q2 1 q88
   have q92 := @RankCircuits.Cash.Proof.aj ℝ q24 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q91) q57
   have q93 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q90 q55 q92
   have q94 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q86 q93 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q95 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q78 (@RankCircuits.Cash.Proof.normAtom ℝ q24 q46) q94
   have q96 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q9) q95
   let q97 := RankCircuits.Cash.Proof.pre q13⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q24 q97) (@Eq.refl Bool true)
   have q99 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q24) (@RankCircuits.Cash.Proof.normAtom ℝ q24 (q13⁻¹)) q98
   have q100 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q24 1 q13) q99
   have q101 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q96 q100 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q102 := @RankCircuits.Cash.Proof.azl ℝ q24 RankCircuits.Cash.Proof.z
   have q103 := @RankCircuits.Cash.Proof.cLeaf ℝ q24 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q104 := @RankCircuits.Cash.Proof.cLeaf ℝ q24 q97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q105 := @RankCircuits.Cash.Proof.cLeaf ℝ q24 q83 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q106 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q97
   have q107 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q97) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q83) q106 (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ q83) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q104 q105 q102
   have q108 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q103 q107 q102
   have q109 := @RankCircuits.Cash.Proof.cLeaf ℝ q24 q91 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q110 := @RankCircuits.Cash.Proof.cLeaf ℝ q24 q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q111 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q91
   have q112 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q91) q57 q111 (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ q56) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q109 q110 q102
   have q113 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q108 q112 q102
   have q114 := @RankCircuits.Cash.Proof.right1 ℝ _ q106 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q83) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q83) RankCircuits.Cash.Proof.z q106 q105 (@RankCircuits.Cash.Proof.azr ℝ q24 q106)
   let q115 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q84
   have q116 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q114 (@RankCircuits.Cash.Proof.aj ℝ q24 q115 q106)
   have q117 := @RankCircuits.Cash.Proof.left1 ℝ _ q58 q57 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q56) RankCircuits.Cash.Proof.z q58 q110 (@RankCircuits.Cash.Proof.azr ℝ q24 q58)
   have q118 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q117 (@RankCircuits.Cash.Proof.aj ℝ q24 q111 q58)
   have q119 := @RankCircuits.Cash.Proof.aj ℝ q24 (RankCircuits.Cash.Proof.node q115 q106) (RankCircuits.Cash.Proof.node q111 q58)
   have q120 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q116 q118 q119
   have q121 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q62 (RankCircuits.Cash.Proof.normNeg _ _ _ q101 q113) q120
   have q123 := @RankCircuits.Cash.Proof.preR ℝ _ q12 q80 RankCircuits.Cash.Proof.eps q80 300 (@RankCircuits.Cash.Proof.epsR ℝ q24 q80)
   have q124 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q80 (RankCircuits.Cash.Proof.pre q12 300 RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.pre q12 300 q80) 1 q123
   have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q124 (@Eq.refl Bool true)
   have q126 := @RankCircuits.Cash.Proof.preR ℝ _ q12 q97 RankCircuits.Cash.Proof.eps q97 300 (@RankCircuits.Cash.Proof.epsR ℝ q24 q97)
   have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q126 (@Eq.refl Bool true)
   let q128 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q12 300 q80)
   let q129 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q128
   let q130 := RankCircuits.Cash.Proof.pre q12 300 q97
   have q131 := @RankCircuits.Cash.Proof.aj ℝ q24 q129 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q130)
   have q132 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q125 q127 q131
   have q133 := @RankCircuits.Cash.Proof.preR ℝ _ q12 q88 RankCircuits.Cash.Proof.eps q88 300 (@RankCircuits.Cash.Proof.epsR ℝ q24 q88)
   have q134 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q88 (RankCircuits.Cash.Proof.pre q12 300 RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.pre q12 300 q88) 1 q133
   have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q134 (@Eq.refl Bool true)
   have q136 := @RankCircuits.Cash.Proof.preR ℝ _ q12 q51 RankCircuits.Cash.Proof.eps q51 300 (@RankCircuits.Cash.Proof.epsR ℝ q24 q51)
   have q137 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q51 (RankCircuits.Cash.Proof.pre q12 300 RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.pre q12 300 q51) 1 q136
   have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q137 (@Eq.refl Bool true)
   have q139 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q135 q138 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q140 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q132 q139 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q142 := @RankCircuits.Cash.Proof.epsL ℝ q24 RankCircuits.Cash.Proof.eps
   have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 1 1 q142) rfl
   have q144 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q12 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q12)) q143
   have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 2 2 q142) rfl
   have q146 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q144 q145
   have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 4 4 q142) rfl
   have q148 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q146 q147
   have q149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 8 1 q142) rfl
   have q150 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q148 (@RankCircuits.Cash.Proof.normAtom ℝ q24 q12) q149
   have q151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 9 9 q142) rfl
   have q152 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q150 q151
   have q153 := RankCircuits.Cash.Proof.preB q12 _ _ _ 18 18 q142
   have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q153 rfl
   have q155 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q152 q154
   have q156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 36 1 q142) rfl
   have q157 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q155 (@RankCircuits.Cash.Proof.normAtom ℝ q24 q12) q156
   have q158 := RankCircuits.Cash.Proof.preB q12 _ _ _ 37 37 q142
   have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q158 rfl
   have q160 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q157 q159
   have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 74 1 q142) rfl
   have q162 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q160 (@RankCircuits.Cash.Proof.normAtom ℝ q24 q12) q161
   have q163 := RankCircuits.Cash.Proof.preB q12 _ _ _ 75 75 q142
   have q164 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q163 rfl
   have q165 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q162 q164
   have q166 := RankCircuits.Cash.Proof.preB q12 _ _ _ 150 150 q142
   have q167 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q166 rfl
   have q168 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q165 q167
   have q169 := RankCircuits.Cash.Proof.preL q12 _ _ _ 300 (@RankCircuits.Cash.Proof.epsL ℝ q24 q97)
   have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q169 rfl
   let q171 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q130
   have q172 := @RankCircuits.Cash.Proof.ajs ℝ q24 q171 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q173 := Grains.Proof.invert _ _ _ _ _ q168 (@RankCircuits.Cash.Proof.normAtom ℝ q24 (q13⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q23 rfl) q170 q172
   have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q142 rfl
   have q175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q24 q130) (@Eq.refl Bool true)
   have q176 := @RankCircuits.Cash.Proof.aj ℝ q24 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q171
   have q177 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q171 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q171 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q171) q174 q175 q176
   have q178 := @RankCircuits.Cash.Proof.aj ℝ q24 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q129
   have q179 := @RankCircuits.Cash.Proof.cLeaf ℝ q24 q130 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q180 := @RankCircuits.Cash.Proof.left1 ℝ _ q129 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q130) q171 RankCircuits.Cash.Proof.z q129 q179 (@RankCircuits.Cash.Proof.azr ℝ q24 q129)
   have q181 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q180 q178
   let q182 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q12 300 q88)
   let q183 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q182
   let q184 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q12 300 q51)
   let q185 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q184
   have q186 := @RankCircuits.Cash.Proof.aj ℝ q24 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q129) (RankCircuits.Cash.Proof.node q183 q185)
   have q187 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q181 q186
   let q190 : ℝ := Nat.cast P.s.l
   let q191 := q190⁻¹
   let q192 := RankCircuits.Cash.Proof.pre q191 1 RankCircuits.Cash.Proof.eps
   let q193 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q192
   have q194 := Grains.Proof.pre_pos _ 1 _ q16 Grains.Proof.eps_pos
   let q195 := RankCircuits.Cash.Proof.pre q190 1 RankCircuits.Cash.Proof.eps
   have q196 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q24 q195) rfl
   have q197 := RankCircuits.Cash.Proof.preR q190 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q24 q192)
   have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q197 rfl
   let q199 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q195
   let q200 := RankCircuits.Cash.Proof.pre q190 1 q192
   let q201 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q200
   have q202 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q196 q198 (@RankCircuits.Cash.Proof.ajs ℝ q24 q199 q201)
   have q204 := RankCircuits.Cash.Proof.preL q190 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q24 q192)
   have q205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q204 rfl
   let q206 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q200
   have q207 := @RankCircuits.Cash.Proof.ajs ℝ q24 q206 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q208 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q24 q190) (@RankCircuits.Cash.Proof.normAtom ℝ q24 q191) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q194 rfl) q205 q207
   have q209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q24 q200) (@Eq.refl Bool true)
   have q210 := @RankCircuits.Cash.Proof.aj ℝ q24 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q206
   have q211 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q206 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q206 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q206) q174 q209 q210
   have q213 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q214 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q213 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q194 rfl) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q215 := @RankCircuits.Cash.Proof.cLeaf ℝ q24 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q216 := @RankCircuits.Cash.Proof.cLeaf ℝ q24 q195 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q217 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q215 q216 q102
   have q219 := fun (q189 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q193)) =>
     have q203 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q189 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q194 rfl) q202 :); have q212 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q203
     (RankCircuits.Cash.Proof.heqMul _ _ _ q208 q211) (@RankCircuits.Cash.Proof.left0 ℝ _ q201 q199 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ q206 q201 _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q200 _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q199)) :); have q218 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q212 q214 q217 :);
     (RankCircuits.Cash.Proof.hfalse q218 :)
   have q220 := @RankCircuits.Cash.Proof.cLeaf ℝ q24 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q221 := @RankCircuits.Cash.Proof.cLeaf ℝ q24 q192 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q222 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q220 q221 q102
   have q223 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q24 q128) (@Eq.refl Bool true)
   have q224 := @RankCircuits.Cash.Proof.preR ℝ _ q191 q47 RankCircuits.Cash.Proof.eps q47 1 (@RankCircuits.Cash.Proof.epsR ℝ q24 q47)
   let q225 := RankCircuits.Cash.Proof.pre q191 1 q47
   have q226 := @RankCircuits.Cash.Proof.preL ℝ _ q10 q47 q192 q225 1 q224
   have q227 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (RankCircuits.Cash.Proof.preL q12 _ _ _ 300 q226)
   have q228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q227 rfl
   let q229 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q12 300 (RankCircuits.Cash.Proof.pre q10 1 q225))
   let q230 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q229
   have q231 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q223 q228 (@RankCircuits.Cash.Proof.ajs ℝ q24 q129 q230)
   have q232 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q24 q192) rfl
   have q233 := @RankCircuits.Cash.Proof.aj ℝ q24 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q193
   have q234 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q174 q232 q233
   have q235 := @RankCircuits.Cash.Proof.aj ℝ q24 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q230
   have q236 := @RankCircuits.Cash.Proof.aj ℝ q24 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q230) (RankCircuits.Cash.Proof.node q129 q193)
   have q237 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q235 (@RankCircuits.Cash.Proof.ajs ℝ q24 q193 q129) q236
   have q238 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q234 q231 q237
   have q239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q24 q182) (@Eq.refl Bool true)
   have q240 := @RankCircuits.Cash.Proof.preL ℝ _ q12 q88 q192 (RankCircuits.Cash.Proof.pre q11 1 q225) 300 (RankCircuits.Cash.Proof.preL q11 _ _ _ 1 q224)
   have q241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q240) (@Eq.refl Bool true)
   let q242 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q12 300 (RankCircuits.Cash.Proof.pre q11 1 q225))
   have q243 := @RankCircuits.Cash.Proof.aj ℝ q24 q183 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q242)
   have q244 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q239 q241 q243
   have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q24 q184) (@Eq.refl Bool true)
   have q246 := RankCircuits.Cash.Proof.preR q191 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q24 q51)
   have q247 := @RankCircuits.Cash.Proof.preL ℝ _ q12 q51 q192 (RankCircuits.Cash.Proof.pre q191 1 q51) 300 q246
   have q248 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q247) (@Eq.refl Bool true)
   let q249 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q12 300 (RankCircuits.Cash.Proof.pre q191 1 q51))
   have q250 := @RankCircuits.Cash.Proof.ajs ℝ q24 q185 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q249)
   have q251 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q245 q248 q250
   have q252 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q244 q251 (@RankCircuits.Cash.Proof.both ℝ _ q183 _ _ q185 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q183 _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q185)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q253 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q238 q252 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q255 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q24) (@RankCircuits.Cash.Proof.normAtom ℝ q24 q191) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q256 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q24 q47) rfl
   have q257 := RankCircuits.Cash.Proof.preL q191 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q24 q47)
   have q258 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q257 (@Eq.refl Bool true)
   let q259 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47
   let q260 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q225
   have q261 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q256 q258 (@RankCircuits.Cash.Proof.aj ℝ q24 q259 q260)
   have q262 := @RankCircuits.Cash.Proof.ajs ℝ q24 q259 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q263 := @RankCircuits.Cash.Proof.aj ℝ q24 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q259) q260
   have q264 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q262 q263
   have q265 := Grains.Proof.invert _ _ _ _ _ q255 (@RankCircuits.Cash.Proof.normAtom ℝ q24 q46) (Grains.Proof.of_neg_false _ _ q222 q219) q261 q264
   have q266 := RankCircuits.Cash.Proof.preR q10 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q24 q47)
   have q267 := @RankCircuits.Cash.Proof.preR ℝ _ q12 q47 q63 q80 300 q266
   have q268 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q47 (RankCircuits.Cash.Proof.pre q12 300 q63) (RankCircuits.Cash.Proof.pre q12 300 q80) 1 q267
   have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q268 (@Eq.refl Bool true)
   let q270 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q12 300 q63)
   have q271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q24 q270) (@Eq.refl Bool true)
   let q272 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q270
   have q273 := @RankCircuits.Cash.Proof.ajs ℝ q24 q272 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q128)
   have q274 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q271 q269 q273
   have q275 := @RankCircuits.Cash.Proof.preR ℝ _ q10 q225 RankCircuits.Cash.Proof.eps q225 1 (@RankCircuits.Cash.Proof.epsR ℝ q24 q225)
   have q276 := @RankCircuits.Cash.Proof.preR ℝ _ q12 q225 q63 (RankCircuits.Cash.Proof.pre q10 1 q225) 300 q275
   have q277 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q276) rfl
   have q278 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q274 q277 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q279 := RankCircuits.Cash.Proof.preR q11 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q24 q47)
   have q280 := @RankCircuits.Cash.Proof.preR ℝ _ q12 q47 q66 q88 300 q279
   have q281 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q47 (RankCircuits.Cash.Proof.pre q12 300 q66) (RankCircuits.Cash.Proof.pre q12 300 q88) 1 q280
   have q282 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q281 (@Eq.refl Bool true)
   let q283 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q12 300 q66)
   have q284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q24 q283) (@Eq.refl Bool true)
   let q285 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q283
   have q286 := @RankCircuits.Cash.Proof.ajs ℝ q24 q285 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q182)
   have q287 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q284 q282 q286
   have q288 := RankCircuits.Cash.Proof.preL q46 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q24 q25)
   have q289 := @RankCircuits.Cash.Proof.preR ℝ _ q12 q47 q25 q51 300 q288
   have q290 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q47 (RankCircuits.Cash.Proof.pre q12 300 q25) (RankCircuits.Cash.Proof.pre q12 300 q51) 1 q289
   have q291 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q290 (@Eq.refl Bool true)
   let q292 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q12 300 q25)
   have q293 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q24 q292) (@Eq.refl Bool true)
   let q294 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q292
   have q295 := @RankCircuits.Cash.Proof.ajs ℝ q24 q294 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q184)
   have q296 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q293 q291 q295
   have q297 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q287 q296 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q298 := RankCircuits.Cash.Proof.preR q11 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q24 q225)
   have q299 := @RankCircuits.Cash.Proof.preR ℝ _ q12 q225 q66 (RankCircuits.Cash.Proof.pre q11 1 q225) 300 q298
   have q300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q299) (@Eq.refl Bool true)
   have q301 := @RankCircuits.Cash.Proof.preR ℝ _ q12 q225 q25 (RankCircuits.Cash.Proof.pre q191 1 q51) 300 (RankCircuits.Cash.Proof.preL q191 _ _ _ 1 q288)
   have q302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q301) (@Eq.refl Bool true)
   have q303 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q300 q302 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q304 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q297 q303 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ q285 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q285)) (@RankCircuits.Cash.Proof.left1 ℝ _ _ q294 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q294 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q305 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q278 q304 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q306 := @RankCircuits.Cash.Proof.cLeaf ℝ q24 q249 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q307 := @RankCircuits.Cash.Proof.cLeaf ℝ q24 q182 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q308 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q249) q183 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q249) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q182) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q306 q307 q102
   have q309 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q308 (@RankCircuits.Cash.Proof.azl ℝ q24 q285)
   have q310 := @RankCircuits.Cash.Proof.cLeaf ℝ q24 q184 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q311 := @RankCircuits.Cash.Proof.cLeaf ℝ q24 q242 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q312 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q242) q294 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q242) RankCircuits.Cash.Proof.z q294 q311 (@RankCircuits.Cash.Proof.azl ℝ q24 q294)
   have q313 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q310 q312 (@RankCircuits.Cash.Proof.azl ℝ q24 q294)
   have q314 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q309 q313 (@RankCircuits.Cash.Proof.aj ℝ q24 q285 q294)
   have q315 := @RankCircuits.Cash.Proof.cLeaf ℝ q24 q229 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q316 := @RankCircuits.Cash.Proof.azr ℝ q24 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q317 := @RankCircuits.Cash.Proof.left1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q230 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q229) RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q315 q316
   have q318 := @RankCircuits.Cash.Proof.cLeaf ℝ q24 q128 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q319 := RankCircuits.Cash.Proof.node q272 q193
   have q320 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q318 (@RankCircuits.Cash.Proof.ajs ℝ q24 q193 q272) (@RankCircuits.Cash.Proof.azl ℝ q24 q319)
   have q321 := @RankCircuits.Cash.Proof.aj ℝ q24 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q319
   have q322 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q317 q320 q321
   have q323 := @RankCircuits.Cash.Proof.aj ℝ q24 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q319) (RankCircuits.Cash.Proof.node q285 q294)
   have q324 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q322 q314 q323
   have q326 := @RankCircuits.Cash.Proof.preR ℝ _ q190 q270 RankCircuits.Cash.Proof.eps q270 1 (@RankCircuits.Cash.Proof.epsR ℝ q24 q270)
   have q327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q326 (@Eq.refl Bool true)
   let q328 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q190 1 q270)
   have q329 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q327 q198 (@RankCircuits.Cash.Proof.ajs ℝ q24 q328 q201)
   have q330 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q196 q329 (@RankCircuits.Cash.Proof.ajs ℝ _ q199 _)
   have q331 := @RankCircuits.Cash.Proof.preR ℝ _ q190 q283 RankCircuits.Cash.Proof.eps q283 1 (@RankCircuits.Cash.Proof.epsR ℝ q24 q283)
   have q332 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q331 (@Eq.refl Bool true)
   have q333 := @RankCircuits.Cash.Proof.preR ℝ _ q190 q292 RankCircuits.Cash.Proof.eps q292 1 (@RankCircuits.Cash.Proof.epsR ℝ q24 q292)
   have q334 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q333 (@Eq.refl Bool true)
   let q335 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q190 1 q283)
   let q336 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q190 1 q292)
   have q337 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q332 q334 (@RankCircuits.Cash.Proof.ajs ℝ q24 q335 q336)
   have q338 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q330 q337 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q340 := @RankCircuits.Cash.Proof.cLeaf ℝ q24 q200 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q341 := @RankCircuits.Cash.Proof.left0 ℝ _ q201 q328 q206 RankCircuits.Cash.Proof.z q328 q340 (@RankCircuits.Cash.Proof.azl ℝ q24 q328)
   have q342 := @RankCircuits.Cash.Proof.aj ℝ q24 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q328
   let q343 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q328
   have q344 := @RankCircuits.Cash.Proof.right1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q206 (RankCircuits.Cash.Proof.node q201 q328) q328 q343 q341 q342
   have q345 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q344 (@RankCircuits.Cash.Proof.aj ℝ q24 q343 q199)
   have q346 := @RankCircuits.Cash.Proof.aj ℝ q24 (RankCircuits.Cash.Proof.node q343 q199) (RankCircuits.Cash.Proof.node q336 q335)
   have q347 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q345 q346
   let q349 := RankCircuits.Cash.Proof.pre q12 400 RankCircuits.Cash.Proof.eps
   have q350 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q24 q349) rfl
   have q351 := @RankCircuits.Cash.Proof.preB ℝ _ q12 q63 RankCircuits.Cash.Proof.eps q63 300 400 (@RankCircuits.Cash.Proof.epsR ℝ q24 q63)
   have q352 := @RankCircuits.Cash.Proof.preL ℝ _ q2 (RankCircuits.Cash.Proof.pre q12 300 q63) q349 (RankCircuits.Cash.Proof.pre q12 700 q63) 1 q351
   have q353 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q190 _ _ _ 1 q352) rfl
   have q354 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q350 q353 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q355 := RankCircuits.Cash.Proof.preL q190 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q24 q349)
   have q356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q355 rfl
   let q357 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q190 1 q349)
   have q358 := @RankCircuits.Cash.Proof.aj ℝ q24 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q349) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q190 1 (RankCircuits.Cash.Proof.pre q2 1
     (RankCircuits.Cash.Proof.pre q12 700 q63))))) q357
   have q359 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q354 q356 q358
   have q360 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q190 q292 q349 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q2 _ q349 _ 1
     (@RankCircuits.Cash.Proof.preB ℝ _ q12 q25 _ q25 300 400 (@RankCircuits.Cash.Proof.epsR ℝ q24 q25)))) rfl
   have q361 := @RankCircuits.Cash.Proof.preB ℝ _ q12 q66 RankCircuits.Cash.Proof.eps q66 300 400 (@RankCircuits.Cash.Proof.epsR ℝ q24 q66)
   have q362 := @RankCircuits.Cash.Proof.preL ℝ _ q2 (RankCircuits.Cash.Proof.pre q12 300 q66) q349 (RankCircuits.Cash.Proof.pre q12 700 q66) 1 q361
   have q363 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q190 _ _ _ 1 q362) rfl
   have q364 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q360 q363 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q365 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q359 q364 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q367 := q12 ^ 400
   let q368 := RankCircuits.Cash.Proof.pre q367⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q369 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q24 q368) (@Eq.refl Bool true)
   have q370 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q24) (@RankCircuits.Cash.Proof.normAtom ℝ q24 (q367⁻¹)) q369
   have q371 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q24 1 q367) q370
   have q372 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q371 q72 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q373 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q372 (Near.we_small n _ (@Book.Sale.small P B j))
   have q374 := @RankCircuits.Cash.Proof.preR ℝ _ q12 q368 RankCircuits.Cash.Proof.eps q368 400 (@RankCircuits.Cash.Proof.epsR ℝ q24 q368)
   have q375 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q374 (@Eq.refl Bool true)
   have q376 := RankCircuits.Cash.Proof.preR q12 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q24 q66)
   have q377 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q376 rfl
   let q378 := RankCircuits.Cash.Proof.pre q12 400 q368
   let q379 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q378
   have q380 := @RankCircuits.Cash.Proof.aj ℝ q24 q379 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q12 400 q66))
   have q381 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q375 q377 q380
   have q382 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q373 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q22 rfl) q381
   have q383 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 3 3 q142) rfl
   have q384 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 2 1 q142) rfl
   have q385 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q144 (@RankCircuits.Cash.Proof.normAtom ℝ q24 q12) q384
   have q386 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q385 q383
   have q387 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 6 6 q142) rfl
   have q388 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q386 q387
   have q389 := RankCircuits.Cash.Proof.preB q12 _ _ _ 12 12 q142
   have q390 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q389 rfl
   have q391 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q388 q390
   have q392 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 24 1 q142) rfl
   have q393 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q391 (@RankCircuits.Cash.Proof.normAtom ℝ q24 q12) q392
   have q394 := RankCircuits.Cash.Proof.preB q12 _ _ _ 25 25 q142
   have q395 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q394 rfl
   have q396 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q393 q395
   have q397 := RankCircuits.Cash.Proof.preB q12 _ _ _ 50 50 q142
   have q398 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q397 rfl
   have q399 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q396 q398
   have q400 := RankCircuits.Cash.Proof.preB q12 _ _ _ 100 100 q142
   have q401 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q400 rfl
   have q402 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q399 q401
   have q403 := RankCircuits.Cash.Proof.preB q12 _ _ _ 200 200 q142
   have q404 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q403 rfl
   have q405 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q402 q404
   have q406 := RankCircuits.Cash.Proof.preL q12 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q24 q368)
   have q407 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q406 rfl
   have q408 := @RankCircuits.Cash.Proof.ajs ℝ q24 q379 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q409 := Grains.Proof.invert q367 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q349) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q368) q379 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q379) q405 (@RankCircuits.Cash.Proof.normAtom ℝ q24 (q367⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q22 rfl) q407 q408
   have q410 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q142 rfl
   have q411 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q24 q378) (@Eq.refl Bool true)
   have q412 := @RankCircuits.Cash.Proof.aj ℝ q24 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q378)
   have q413 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q410 q411 q412
   have q414 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q382 (RankCircuits.Cash.Proof.heqMul _ _ _ q409 q413) (@RankCircuits.Cash.Proof.left0 ℝ _ q379 _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q379 _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q378 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q415 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q190 _ _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q2 _ _ _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q12 q66 _ q66 400 300
     (@RankCircuits.Cash.Proof.epsR ℝ q24 q66)))) rfl
   let q416 := RankCircuits.Cash.Proof.pre q190 1 (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q12 300 RankCircuits.Cash.Proof.eps))
   have q417 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q24 q416) (@Eq.refl Bool true)
   let q418 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q416
   have q419 := @RankCircuits.Cash.Proof.aj ℝ q24 q418 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q190 1 (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q12 700 q66))))
   have q420 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q417 q415 q419
   have q421 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (@Grains.Proof.pre_pos q190 1 _ q16 (@Grains.Proof.pre_pos q2 1 _ q17 q23)) rfl
   have q422 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q414 q421 q420
   have q424 := RankCircuits.Cash.Proof.preB q12 _ _ _ 300 100 q142
   have q425 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q424 rfl
   have q426 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q190 _ _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q2 _ _ _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q12 _ q63 q63 300 400
     (@RankCircuits.Cash.Proof.epsL ℝ q24 q63)))) rfl
   have q427 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q425 q426 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q428 := @RankCircuits.Cash.Proof.epsR ℝ q24 (RankCircuits.Cash.Proof.pre q12 300 RankCircuits.Cash.Proof.eps)
   have q429 := RankCircuits.Cash.Proof.preR q190 _ _ _ 1 (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q428)
   have q430 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q429 (@Eq.refl Bool true)
   have q431 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q190 _ _ _ 1 q424) rfl
   have q432 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q430 q431 (@RankCircuits.Cash.Proof.aj ℝ q24 q418 q357)
   have q433 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q427 q432 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q434 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q190 _ _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q2 _ _ _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q12 _ q25 q25 300 400
     (@RankCircuits.Cash.Proof.epsL ℝ q24 q25)))) rfl
   have q435 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q433 q434 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q437 := @RankCircuits.Cash.Proof.cLeaf ℝ q24 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q438 := @RankCircuits.Cash.Proof.normNeg ℝ _ q10 q73 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q63) (@RankCircuits.Cash.Proof.normAtom ℝ q24 q10) q437
   have q439 := @RankCircuits.Cash.Proof.ajs ℝ q24 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q25) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q63)
   have q440 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q24 q3) q438 q439
   have q441 := @RankCircuits.Cash.Proof.cLeaf ℝ q24 q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q442 := @RankCircuits.Cash.Proof.cLeaf ℝ q24 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q443 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q25
   have q444 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q63) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ q25) q73 q443 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q441 q442 q102
   let q445 := q3 - q10
   let q446 := |q445|
   let q447 := RankCircuits.Cash.Proof.pre q446 1 RankCircuits.Cash.Proof.eps
   let q448 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q447
   have q449 := @RankCircuits.Cash.Proof.aj ℝ q24 q73 (RankCircuits.Cash.Proof.node q443 q448)
   have q450 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q24 q448 q443) q449
   have q451 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q24 q446) (RankCircuits.Cash.Proof.normNeg _ _ _ q440 q444) q450
   have q452 := @And.right (0 ≤ |q445|) (q445 ≤ |q445| ∧ -q445 ≤ |q445| ∧ (|q445| = q445 ∨ |q445| = -q445)) (@RankCircuits.Cash.Rules.abs_rule ℝ q24 q445)
   have q453 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q451 (And.left q452)
   have q454 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q190 q63 _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q2 q63 q349 _ 1
     (@RankCircuits.Cash.Proof.preR ℝ _ q12 q63 _ q63 400 (@RankCircuits.Cash.Proof.epsR ℝ q24 q63)))) rfl
   have q455 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q190 q25 _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q2 q25 q349 _ 1
     (@RankCircuits.Cash.Proof.preR ℝ _ q12 q25 _ q25 400 (@RankCircuits.Cash.Proof.epsR ℝ q24 q25)))) rfl
   have q456 := @RankCircuits.Cash.Proof.preR ℝ _ q12 q447 RankCircuits.Cash.Proof.eps q447 400 (@RankCircuits.Cash.Proof.epsR ℝ q24 q447)
   let q457 := RankCircuits.Cash.Proof.pre q12 400 q447
   have q458 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q447 q349 q457 1 q456
   have q459 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q190 _ _ _ 1 q458) rfl
   have q460 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q455 q459 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q461 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q454 q460 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q462 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (@Grains.Proof.pre_pos q190 1 _ q16 (@Grains.Proof.pre_pos q2 1 q349 q17 q22)) rfl
   have q463 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q453 q462 q461
   have q464 := @RankCircuits.Cash.Proof.cLeaf ℝ q24 (RankCircuits.Cash.Proof.pre q190 1 (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q12 400 q63))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q465 := RankCircuits.Cash.Proof.pre q12 100 RankCircuits.Cash.Proof.eps
   let q466 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q465
   have q467 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q464 (@RankCircuits.Cash.Proof.azr ℝ q24 q466)
   let q468 := RankCircuits.Cash.Proof.pre q190 1 q29
   let q469 := RankCircuits.Cash.Proof.pre q190 1 q465
   let q470 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q468) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q469)
   have q471 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q467 (@RankCircuits.Cash.Proof.aj ℝ q24 q466 q470)
   have q472 := @RankCircuits.Cash.Proof.cLeaf ℝ q24 (RankCircuits.Cash.Proof.pre q190 1 (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q12 400 q25))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q473 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q190 1 (RankCircuits.Cash.Proof.pre q2 1 q457))
   have q474 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q472 (@RankCircuits.Cash.Proof.azr ℝ q24 q473)
   have q475 := @RankCircuits.Cash.Proof.aj ℝ q24 (RankCircuits.Cash.Proof.node q466 q470) q473
   have q476 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q471 q474 q475
   have q478 := RankCircuits.Cash.Proof.preB q12 _ _ _ 100 400 q142
   have q479 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q478 rfl
   have q480 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q190 q29 q349 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q2 _ q349 q349 1
     (@RankCircuits.Cash.Proof.epsL ℝ q24 q349))) rfl
   have q481 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q190 _ _ _ 1 q478) rfl
   let q482 := RankCircuits.Cash.Proof.pre q190 1 (RankCircuits.Cash.Proof.pre q2 1 q349)
   let q483 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q482
   let q484 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q190 1 (RankCircuits.Cash.Proof.pre q12 500 RankCircuits.Cash.Proof.eps))
   have q485 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q480 q481 (@RankCircuits.Cash.Proof.aj ℝ q24 q483 q484)
   have q486 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q479 q485 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q487 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q190 _ q349 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q2 q457 q349 _ 1
     (@RankCircuits.Cash.Proof.preB ℝ _ q12 q447 _ q447 400 400 (@RankCircuits.Cash.Proof.epsR ℝ q24 q447)))) rfl
   have q488 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q486 q487 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q490 := @RankCircuits.Cash.Proof.cLeaf ℝ q24 q447 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q491 := @RankCircuits.Cash.Proof.normNeg ℝ _ q446 q448 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q447) (@RankCircuits.Cash.Proof.normAtom ℝ q24 q446) q490
   have q492 := @RankCircuits.Cash.Proof.aj ℝ q24 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q368) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q447)
   have q493 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q371 q491 q492
   have q494 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q493 (wr_err e n _ (@Book.Sale.small P B j))
   have q495 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q456 rfl
   have q496 := @RankCircuits.Cash.Proof.aj ℝ q24 q379 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q457)
   have q497 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q375 q495 q496
   have q498 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q494 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q22 rfl) q497
   have q499 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q498 (RankCircuits.Cash.Proof.heqMul _ _ _ q409 q413) (@RankCircuits.Cash.Proof.left0 ℝ _ q379 _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q379 _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q378 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q500 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q24 q482) (@Eq.refl Bool true)
   have q501 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q190 q457 _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q2 q457 q349 _ 1
     (@RankCircuits.Cash.Proof.preB ℝ _ q12 q447 _ q447 400 400 (@RankCircuits.Cash.Proof.epsR ℝ q24 q447)))) rfl
   let q502 := RankCircuits.Cash.Proof.pre q190 1 (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q12 800 q447))
   have q503 := @RankCircuits.Cash.Proof.aj ℝ q24 q483 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q502)
   have q504 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q500 q501 q503
   have q505 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q499 q462 q504
   have q506 := @RankCircuits.Cash.Proof.cLeaf ℝ q24 q502 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q507 := @RankCircuits.Cash.Proof.aLeaf ℝ q24 q482 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q508 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q482
   have q509 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q507 (@RankCircuits.Cash.Proof.aj ℝ q24 q508 q484)
   let q510 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q12 500 RankCircuits.Cash.Proof.eps)
   let q511 := RankCircuits.Cash.Proof.node q508 q484
   have q512 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q509 (@RankCircuits.Cash.Proof.aj ℝ q24 q510 q511)
   have q513 := @RankCircuits.Cash.Proof.azr ℝ q24 (RankCircuits.Cash.Proof.node q510 q511)
   have q514 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q512 q506 q513
   have q516 := RankCircuits.Cash.Proof.preB q12 _ _ _ 400 100 q142
   have q517 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q516 rfl
   have q518 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q24 q349)
   have q519 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preR q190 _ _ _ 1 q518) (@Eq.refl Bool true)
   have q520 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q190 _ _ _ 1 q516) rfl
   have q521 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q519 q520 (@RankCircuits.Cash.Proof.aj ℝ q24 q508 q484)
   have q522 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q517 q521 (@RankCircuits.Cash.Proof.aj ℝ q24 q510 q511)
   have q524 := Grains.Proof.step _ _ _ q20 (@Grains.Proof.head _ q12 1000000 _ (@Grains.Proof.tail _ _ 64 _ q19)) 0 100 _ 100 _ _ (Grains.Proof.nil q12) rfl
   have q525 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q17 q18) (Grains.Proof.head _ _ _ _ q19) 0 0 _ 100000000 RankCircuits.Cash.Proof.eps q465 q524 rfl
   have q526 := Grains.Proof.step _ _ _ q17 q18 0 0 _ 6400000000 RankCircuits.Cash.Proof.eps q465 q525 rfl
   have q527 := Grains.Proof.step _ _ _ q16 (@Grains.Proof.head q190 q2 32 _ (@Grains.Proof.tail _ q190 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
     (Scale.grain P.s))))) 1 0 _ 204799999999 RankCircuits.Cash.Proof.eps q465 q526 rfl
   have q528 := Grains.Proof.step _ _ _ q15 (@Grains.Proof.head _ q190 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 1 0 _ 6553599999967 q29 q465 q527 rfl
   have q529 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q14 0 0 _ 6553599999967 q468 q465 q528 rfl
   let q530 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q465
   have q531 := Grains.Proof.repay 1000000 6553599999967 13 q468 q465 (RankCircuits.Cash.Proof.node q530 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q468))
     (Grains.Proof.b_one 1000000 rfl) q529 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q532 := @RankCircuits.Cash.Proof.hpos ℝ q24 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q533 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q24 q465) rfl
   have q534 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q24 q468) rfl
   let q535 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q468
   have q536 := @RankCircuits.Cash.Proof.aj ℝ q24 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q465) q535
   have q537 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q533 q534 q536
   have q538 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q531 q532 q537
   have q539 := Grains.Proof.pre_pos _ 100 _ q21 Grains.Proof.eps_pos
   have q540 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q539 rfl
   have q541 := @RankCircuits.Cash.Proof.aLeaf ℝ q24 q465 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q542 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q541 (@RankCircuits.Cash.Proof.aj ℝ q24 q530 q535)
   have q543 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q538 q540 q542
   have q544 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ q16 q539) rfl
   let q545 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q469
   have q546 := @RankCircuits.Cash.Proof.aj ℝ q24 q530 (RankCircuits.Cash.Proof.node q535 q545)
   have q547 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q24 q535 q545) q546
   have q548 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q543 q544 q547
   have q550 := fun (q1 : ¬(q2 * q3 - q7 - q8) / q9 ≤ (q2 * (q10 - q11) - q7 - q8) / q9 + 1 / q13) => have q122 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q121 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q141 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q122 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q23 rfl) q140 :); have q188 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q141
     (RankCircuits.Cash.Proof.heqMul _ _ _ q173 q177) q187 :); have q254 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q188 (Grains.Proof.of_neg_false _ _ q222 q219) q253 :);
     have q325 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q254 (RankCircuits.Cash.Proof.heqMul _ _ _ q265 q305) q324 :); have q339 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q325
     (Grains.Proof.pos (⟨1, 0, 0⟩) _ q194 rfl) q338 :); have q348 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q339 (RankCircuits.Cash.Proof.heqMul _ _ _ q208 q211) q347 :);
     have q366 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q348 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q22 rfl) q365 :);
     have q423 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q366 q422 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q418 _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ q357 q418 _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q357 q418) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q436 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q23 rfl) q423 q435 :);
     have q477 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q436 q463 q476 :); have q489 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q477 (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q22 rfl) q488 :); have q515 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q489 q505 q514 :); have q523 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _
     (Grains.Proof.pos (⟨1, 0, 0⟩) _ q22 rfl) q515 q522 :); have q549 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q523 q548 (@RankCircuits.Cash.Proof.both ℝ _ q466 _ q530 _ _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q465 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q535 q545 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q468 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q469 _ _
     (@Eq.refl Bool true)) q102) q102) :); (RankCircuits.Cash.Proof.hfalse q549 :)
   exact Classical.byContradiction q550)

/-- Bounds sales payoff using cold alignment, up to tiny error. -/
theorem Aligned.proceeds (e : s.Aligned x p) (n : s.Near x) (r : B.Play) :
    r.sale.total (fun j => j.trade.payoff p) ≤ s.proceeds r x + 1 / (P.s.T : ℝ)^200 :=
  (sum_add_err (fun i => e.sale n (r.sale.slot i))).trans
    (add_le_add le_rfl (by change (r.sale.size : ℝ) * _ ≤ _; (set_option backward.isDefEq.respectTransparency false in
                                                              let q2 := SlotList.size r.sale
                                                              let q3 : ℝ := Nat.cast q2
                                                              let q4 : ℝ := Nat.cast (Scale.T P.s)
                                                              let q5 := q4 ^ 300
                                                              let q6 := q4 ^ 200
                                                              have q7 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                              have q8 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q7
                                                              have q9 := Grains.Proof.lower _ _ _ q8 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                              have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                              have q11 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                              have q12 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                              have q13 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q10 q11) (Grains.Proof.head _ _ _ _ q12)
                                                              have q14 := Grains.Proof.lower _ _ _ q13 (@Grains.Proof.head _ q4 1000000 _ (@Grains.Proof.tail _ _ 64 _ q12))
                                                              have q15 := Grains.Proof.pre_pos _ 1 _ q14 Grains.Proof.eps_pos
                                                              have q16 := Grains.Proof.pre_pos _ 200 _ q14 Grains.Proof.eps_pos
                                                              let q17 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                              let q18 := RankCircuits.Cash.Proof.pre q5⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                              have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q17 q18) (@Eq.refl Bool true)
                                                              have q20 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q17) (@RankCircuits.Cash.Proof.normAtom ℝ q17 (q5⁻¹)) q19
                                                              have q21 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q17 1 q5) q20
                                                              have q22 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q17 q18)
                                                              have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 (@Eq.refl Bool true)
                                                              have q24 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q17 q3) q21 q23
                                                              let q25 := RankCircuits.Cash.Proof.pre q6⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                              have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q17 q25) (@Eq.refl Bool true)
                                                              have q27 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q17) (@RankCircuits.Cash.Proof.normAtom ℝ q17 (q6⁻¹)) q26
                                                              have q28 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q17 1 q6) q27
                                                              have q29 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q30 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q6) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q25) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q25) q28 q29
                                                              have q31 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q24 q30 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                              have q33 := Grains.Proof.pre_pos _ 300 _ q14 Grains.Proof.eps_pos
                                                              have q34 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q25 RankCircuits.Cash.Proof.eps q25 300 (@RankCircuits.Cash.Proof.epsR ℝ q17 q25)
                                                              have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q34 (@Eq.refl Bool true)
                                                              let q36 := RankCircuits.Cash.Proof.pre q3 1 q18
                                                              have q37 := RankCircuits.Cash.Proof.preR q4 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q17 q36)
                                                              have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 (@Eq.refl Bool true)
                                                              let q39 := RankCircuits.Cash.Proof.pre q4 300 q36
                                                              have q40 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 300 q25)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q39)
                                                              have q41 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q35 q38 q40
                                                              have q43 := @RankCircuits.Cash.Proof.epsL ℝ q17 RankCircuits.Cash.Proof.eps
                                                              have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q43) rfl
                                                              have q45 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q4 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q4)) q44
                                                              have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 2 q43) rfl
                                                              have q47 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q45 q46
                                                              have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 4 4 q43) rfl
                                                              have q49 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q47 q48
                                                              have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 8 1 q43) rfl
                                                              have q51 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q49 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q4) q50
                                                              have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 9 9 q43) rfl
                                                              have q53 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q51 q52
                                                              have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 18 18 q43) rfl
                                                              have q55 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q53 q54
                                                              have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 36 1 q43) rfl
                                                              have q57 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q55 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q4) q56
                                                              have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 37 37 q43) rfl
                                                              have q59 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q57 q58
                                                              have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 74 1 q43) rfl
                                                              have q61 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q59 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q4) q60
                                                              have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 75 75 q43) rfl
                                                              have q63 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q61 q62
                                                              have q64 := RankCircuits.Cash.Proof.preB q4 _ _ _ 150 150 q43
                                                              have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
                                                              have q66 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q63 q65
                                                              have q67 := RankCircuits.Cash.Proof.preL q4 _ _ _ 300 (@RankCircuits.Cash.Proof.epsL ℝ q17 q18)
                                                              have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
                                                              have q69 := @RankCircuits.Cash.Proof.ajs ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 300 q18)) (RankCircuits.Cash.Proof.leaf
                                                                ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                              have q70 := Grains.Proof.invert _ _ _ _ _ q66 (@RankCircuits.Cash.Proof.normAtom ℝ q17 (q5⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q33 rfl) q68 q69
                                                              have q71 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q18 RankCircuits.Cash.Proof.eps q18 1 (@RankCircuits.Cash.Proof.epsR ℝ q17 q18)
                                                              let q72 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                                                              have q73 := @RankCircuits.Cash.Proof.preL ℝ _ q4 q18 q72 q36 300 q71
                                                              have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q73 (@Eq.refl Bool true)
                                                              have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q17 q72) (@Eq.refl Bool true)
                                                              have q76 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q72) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
                                                              have q77 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q75 q74 q76
                                                              have q79 := RankCircuits.Cash.Proof.preB q4 _ _ _ 300 200 (@RankCircuits.Cash.Proof.epsR ℝ q17 q25)
                                                              have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q79 rfl
                                                              have q81 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q72 RankCircuits.Cash.Proof.eps q72 200 (@RankCircuits.Cash.Proof.epsR ℝ q17 q72)
                                                              have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 (@Eq.refl Bool true)
                                                              let q83 := RankCircuits.Cash.Proof.pre q4 500 q25
                                                              let q84 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 200 q72)
                                                              have q85 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q83) q84
                                                              have q86 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q80 q82 q85
                                                              have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 3 3 q43) rfl
                                                              have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 1 q43) rfl
                                                              have q90 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q45 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q4) q89
                                                              have q91 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q90 q88
                                                              have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 6 6 q43) rfl
                                                              have q93 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q91 q92
                                                              have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 12 12 q43) rfl
                                                              have q95 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q93 q94
                                                              have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 24 1 q43) rfl
                                                              have q97 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q95 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q4) q96
                                                              have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 25 25 q43) rfl
                                                              have q99 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q97 q98
                                                              have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 50 50 q43) rfl
                                                              have q101 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q99 q100
                                                              have q102 := RankCircuits.Cash.Proof.preB q4 _ _ _ 100 100 q43
                                                              have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q102 rfl
                                                              have q104 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q101 q103
                                                              have q105 := RankCircuits.Cash.Proof.preL q4 _ _ _ 200 (@RankCircuits.Cash.Proof.epsL ℝ q17 q25)
                                                              have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 rfl
                                                              have q107 := @RankCircuits.Cash.Proof.ajs ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 200 q25)) (RankCircuits.Cash.Proof.leaf
                                                                ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                              have q108 := Grains.Proof.invert _ _ _ _ _ q104 (@RankCircuits.Cash.Proof.normAtom ℝ q17 (q6⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q16 rfl) q106 q107
                                                              have q109 := @RankCircuits.Cash.Proof.epsL ℝ q17 (RankCircuits.Cash.Proof.pre q4 300 RankCircuits.Cash.Proof.eps)
                                                              have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q109 rfl
                                                              have q111 := RankCircuits.Cash.Proof.preB q4 _ _ _ 200 300 (@RankCircuits.Cash.Proof.epsR ℝ q17 q25)
                                                              have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q111 rfl
                                                              let q113 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 300 RankCircuits.Cash.Proof.eps)
                                                              have q114 := @RankCircuits.Cash.Proof.aj ℝ q17 q113 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q83)
                                                              have q115 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q110 q112 q114
                                                              have q117 := RankCircuits.Cash.Proof.preB q4 _ _ _ 200 100 q43
                                                              have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q117 rfl
                                                              have q119 := RankCircuits.Cash.Proof.preL q4 _ _ _ 200 (@RankCircuits.Cash.Proof.epsL ℝ q17 q72)
                                                              have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q119 rfl
                                                              have q121 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q118 q120 (@RankCircuits.Cash.Proof.aj ℝ q17 q113 q84)
                                                              have q123 := @RankCircuits.Cash.Rules.castNatMul ℝ q17 2 (Scale.T P.s)
                                                              let q124 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                                                              have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q17 q124) rfl
                                                              have q126 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q17 2) (@RankCircuits.Cash.Proof.normAtom ℝ q17 q4) q125
                                                              have q127 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q128 := @RankCircuits.Cash.Proof.normNeg ℝ _ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q72) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q72)
                                                                (@RankCircuits.Cash.Proof.normAtom ℝ q17 q3) q127
                                                              have q129 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q124) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q72)
                                                              have q130 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q123 q126) q128 q129
                                                              have q131 := @RankCircuits.Cash.Proof.sendCmp ℝ q17 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q2 (2 * Scale.T P.s) (@Book.Play.sale_size P B r)
                                                              have q132 := RankCircuits.Cash.Proof.certify _ _ _ _ q130 q131
                                                              have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q124) rfl
                                                              have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 99 q43) rfl
                                                              have q136 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q134 q135 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                              have q138 := Grains.Proof.step _ _ _ q13 (@Grains.Proof.head _ q4 1000000 _ (@Grains.Proof.tail _ _ 64 _ q12)) 0 99 _ 99 _ _ (Grains.Proof.nil q4) rfl
                                                              let q139 := RankCircuits.Cash.Proof.pre q4 99 RankCircuits.Cash.Proof.eps
                                                              have q140 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q10 q11) (Grains.Proof.head _ _ _ _ q12) 0 0 _ 99000000 RankCircuits.Cash.Proof.eps q139 q138 rfl
                                                              have q141 := Grains.Proof.step _ _ _ q10 q11 0 0 _ 6336000000 RankCircuits.Cash.Proof.eps q139 q140 rfl
                                                              have q142 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                (Scale.grain P.s))))) 0 0 _ 202752000000 RankCircuits.Cash.Proof.eps q139 q141 rfl
                                                              have q143 := Grains.Proof.step _ _ _ q8 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                (Scale.grain P.s)))) 0 0 _ 6488064000000 RankCircuits.Cash.Proof.eps q139 q142 rfl
                                                              have q144 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q7 0 0 _ 6488064000000 RankCircuits.Cash.Proof.eps q139 q143 rfl
                                                              let q145 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q139
                                                              have q146 := Grains.Proof.repay 1000000 6488064000000 13 RankCircuits.Cash.Proof.eps q139 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q145) (Grains.Proof.b_one 1000000 rfl) q144 rfl
                                                                (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                              have q147 := @RankCircuits.Cash.Proof.hpos ℝ q17 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                              have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 2, 0⟩) q43 rfl
                                                              have q149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q139) rfl
                                                              have q150 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                                ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q139)
                                                              have q151 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q148 q149 q150
                                                              have q152 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q146 q147 q151
                                                              have q153 := Grains.Proof.pre_pos _ 99 _ q14 Grains.Proof.eps_pos
                                                              have q154 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q153 rfl
                                                              have q155 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q145
                                                              have q156 := @RankCircuits.Cash.Proof.aLeaf ℝ q17 q139 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                (⟨1, 0, 0⟩) rfl
                                                              have q157 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q156 q155
                                                              have q158 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q152 q154 q157
                                                              have q160 := fun (q1 : ¬q3 * (1 / q5) ≤ 1 / q6) => have q32 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q31
                                                                (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q42 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q32 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q33 rfl) q41 :);
                                                                have q78 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q42 (RankCircuits.Cash.Proof.heqMul _ _ _ q70 q77)
                                                                (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q39 _ _ (@Eq.refl Bool true))
                                                                (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q87 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q78
                                                                (Grains.Proof.pos (⟨1, 0, 0⟩) _ q16 rfl) q86 :); have q116 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q87
                                                                (RankCircuits.Cash.Proof.heqMul _ _ _ q108 q115) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q84 _ q113 _ (@RankCircuits.Cash.Proof.right1 ℝ _ q113 _ _ _ q113
                                                                (@RankCircuits.Cash.Proof.cLeaf ℝ _ q83 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q113)) (@RankCircuits.Cash.Proof.aj ℝ _ q113 q84)) :);
                                                                have q122 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q16 rfl) q116 q121 :);
                                                                have q133 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q122 q132 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) q127
                                                                (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q137 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q133 q136 :);
                                                                have q159 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q137 q158 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q145 _ _ _
                                                                (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q139 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                                                                (RankCircuits.Cash.Proof.hfalse q159 :)
                                                              exact Classical.byContradiction q160)))

theorem Near.sale_mono (n : s.Near x) (g : x.w.Gap 0 y.w) (j : B.Sale) :
    s.sale x j ≤ s.sale y j := by
  let a := s.mask.portfolio j.x
  have le : j.d.ask P.supply y.w.q a ≤ j.d.ask P.supply x.w.q a := by
    rw [Coupon.ask_eq,Coupon.ask_eq]
    refine Finset.expect_le_expect (fun _ _ => (g.zero_preserves ((P.s.T : ℝ)^300)).cold ?_ ?_)
    · rw [Coupon.slots_saw]
      exact (n.ready.rich j.small.fits).prod (x.w.rich_supply _ _)
    · rw [Coupon.slots_saw]
      have sz : (a.slots.prod (j.d.noise.slots.map P.supply.slot)).size ≤ P.s.M^5 :=
        j.small_ask.size
      (set_option backward.isDefEq.respectTransparency false in
       let q2 : ℝ := Nat.cast (Scale.T P.s)
       let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have q4 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
       have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q4) rfl
       have q6 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q5
       have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q4) rfl
       have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 4 q4) rfl
       have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q6 q7) q8
       have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 8 1 q4) rfl
       have q11 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q9 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q10
       have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 9 9 q4) rfl
       have q13 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q11 q12
       have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 18 18 q4) rfl
       have q15 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q13 q14
       have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 36 1 q4) rfl
       have q17 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q15 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q16
       have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 37 37 q4) rfl
       have q19 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q17 q18
       have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 74 1 q4) rfl
       have q21 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q19 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q20
       have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 75 75 q4) rfl
       have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q21 q22
       have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 150 150 q4) rfl
       have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
       let q26 := RankCircuits.Cash.Proof.pre q2 300 RankCircuits.Cash.Proof.eps
       have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q28 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (SlotList.size (SlotList.prod (Bundle.slots a) (SlotList.map (supply P).slot (Bundle.slots j.d.noise)))))
       have q29 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (SlotList.prod (Bundle.slots a) (SlotList.map (supply P).slot
         (Bundle.slots j.d.noise))))) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q26)
       have q30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q28 (RankCircuits.Cash.Proof.normNeg _ _ _ q25 q27) q29
       let q32 : ℝ := Nat.cast P.s.M
       have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q32 _ _ _ 2 2 q4) rfl
       have q34 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _))
         (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ _ _ _ _ 1 1 q4) rfl)) q33
       have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q32 _ _ _ 4 1 q4) rfl
       have q36 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q34 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q32) q35
       have q37 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q3 P.s.M 5) q36
       have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (SlotList.prod (Bundle.slots a) (SlotList.map (supply P).slot (Bundle.slots j.d.noise))))) 1 RankCircuits.Cash.Proof.eps)
         (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q39 := RankCircuits.Cash.Proof.pre q32 5 RankCircuits.Cash.Proof.eps
       have q40 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q39) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (SlotList.prod (Bundle.slots a) (SlotList.map
         (supply P).slot (Bundle.slots j.d.noise))))) 1 RankCircuits.Cash.Proof.eps))
       have q41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q37 (RankCircuits.Cash.Proof.normNeg _ _ _ q28 q38) q40
       have q42 := @RankCircuits.Cash.Proof.sendCmp ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size (SlotList.prod (Bundle.slots a) (SlotList.map (supply P).slot (Bundle.slots j.d.noise))))
         (P.s.M ^ 5 :) sz
       have q44 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
       have q45 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q44
       have q46 := Grains.Proof.lower _ _ _ q45 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
       have q47 := Grains.Proof.lower _ _ _ q46 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
       have q48 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
       have q49 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
       have q50 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q47 q48) (Grains.Proof.head _ _ _ _ q49)
       have q51 := Grains.Proof.step _ _ _ q50 (@Grains.Proof.head q32 q2 1000000 _ (@Grains.Proof.tail _ q32 64 _ q49)) 0 300 _ 300 _ _ (Grains.Proof.nil q2) rfl
       have q52 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q47 q48) (Grains.Proof.head _ _ _ _ q49) 5 0 _ 299999995 RankCircuits.Cash.Proof.eps q26 q51 rfl
       have q53 := Grains.Proof.step _ _ _ q47 q48 0 0 _ 19199999680 q39 q26 q52 rfl
       have q54 := Grains.Proof.step _ _ _ q46 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 614399989760 q39 q26 q53 rfl
       have q55 := Grains.Proof.step _ _ _ q45 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 19660799672320 q39 q26 q54 rfl
       have q56 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 19660799672320 q39 q26 q55 rfl
       have q57 := Grains.Proof.repay 1000000 19660799672320 13 q39 q26 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (RankCircuits.Cash.Proof.leaf
         ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q39)) (Grains.Proof.b_one 1000000 rfl) q56 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q58 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
       have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q26) rfl
       have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q39) rfl
       have q61 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q26) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
       have q62 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q59 q60 q61
       have q63 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q57 q58 q62
       have q64 := Grains.Proof.lower _ _ _ q50 (@Grains.Proof.head q32 q2 1000000 _ (@Grains.Proof.tail _ q32 64 _ q49))
       have q65 := Grains.Proof.pre_pos _ 300 _ q64 Grains.Proof.eps_pos
       have q66 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q65 rfl
       have q67 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q26 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
       have q68 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
       have q69 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q63 q66 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q67 q68)
       have q71 := fun (q1 : (¬Nat.cast (SlotList.size (SlotList.prod (Bundle.slots a) (SlotList.map (supply P).slot (Bundle.slots j.d.noise)))) ≤ q2 ^ 300 :)) =>
         have q31 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q30 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q43 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q31
         (RankCircuits.Cash.Proof.certify _ _ _ _ q41 q42) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q38 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
         have q70 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q43 q69 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q26 _ _ rfl)
         (@RankCircuits.Cash.Proof.cLeaf ℝ _ q39 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q70 :)
       exact Classical.byContradiction q71)
  unfold Seal.sale Wallet.face
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := P.s.L
   let q3 := Mask.portfolio s.mask j.x
   let q4 := wr q3
   let q5 := we q3
   let q6 := q2 * (q4 - q5)
   have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q8 := Coupon.ask j.d (supply P) x.w.q q3
   let q9 := j.d.S
   let q10 := 1 + Scale.disc P.s
   let q11 := Coupon.ask j.d (supply P) y.w.q q3
   let q12 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q13 := RankCircuits.Cash.Proof.pre q11 1 RankCircuits.Cash.Proof.eps
   have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q11) q14
   let q16 := RankCircuits.Cash.Proof.pre q8 1 RankCircuits.Cash.Proof.eps
   have q17 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
   have q18 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q8) q15 q17
   have q19 := @RankCircuits.Cash.Proof.certify _ q12 RankCircuits.Cash.Proof.Kind.ge _ _ _ q18 le
   have q20 := Grains.Proof.pos (⟨2, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q16) (@Eq.refl Bool true)
   have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q13) (@Eq.refl Bool true)
   have q23 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q16) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q13)
   have q24 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q21 q22 q23
   have q25 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q19 q20 q24
   have q26 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q27 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q26
   have q28 := Grains.Proof.lower _ _ _ q27 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q29 := Grains.Proof.lower _ _ _ q28 (@Grains.Proof.head _ q2 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q30 := Grains.Proof.pre_pos _ 1 _ q29 Grains.Proof.eps_pos
   let q31 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
   have q32 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q31)
   have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 (@Eq.refl Bool true)
   let q34 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
   have q35 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q34)
   have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q35 (@Eq.refl Bool true)
   let q37 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q31)
   let q38 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q34)
   have q39 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q33 q36 (@RankCircuits.Cash.Proof.aj ℝ q12 q37 q38)
   have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q41 := @RankCircuits.Cash.Proof.normNeg ℝ _ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q34) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34) (@RankCircuits.Cash.Proof.normAtom ℝ q12 q5) q40
   have q42 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q31) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
   have q43 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q4) q41 q42
   have q44 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q43 q39
   have q45 := @RankCircuits.Cash.Proof.epsL ℝ q12 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)
   have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q45 rfl
   have q47 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q12 2) (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q46
   have q48 := @RankCircuits.Cash.Proof.preL ℝ _ q2 RankCircuits.Cash.Proof.eps q16 q16 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q16)
   have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q48 (@Eq.refl Bool true)
   have q50 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q47 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q8) q49
   let q51 := RankCircuits.Cash.Proof.pre q2 1 q16
   have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q51 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q53 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q44 (RankCircuits.Cash.Proof.normNeg _ _ _ q50 q52) (@RankCircuits.Cash.Proof.left0 ℝ _ q37 q38 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q37 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q38))
   let q54 := RankCircuits.Cash.Proof.pre q9 1 RankCircuits.Cash.Proof.eps
   have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q56 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q9) q55
   have q57 := @RankCircuits.Cash.Proof.aj ℝ q12 q38 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q54)
   let q58 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q51
   have q59 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node q58 q37) (RankCircuits.Cash.Proof.node q38 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q54))
   have q60 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q53 q56 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q57 q59)
   let q61 := q10⁻¹
   let q62 := RankCircuits.Cash.Proof.pre q61 1 RankCircuits.Cash.Proof.eps
   have q63 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q62)
   have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q63) (@Eq.refl Bool true)
   have q65 := RankCircuits.Cash.Proof.preR q61 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q16)
   let q66 := RankCircuits.Cash.Proof.pre q61 1 q16
   have q67 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q16 q62 q66 1 q65
   have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q67 (@Eq.refl Bool true)
   let q69 := RankCircuits.Cash.Proof.pre q2 1 q66
   let q70 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q69
   let q71 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q4 1 q62)
   let q72 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q71
   have q73 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q68 q64 (@RankCircuits.Cash.Proof.ajs ℝ q12 q70 q72)
   have q74 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q62)
   have q75 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q34 q62 (RankCircuits.Cash.Proof.pre q5 1 q62) 1 q74
   have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q75 (@Eq.refl Bool true)
   have q77 := RankCircuits.Cash.Proof.preL q9 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q62)
   have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q77 (@Eq.refl Bool true)
   let q79 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q5 1 q62)
   let q80 := RankCircuits.Cash.Proof.pre q9 1 q62
   have q81 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q79) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q80)
   have q82 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q76 q78 q81
   have q83 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q73 q82 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q84 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q60 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q61) q83
   have q85 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q10) q84
   have q86 := @RankCircuits.Cash.Proof.preL ℝ _ q2 RankCircuits.Cash.Proof.eps q13 q13 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q13)
   have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q86 (@Eq.refl Bool true)
   have q88 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q47 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q11) q87
   let q89 := RankCircuits.Cash.Proof.pre q2 1 q13
   have q90 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q89 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q91 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q44 (RankCircuits.Cash.Proof.normNeg _ _ _ q88 q90) (@RankCircuits.Cash.Proof.left0 ℝ _ q37 q38 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q37 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q38))
   have q92 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q91 q56 (@RankCircuits.Cash.Proof.left1 ℝ _ _ q38 _ _ _ q57 (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q93 := RankCircuits.Cash.Proof.preL q11 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q62)
   have q94 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q13 q62 (RankCircuits.Cash.Proof.pre q11 1 q62) 1 q93
   have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q94 (@Eq.refl Bool true)
   let q96 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q11 1 q62)
   let q97 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q96
   have q98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q95 q64 (@RankCircuits.Cash.Proof.ajs ℝ q12 q97 q72)
   have q99 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q98 q82 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q100 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q92 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q61) q99
   have q101 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q10) q100
   have q102 := @RankCircuits.Cash.Proof.azl ℝ q12 RankCircuits.Cash.Proof.z
   have q103 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q104 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q96 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q105 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q96
   have q106 := @RankCircuits.Cash.Proof.both ℝ _ q72 q97 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q71) q105 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q103 q104 q102
   have q107 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q108 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q109 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q79) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q80) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q79) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ q80) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q107 q108 q102
   have q110 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q106 q109 q102
   have q111 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q85 (RankCircuits.Cash.Proof.normNeg _ _ _ q101 q110) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q72 q70 _ q105 _ _ _ q103
     (@RankCircuits.Cash.Proof.aj ℝ _ q70 q105) (@RankCircuits.Cash.Proof.azl ℝ _ _)) q109 (@RankCircuits.Cash.Proof.azr ℝ _ _))
   let q114 : ℝ := Nat.cast P.s.l
   let q115 := q114⁻¹
   let q116 := RankCircuits.Cash.Proof.pre q115 1 RankCircuits.Cash.Proof.eps
   have q117 := Grains.Proof.pre_pos _ 1 _ q28 Grains.Proof.eps_pos
   let q118 := RankCircuits.Cash.Proof.pre q114 1 RankCircuits.Cash.Proof.eps
   have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q118) rfl
   have q120 := RankCircuits.Cash.Proof.preR q114 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q116)
   have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q120 rfl
   let q122 := RankCircuits.Cash.Proof.pre q114 1 q116
   have q123 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q118) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q122)
   have q124 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q119 q121 q123
   have q126 := RankCircuits.Cash.Proof.preL q114 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q116)
   have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q126 rfl
   let q128 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q122
   have q129 := @RankCircuits.Cash.Proof.ajs ℝ q12 q128 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q130 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q114) (@RankCircuits.Cash.Proof.normAtom ℝ q12 q115) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q117 rfl) q127 q129
   have q131 := @RankCircuits.Cash.Proof.epsL ℝ q12 RankCircuits.Cash.Proof.eps
   have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q131 rfl
   have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q122) (@Eq.refl Bool true)
   have q134 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q128
   have q135 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q128 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q128 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q128) q132 q133 q134
   have q137 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q138 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q137 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q117 rfl) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q139 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q140 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q118 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q141 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q139 q140 q102
   have q143 := fun (q113 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q116))) =>
     have q125 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q113 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q117 rfl) q124 :); have q136 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q125
     (RankCircuits.Cash.Proof.heqMul _ _ _ q130 q135) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ q128 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q122 _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q142 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q136 q138 q141 :);
     (RankCircuits.Cash.Proof.hfalse q142 :)
   have q144 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q145 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q116 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q146 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q144 q145 q102
   have q147 := @RankCircuits.Cash.Proof.preR ℝ _ q115 q66 RankCircuits.Cash.Proof.eps q66 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q66)
   have q148 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q66 q116 (RankCircuits.Cash.Proof.pre q115 1 q66) 1 q147
   have q149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q148 (@Eq.refl Bool true)
   have q150 := @RankCircuits.Cash.Proof.preR ℝ _ q115 q62 RankCircuits.Cash.Proof.eps q62 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q62)
   let q151 := RankCircuits.Cash.Proof.pre q115 1 q62
   have q152 := @RankCircuits.Cash.Proof.preL ℝ _ q11 q62 q116 q151 1 q150
   have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q152) rfl
   have q154 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q149 q153 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q69) (@Eq.refl Bool true)
   have q156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q96) (@Eq.refl Bool true)
   have q157 := @RankCircuits.Cash.Proof.mulL ℝ _ q70 q105 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q70 q105 (RankCircuits.Cash.Proof.node q70 q105) q155 q156 (@RankCircuits.Cash.Proof.aj ℝ q12 q70 q105)
   let q158 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q115 1 q66)
   let q159 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q11 1 q151)
   have q160 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.node q70 q105) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q158) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q159))
   have q161 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q157 q154 q160
   have q163 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q12) (@RankCircuits.Cash.Proof.normAtom ℝ q12 q115) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q164 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q62) rfl
   have q165 := RankCircuits.Cash.Proof.preL q115 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q62)
   have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q165 (@Eq.refl Bool true)
   let q167 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q62
   let q168 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q151
   have q169 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q164 q166 (@RankCircuits.Cash.Proof.aj ℝ q12 q167 q168)
   have q170 := @RankCircuits.Cash.Proof.ajs ℝ q12 q167 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q171 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q167) q168
   have q172 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q170 q171
   have q173 := Grains.Proof.invert _ _ _ _ _ q163 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q61) (Grains.Proof.of_neg_false _ _ q146 q143) q169 q172
   have q174 := RankCircuits.Cash.Proof.preL q61 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q16)
   have q175 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q62 q16 q66 1 q174
   have q176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q175 (@Eq.refl Bool true)
   have q177 := RankCircuits.Cash.Proof.preR q11 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q62)
   have q178 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q62 q13 (RankCircuits.Cash.Proof.pre q11 1 q62) 1 q177
   have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q178 (@Eq.refl Bool true)
   let q180 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q69
   have q181 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q176 q179 (@RankCircuits.Cash.Proof.aj ℝ q12 q180 q97)
   have q182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q51) (@Eq.refl Bool true)
   have q183 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q89) (@Eq.refl Bool true)
   let q184 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q89
   have q185 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q182 q183 (@RankCircuits.Cash.Proof.aj ℝ q12 q58 q184)
   let q186 := RankCircuits.Cash.Proof.node q58 q184
   have q187 := @RankCircuits.Cash.Proof.aj ℝ q12 q186 (RankCircuits.Cash.Proof.node q180 q97)
   have q188 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q185 q181 q187
   have q189 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q151 q16 (RankCircuits.Cash.Proof.pre q115 1 q66) 1 (RankCircuits.Cash.Proof.preL q115 _ _ _ 1 q174)
   have q190 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q189 (@Eq.refl Bool true)
   have q191 := @RankCircuits.Cash.Proof.preR ℝ _ q11 q151 RankCircuits.Cash.Proof.eps q151 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q151)
   have q192 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q151 q13 (RankCircuits.Cash.Proof.pre q11 1 q151) 1 q191
   have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q192 (@Eq.refl Bool true)
   have q194 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q158) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q159)
   have q195 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q190 q193 q194
   have q196 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q188 q195 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q197 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q158 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q198 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q159 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q199 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q158) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q159) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q158) (RankCircuits.Cash.Proof.leaf
     ⟨0, 2, 0⟩ q159) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q197 q198 q102
   have q200 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q69 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q201 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q96 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q202 := @RankCircuits.Cash.Proof.both ℝ _ q70 q105 q180 q97 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q200 q201 q102
   have q203 := @RankCircuits.Cash.Proof.right1 ℝ _ q186 (RankCircuits.Cash.Proof.node q180 q97) (RankCircuits.Cash.Proof.node q70 q105) RankCircuits.Cash.Proof.z q186 q202 (@RankCircuits.Cash.Proof.azr ℝ q12 q186)
   have q204 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q199 q203 (@RankCircuits.Cash.Proof.azl ℝ q12 q186)
   have q206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q48 rfl
   have q207 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q86 rfl
   have q208 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q16) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q13) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
     (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)) q58 q184 q186 q206 q207 (@RankCircuits.Cash.Proof.aj ℝ q12 q58 q184)
   have q211 := fun (q1 : ¬(q6 - 2 * q2 * q8 - q9) / q10 ≤ (q6 - 2 * q2 * q11 - q9) / q10) => have q112 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q111 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q162 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q112 (Grains.Proof.of_neg_false _ _ q146 q143) q161 :); have q205 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q162
     (RankCircuits.Cash.Proof.heqMul _ _ _ q173 q196) q204 :); have q209 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q30 rfl) q205 q208 :);
     have q210 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q25 q209 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q16 _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q13 _ _ (@Eq.refl Bool true)) q102) :); (RankCircuits.Cash.Proof.hfalse q210 :)
   exact Classical.byContradiction q211)

/-- Needn't stabilize asks; they decrease (weakly), so proceeds can only improve. -/
theorem Near.proceeds_mono (n : s.Near x) (g : x.w.Gap 0 y.w) (r : B.Play) :
    s.proceeds r x ≤ s.proceeds r y :=
  Finset.sum_le_sum fun _ _ => n.sale_mono g _

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
