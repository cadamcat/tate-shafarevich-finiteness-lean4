-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Execute.Face
public import OAI.NumberTheory.EllipticRank.Inv.Execute.Piece
public import OAI.NumberTheory.EllipticRank.Inv.Execute.Deck

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

/-- Sale or padding token (use dummy coupon). -/
abbrev LotItem (B : P.Book) := B.Sale ⊕ P.C.Tok

@[implicit_reducible] def coupon : LotItem B → Coupon P.C P.roll
  | .inl j => j.d
  | .inr t => .pad _ _ t.shape

/-- Coupon input. -/
@[implicit_reducible] def take : (j : LotItem B) → Bundle P.C.tokens (coupon j).src
  | .inl j => j.x
  | .inr t => .single P.C.tokens t

variable (s) (r : B.Play) (k : ℕ) (pad : SlotList P.C.Tok)

/-- k copies of sales, padding tokens. -/
abbrev manifest := SlotList.deck k r.sale pad

theorem take_bag :
    (Bundle.pi fun i => take ((manifest r k pad).slot i)).l.bag =
      k • r.lots + pad.bag := by
  have g : pad.total (fun t => (take (B := B) (.inr t)).l.bag) = pad.bag := by
    simp only [take,_root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Bill.target_batch, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.port_seed, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_stub, _root_.OAI.NumberTheory.EllipticRank.Inv.Coupon.slots_saw, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Stamp.l_one, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.l_portfolio, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_copies, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_key, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Bill.coupons_batch, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_fuse, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_aux, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi];
      rfl
  rw [Bundle.l_pi,SlotList.bag_pi]
  exact (SlotList.total_deck k r.sale pad (fun j => (take j).l.bag)).trans (by
    rw [g,Book.Play.lots,SlotList.bag_pi]; rfl)

theorem coupons (on : B.On pad.bag) :
    (manifest r k pad).All fun j => P.accept (coupon j) :=
  SlotList.all_deck _ _ _ _ (fun i => (r.sale.slot i).accept) (fun i =>
    P.pads _ ((show B.Visible (pad.slot i) from .inl (on _ (pad.slot_mem i))).good.vol))

variable (on : B.On pad.bag)

/-- Their joint bill at reference targets. -/
@[implicit_reducible] def redeem (on : B.On pad.bag) : P.Bill :=
  Bill.batch (fun i => coupon ((manifest r k pad).slot i)) (coupons r k pad on)
    (fun i => s.mask.portfolio (take ((manifest r k pad).slot i)))

theorem redeem_rep :
    s.mask.Represents (s.redeem r k pad on).target (k • r.lots + pad.bag) := by
  rw [← take_bag]
  exact s.mask.represents (Bundle.pi fun i => take ((manifest r k pad).slot i))

theorem redeem_size (hi : k ≤ P.s.T^30) (size : pad.size ≤ P.s.T^40) :
    (s.redeem r k pad on).coupons.size ≤ P.s.T^50 := by
  change (manifest r k pad).size ≤ _
  rw [manifest,SlotList.size_deck]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := SlotList.size r.sale
   let q3 := Scale.T P.s
   let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q5 := @RankCircuits.Cash.Rules.castNatAdd ℝ q4 (k * q2) (SlotList.size pad)
   have q6 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast k)
   have q7 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast q2)
   have q8 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps)
   have q9 := RankCircuits.Cash.Proof.preL (Nat.cast k) _ _ _ 1 q8
   have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 (@Eq.refl Bool true)
   have q11 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q6 q7 q10
   have q12 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ q4 k q2) q11
   have q13 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast (SlotList.size pad))
   have q14 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q12 q13 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q15 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
   let q16 : ℝ := Nat.cast q3
   have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 1 1 q15) rfl
   have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q17
   have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 2 1 q15) rfl
   have q20 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q18 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q16) q19
   have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 3 3 q15) rfl
   have q22 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q20 q21
   have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 6 6 q15) rfl
   have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q23
   have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 12 12 q15) rfl
   have q26 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q24 q25
   have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 24 1 q15) rfl
   have q28 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q26 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q16) q27
   have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 25 25 q15) rfl
   have q30 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q28 q29
   have q31 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 q3 50) q30
   have q32 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q31 (@RankCircuits.Cash.Proof.normOne ℝ q4) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q34 := RankCircuits.Cash.Proof.pre q16 50 RankCircuits.Cash.Proof.eps
   have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q36 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
   have q37 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q33 q35 q36
   have q38 := RankCircuits.Cash.Proof.normNeg ((RankCircuits.Cash.Proof.node (Nat.cast (q3 ^ 50)) RankCircuits.Cash.Proof.eps : ℝ) :) _ _ q32 q37
   have q39 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q5 q14) q38 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 4 1 q15) rfl
   have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 2 2 q15) rfl
   have q43 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q42
   have q44 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q43 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q16) q41
   have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 5 5 q15) rfl
   have q46 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q44 q45
   have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 10 10 q15) rfl
   have q48 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q46 q47
   have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 20 20 q15) rfl
   have q50 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q48 q49
   have q51 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 q3 40) q50
   have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size pad)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q53 := RankCircuits.Cash.Proof.pre q16 40 RankCircuits.Cash.Proof.eps
   have q54 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q53) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size pad)) 1 RankCircuits.Cash.Proof.eps))
   have q55 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q51 (RankCircuits.Cash.Proof.normNeg _ _ _ q13 q52) q54
   have q56 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size pad) (q3 ^ 40 :) size
   have q57 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q53)
   have q58 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q53)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
   have q59 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q53))
     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34))
   have q60 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q57 q58) q52 q59
   have q61 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q53))
     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast k) 1 (RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps)))
   have q63 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q36
   have q64 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast k) 1 RankCircuits.Cash.Proof.eps))
   have q65 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q6 q63 q64
   have q66 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q65 (@RankCircuits.Cash.Rules.natNonneg ℝ q4 k)
   have q67 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre q16 1 RankCircuits.Cash.Proof.eps)
   have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q67 rfl
   have q69 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q16) q68
   have q70 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ q4 2 q3) q69
   have q71 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q72 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q16 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
     (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps))
   have q73 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q70 (RankCircuits.Cash.Proof.normNeg _ _ _ q7 q71) q72
   have q74 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q2 (2 * q3) (@Book.Play.sale_size P B r)
   have q75 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast k) 1 RankCircuits.Cash.Proof.eps)
   have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preR q16 _ _ _ 1 q75) rfl
   have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q9 rfl
   have q78 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q16 1 (RankCircuits.Cash.Proof.pre (Nat.cast k) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
     (RankCircuits.Cash.Proof.pre (Nat.cast k) 1 (RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps)))
   have q79 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q76 q77 q78
   have q80 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q66 (RankCircuits.Cash.Proof.certify _ _ _ _ q73 q74) q79
   have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 7 7 q15) rfl
   have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 6 1 q15) rfl
   have q84 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q22 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q16) q83
   have q85 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q84 q82
   have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 14 1 q15) rfl
   have q87 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q85 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q16) q86
   have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 15 15 q15) rfl
   have q89 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q87 q88
   have q90 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 q3 30) q89
   have q91 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast k) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q92 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q90 (RankCircuits.Cash.Proof.normNeg _ _ _ q6 q91) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q93 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge k (q3 ^ 30 :) hi
   have q94 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q95 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q94
   have q96 := Grains.Proof.lower _ _ _ q95 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q97 := Grains.Proof.lower _ _ _ q96 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q98 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q99 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q100 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q97 q98) (Grains.Proof.head _ _ _ _ q99)
   have q101 := Grains.Proof.lower _ _ _ q100 (@Grains.Proof.head _ q16 1000000 _ (@Grains.Proof.tail _ _ 64 _ q99))
   have q102 := Grains.Proof.pre_pos _ 1 _ q101 Grains.Proof.eps_pos
   have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 30 1 q15) rfl
   have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (RankCircuits.Cash.Proof.preR q16 _ _ _ 1 q75) rfl
   let q105 := RankCircuits.Cash.Proof.pre q16 31 RankCircuits.Cash.Proof.eps
   have q106 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q105) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre q16 1 (RankCircuits.Cash.Proof.pre
     (Nat.cast k) 1 RankCircuits.Cash.Proof.eps)))
   have q107 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q103 q104 q106
   have q108 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q92 q93) (Grains.Proof.pos (⟨2, 0, 0⟩) _ q102 rfl) q107
   have q109 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre q16 1 (RankCircuits.Cash.Proof.pre (Nat.cast k) 1 RankCircuits.Cash.Proof.eps)) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q110 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
   have q111 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q109 q110
   have q112 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q53))
     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34)) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q105)
   have q113 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q111 q58) q112
   have q115 := Grains.Proof.step _ _ _ q100 (@Grains.Proof.head _ q16 1000000 _ (@Grains.Proof.tail _ _ 64 _ q99)) 40 50 _ 10 _ _ (Grains.Proof.nil q16) rfl
   have q116 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q97 q98) (Grains.Proof.head _ _ _ _ q99) 0 0 _ 10000000 q53 q34 q115 rfl
   have q117 := Grains.Proof.step _ _ _ q97 q98 0 0 _ 640000000 q53 q34 q116 rfl
   have q118 := Grains.Proof.step _ _ _ q96 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 20480000000 q53 q34 q117 rfl
   have q119 := Grains.Proof.step _ _ _ q95 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 655360000000 q53 q34 q118 rfl
   have q120 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q94 0 0 _ 655360000000 q53 q34 q119 rfl
   let q121 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q34
   have q122 := Grains.Proof.repay 1000000 655360000000 13 q53 q34 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q53) q121)
     (Grains.Proof.b_one 1000000 rfl) q120 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q123 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q53) rfl
   have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q34) rfl
   have q126 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q53) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q34)
   have q127 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q124 q125 q126
   have q128 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q122 q123 q127
   have q129 := Grains.Proof.step _ _ _ q100 (@Grains.Proof.head _ q16 1000000 _ (@Grains.Proof.tail _ _ 64 _ q99)) 31 50 _ 19 _ _ (Grains.Proof.nil q16) rfl
   have q130 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q97 q98) (Grains.Proof.head _ _ _ _ q99) 0 0 _ 19000000 q105 q34 q129 rfl
   have q131 := Grains.Proof.step _ _ _ q97 q98 0 0 _ 1216000000 q105 q34 q130 rfl
   have q132 := Grains.Proof.step _ _ _ q96 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 38912000000 q105 q34 q131 rfl
   have q133 := Grains.Proof.step _ _ _ q95 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1245184000000 q105 q34 q132 rfl
   have q134 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q94 0 0 _ 1245184000000 q105 q34 q133 rfl
   have q135 := Grains.Proof.repay 1000000 1245184000000 13 q105 q34 (RankCircuits.Cash.Proof.node q121 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q105))
     (Grains.Proof.b_one 1000000 rfl) q134 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q121)
   have q136 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q34) rfl
   have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q105) rfl
   have q139 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q34) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q105)
   have q140 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q137 q138 q139
   have q141 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q135 q136 q140
   have q142 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q34 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q143 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q53) (RankCircuits.Cash.Proof.leaf ⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q34)
   have q144 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q142 q143
   have q145 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q53) (RankCircuits.Cash.Proof.leaf
     ⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q34)) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q105)
   have q146 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q144 q145
   have q147 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q128 q141 q146
   have q148 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q149 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q147 q148 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q150 := Grains.Proof.pre_pos _ 50 _ q101 Grains.Proof.eps_pos
   have q151 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q150 rfl
   have q152 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q34 (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q153 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q53)) q121
   have q154 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q152 q153
   have q155 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q53)) q121)
     (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q105)
   have q156 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q154 q155
   have q157 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q149 q151 q156
   have q158 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q105 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q159 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q160 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q161 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q162 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q160 q161 q36
   have q163 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q162 q159 q36
   have q164 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q163 q158 q36
   have q166 := fun (q1 : (¬k * q2 + SlotList.size pad ≤ q3 ^ 50 :)) => have q40 := (RankCircuits.Cash.Proof.certify _ _ _ _ q39 (@RankCircuits.Cash.Proof.sendGap ℝ _ ℕ _ _ _ (@Eq.refl Bool true)
     (@RankCircuits.Cash.Proof.negLE ℕ _ _ _ q1)) :); have q62 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q40 (RankCircuits.Cash.Proof.certify _ _ _ _ q55 q56) (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q60 q61) :);
     have q81 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q62 q80 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
     have q114 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q81 q108 q113 :);
     have q165 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q114 q157 q164 :); (RankCircuits.Cash.Proof.hfalse q165 :)
   exact Classical.byContradiction q166)

/-- Individual reference face value. -/
def appraisal (x : State W) (j : LotItem B) :=
  x.w.face (coupon j) (s.mask.portfolio (take j))

variable {s}

theorem Near.appraise (n : s.Near x) {t} (h : B.Visible t) :
    -(1 / (P.s.T : ℝ)^400) ≤ s.appraisal x (.inr t) := by
  refine le_trans ?_ (x.sound.face_pad (s.port t) (n.ready.port h))
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (Scale.T P.s)
   let q3 := q2 ^ 400
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 := P.s.L
   have q6 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q7 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q6
   have q8 := Grains.Proof.lower _ _ _ q7 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q9 := Grains.Proof.lower _ _ _ q8 (@Grains.Proof.head _ q5 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q10 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ q5 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q11 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ q5 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q12 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q9 q10) (Grains.Proof.head _ _ _ _ q11)
   have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q11))
   have q14 := Grains.Proof.pre_pos _ 400 _ q13 Grains.Proof.eps_pos
   let q15 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q16 := RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q16) (@Eq.refl Bool true)
   have q18 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q15) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q3⁻¹)) q17
   have q19 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q15 1 q3) q18
   have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q21 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q3) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q16) q19 q20
   have q22 := @RankCircuits.Cash.Proof.normAtom ℝ q15 (we (port s t))
   let q23 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
   have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q23) rfl
   have q25 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q15 2) (@RankCircuits.Cash.Proof.normAtom ℝ q15 q5) q24
   let q26 := RankCircuits.Cash.Proof.pre (we (port s t)) 1 RankCircuits.Cash.Proof.eps
   have q27 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q26)
   have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q27 rfl
   have q29 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q25 q22 q28
   let q30 := RankCircuits.Cash.Proof.pre q5 1 q26
   have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q30 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q30 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q33 := @RankCircuits.Cash.Proof.normNeg ℝ _ (-(2 * q5 * we (port s t))) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q30) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q30) (RankCircuits.Cash.Proof.normNeg _ _ _ q29 q31) q32
   have q34 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q21 q33 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q36 := RankCircuits.Cash.Proof.preR q2 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q26)
   have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 1 q36) (@Eq.refl Bool true)
   have q38 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q16 RankCircuits.Cash.Proof.eps q16 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q16)
   have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q38 (@Eq.refl Bool true)
   let q40 := RankCircuits.Cash.Proof.pre q5 1 (RankCircuits.Cash.Proof.pre q2 400 q26)
   let q41 := RankCircuits.Cash.Proof.pre q2 400 q16
   have q42 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q40) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q41)
   have q43 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q37 q39 q42
   have q45 := @RankCircuits.Cash.Proof.epsL ℝ q15 RankCircuits.Cash.Proof.eps
   have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q45) rfl
   have q47 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q46
   have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q45) rfl
   have q49 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q47 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q2) q48
   have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q45) rfl
   have q51 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q49 q50
   have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 6 q45) rfl
   have q53 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q51 q52
   have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 12 12 q45) rfl
   have q55 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q53 q54
   have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 24 1 q45) rfl
   have q57 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q55 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q2) q56
   have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 25 25 q45) rfl
   have q59 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q57 q58
   have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 50 50 q45) rfl
   have q61 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q59 q60
   have q62 := RankCircuits.Cash.Proof.preB q2 _ _ _ 100 100 q45
   have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 rfl
   have q64 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q61 q63
   have q65 := RankCircuits.Cash.Proof.preB q2 _ _ _ 200 200 q45
   have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 rfl
   have q67 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q64 q66
   have q68 := RankCircuits.Cash.Proof.preL q2 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q15 q16)
   have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 rfl
   let q70 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q41
   have q71 := @RankCircuits.Cash.Proof.ajs ℝ q15 q70 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q72 := Grains.Proof.invert _ _ _ _ _ q67 (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q3⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q14 rfl) q69 q71
   have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q45 rfl
   have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q41) (@Eq.refl Bool true)
   have q75 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q70
   have q76 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q70 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q70 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q70) q73 q74 q75
   have q78 := @RankCircuits.Cash.Proof.normAtom ℝ q15 ((s.mask.tag t).err)
   have q79 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q80 := RankCircuits.Cash.Proof.pre (s.mask.tag t).err 1 RankCircuits.Cash.Proof.eps
   have q81 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q80) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q26)
   have q82 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q78 (RankCircuits.Cash.Proof.normNeg _ _ _ q22 q79) q81
   have q83 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q82 (@we_port P E W B s t)
   have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q26) rfl
   have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q80) rfl
   have q86 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q84 q85 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 1 q36) (@Eq.refl Bool true)
   have q88 := RankCircuits.Cash.Proof.preR q2 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q80)
   have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 1 q88) (@Eq.refl Bool true)
   have q90 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q40) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 1 (RankCircuits.Cash.Proof.pre q2 400 q80)))
   have q91 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q87 q89 q90
   have q92 := RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q83 q86) q91
   have q94 := Grains.Proof.pre_pos _ 500 _ q13 Grains.Proof.eps_pos
   have q95 := @RankCircuits.Cash.Proof.epsL ℝ q15 (RankCircuits.Cash.Proof.pre q2 500 RankCircuits.Cash.Proof.eps)
   have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q95 rfl
   have q97 := RankCircuits.Cash.Proof.preB q2 _ _ _ 400 500 (@RankCircuits.Cash.Proof.epsR ℝ q15 q80)
   have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 1 q97) (@Eq.refl Bool true)
   let q99 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 500 RankCircuits.Cash.Proof.eps)
   let q100 := RankCircuits.Cash.Proof.pre q5 1 (RankCircuits.Cash.Proof.pre q2 900 q80)
   have q101 := @RankCircuits.Cash.Proof.aj ℝ q15 q99 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q100)
   have q102 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q96 q98 q101
   let q104 := q2 ^ 500
   let q105 := RankCircuits.Cash.Proof.pre q104⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q105) (@Eq.refl Bool true)
   have q107 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q15) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q104⁻¹)) q106
   have q108 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q15 1 q104) q107
   have q109 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q110 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q105) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q80)
   have q111 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q108 (RankCircuits.Cash.Proof.normNeg _ _ _ q78 q109) q110
   have q112 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q111 (Ready.err (ready n) h)
   have q113 := RankCircuits.Cash.Proof.preR q2 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q15 q80)
   have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q113 rfl
   have q115 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q105 RankCircuits.Cash.Proof.eps q105 500 (@RankCircuits.Cash.Proof.epsR ℝ q15 q105)
   have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q115 (@Eq.refl Bool true)
   let q117 := RankCircuits.Cash.Proof.pre q2 500 q105
   let q118 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q117
   have q119 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 500 q80)) q118
   have q120 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q114 q116 q119
   have q121 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q112 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q94 rfl) q120
   have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 7 7 q45) rfl
   have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 1 q45) rfl
   have q124 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q51 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q2) q123
   have q125 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q124 q122
   have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 14 1 q45) rfl
   have q127 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q125 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q2) q126
   have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 15 15 q45) rfl
   have q129 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q127 q128
   have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 30 1 q45) rfl
   have q131 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q129 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q2) q130
   have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 31 31 q45) rfl
   have q133 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q131 q132
   have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 62 62 q45) rfl
   have q135 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q133 q134
   have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 124 1 q45) rfl
   have q137 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q135 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q2) q136
   have q138 := RankCircuits.Cash.Proof.preB q2 _ _ _ 125 125 q45
   have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q138 rfl
   have q140 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q137 q139
   have q141 := RankCircuits.Cash.Proof.preB q2 _ _ _ 250 250 q45
   have q142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q141 rfl
   have q143 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q140 q142
   have q144 := RankCircuits.Cash.Proof.preL q2 _ _ _ 500 (@RankCircuits.Cash.Proof.epsL ℝ q15 q105)
   have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q144 rfl
   have q146 := @RankCircuits.Cash.Proof.ajs ℝ q15 q118 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q147 := Grains.Proof.invert q104 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 500 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q105) q118 (RankCircuits.Cash.Proof.node
     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q118) q143 (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q104⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q94 rfl) q145 q146
   have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q45 rfl
   have q149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q117) (@Eq.refl Bool true)
   have q150 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q117)
   have q151 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q148 q149 q150
   have q152 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q121 (RankCircuits.Cash.Proof.heqMul _ _ _ q147 q151) (@RankCircuits.Cash.Proof.both ℝ _ _ q118 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q117 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
   let q153 := RankCircuits.Cash.Proof.pre q5 1 (RankCircuits.Cash.Proof.pre q2 400 RankCircuits.Cash.Proof.eps)
   have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q153) (@Eq.refl Bool true)
   have q155 := RankCircuits.Cash.Proof.preB q2 _ _ _ 500 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q80)
   have q156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 1 q155) (@Eq.refl Bool true)
   let q157 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q153
   have q158 := @RankCircuits.Cash.Proof.aj ℝ q15 q157 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q100)
   have q159 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q154 q156 q158
   have q160 := Grains.Proof.pos (⟨2, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ q9 q14) rfl
   have q161 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q152 q160 q159
   have q163 := RankCircuits.Cash.Proof.preB q2 _ _ _ 400 100 q45
   have q164 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q163 rfl
   have q165 := @RankCircuits.Cash.Proof.epsR ℝ q15 (RankCircuits.Cash.Proof.pre q2 400 RankCircuits.Cash.Proof.eps)
   have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 1 q165) rfl
   let q167 := RankCircuits.Cash.Proof.pre q2 100 RankCircuits.Cash.Proof.eps
   have q168 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q167) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q23) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
     (RankCircuits.Cash.Proof.pre q2 400 RankCircuits.Cash.Proof.eps)) q99 q157 (RankCircuits.Cash.Proof.node q99 q157) q164 q166 (@RankCircuits.Cash.Proof.aj ℝ q15 q99 q157)
   have q170 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q11)) 0 100 _ 100 _ _ (Grains.Proof.nil q2) rfl
   have q171 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q9 q10) (Grains.Proof.head _ _ _ _ q11) 0 0 _ 100000000 RankCircuits.Cash.Proof.eps q167 q170 rfl
   have q172 := Grains.Proof.step _ _ _ q9 q10 0 0 _ 6400000000 RankCircuits.Cash.Proof.eps q167 q171 rfl
   have q173 := Grains.Proof.step _ _ _ q8 (@Grains.Proof.head _ q5 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 1 0 _ 204799999999 RankCircuits.Cash.Proof.eps q167 q172 rfl
   have q174 := Grains.Proof.step _ _ _ q7 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 6553599999968 q23 q167 q173 rfl
   have q175 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q6 0 0 _ 6553599999968 q23 q167 q174 rfl
   let q176 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q167
   have q177 := Grains.Proof.repay 1000000 6553599999968 13 q23 q167 (RankCircuits.Cash.Proof.node q176 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q23))
     (Grains.Proof.b_one 1000000 rfl) q175 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q178 := @RankCircuits.Cash.Proof.hpos ℝ q15 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q167) rfl
   have q180 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q23) rfl
   have q181 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q167) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q23)
   have q182 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q179 q180 q181
   have q183 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q177 q178 q182
   have q184 := Grains.Proof.pre_pos _ 100 _ q13 Grains.Proof.eps_pos
   have q185 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q184 rfl
   have q186 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 q167 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q187 := @RankCircuits.Cash.Proof.aj ℝ q15 q176 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q23)
   have q188 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q186 q187
   have q189 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q183 q185 q188
   have q191 := fun (q1 : ¬-(1 / q3) ≤ -(2 * q5 * we (port s t))) => have q35 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q34 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q44 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q35 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q14 rfl) q43 :); have q77 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q44
     (RankCircuits.Cash.Proof.heqMul _ _ _ q72 q76) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q70 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q41 _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q93 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q77 q92 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q40 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q103 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q93
     (Grains.Proof.pos (⟨1, 0, 0⟩) _ q94 rfl) q102 :); have q162 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q103 q161 (@RankCircuits.Cash.Proof.both ℝ _ q99 _ q157 _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q99 q157) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q100 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q169 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _
     (Grains.Proof.pos (⟨1, 0, 0⟩) _ q14 rfl) q162 q168 :); have q190 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q169 q189 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q176 _ _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q167 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q23 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q190 :)
   exact Classical.byContradiction q191)

theorem Near.appraise_all (n : s.Near x) (on : B.On pad.bag) :
    k * s.proceeds r x + pad.size * -(1 / (P.s.T : ℝ)^400) ≤
      (manifest r k pad).total (s.appraisal x) := by
  rw [manifest,SlotList.total_deck,nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  rw [← nsmul_eq_mul,← SlotList.total_const]
  exact SlotList.total_le (fun i => n.appraise (.inl (on _ (pad.slot_mem i))))

/-- Bill targeting full reference cargo, claim covering predicted proceeds up to small costs. -/
theorem Near.redeem (n : s.Near x) (hi : k ≤ P.s.T^30)
    {c} (due : k • r.lots ≤ c) (active : B.On c) (size : c.card ≤ P.s.T^40) :
    ∃ b : P.Bill, s.mask.Represents b.target c ∧ b.coupons.size ≤ P.s.T^50 ∧
      k * s.proceeds r x ≤ b.claim x.w + volume c / (P.s.G : ℝ)^64 + 1 := by
  obtain ⟨z,rfl⟩ := exists_add_of_le due
  obtain ⟨l,rfl⟩ := SlotList.bag_onto z
  have on := active.sub le_add_self
  have small : l.size ≤ P.s.T^40 :=
    l.card_bag.symm.trans_le ((Multiset.card_le_card le_add_self).trans size)
  let b := s.redeem r k l on
  have rep : s.mask.Represents b.target _ := s.redeem_rep r k l on
  have len : b.coupons.size ≤ _ := s.redeem_size r k l on hi small
  have price : (manifest r k l).total (s.appraisal x) ≤ b.claim x.w +
      (b.coupons.size * P.s.dust + b.ticket.src.vol / (P.s.G : ℝ)^64) :=
    x.sound.batch _ (coupons r k l on) _ ((s.frame rep active size).has n)
  rw [rep.vol] at price
  exact ⟨b,rep,len,by (set_option backward.isDefEq.respectTransparency false in
                       let q2 := DFunLike.coe volume (k • Book.Play.lots r + SlotList.bag l)
                       let q3 : ℝ := Nat.cast P.s.G
                       let q4 := q3 ^ 64
                       have q5 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                       have q6 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q5
                       have q7 := Grains.Proof.lower _ _ _ q6 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                       have q8 := Grains.Proof.lower _ _ _ q7 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q9 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q10 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q11 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q8 q9) (Grains.Proof.head _ _ _ _ q10)
                       have q12 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q10))
                       have q13 := Grains.Proof.pre_pos _ 40 _ q12 Grains.Proof.eps_pos
                       have q14 := Grains.Proof.pre_pos _ 128 _ (Grains.Proof.lower _ _ _ q8 q9) Grains.Proof.eps_pos
                       let q15 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                       have q16 := @RankCircuits.Cash.Proof.normAtom ℝ q15 (Nat.cast k)
                       have q17 := @RankCircuits.Cash.Proof.normAtom ℝ q15 (proceeds s r x)
                       have q18 := @RankCircuits.Cash.Proof.epsL ℝ q15 (RankCircuits.Cash.Proof.pre (proceeds s r x) 1 RankCircuits.Cash.Proof.eps)
                       have q19 := RankCircuits.Cash.Proof.preL (Nat.cast k) _ _ _ 1 q18
                       have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                       have q21 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q16 q17 q20
                       have q22 := @RankCircuits.Cash.Proof.normAtom ℝ q15 (Bill.claim b x.w)
                       let q23 := RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps
                       have q24 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q23)
                       have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 (@Eq.refl Bool true)
                       have q26 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q4⁻¹)) q25
                       have q27 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q15 q2 q4) q26
                       have q28 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q22 q27 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q29 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q28 (@RankCircuits.Cash.Proof.normOne ℝ q15) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                       have q30 := @RankCircuits.Cash.Proof.azl ℝ q15 RankCircuits.Cash.Proof.z
                       have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       let q32 := RankCircuits.Cash.Proof.pre (Bill.claim b x.w) 1 RankCircuits.Cash.Proof.eps
                       have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q34 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q31 q33 q30
                       let q35 := RankCircuits.Cash.Proof.pre q2 1 q23
                       have q36 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q37 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q34 q36 q30
                       have q38 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q21 (RankCircuits.Cash.Proof.normNeg _ _ _ q29 q37) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                       have q40 := Grains.Proof.pre_pos _ 64 _ (Grains.Proof.lower _ _ _ q8 q9) Grains.Proof.eps_pos
                       have q41 := @RankCircuits.Cash.Proof.epsL ℝ q15 (RankCircuits.Cash.Proof.pre q3 64 RankCircuits.Cash.Proof.eps)
                       have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q41 rfl
                       have q43 := RankCircuits.Cash.Proof.preR q3 _ _ _ 64 (@RankCircuits.Cash.Proof.epsR ℝ q15 q32)
                       have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q43 rfl
                       have q45 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                         (RankCircuits.Cash.Proof.pre q3 64 q32))
                       have q46 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q42 q44 q45
                       let q47 := RankCircuits.Cash.Proof.pre (Nat.cast k) 1 (RankCircuits.Cash.Proof.pre (proceeds s r x) 1 RankCircuits.Cash.Proof.eps)
                       have q48 := RankCircuits.Cash.Proof.preR q3 _ _ _ 64 (@RankCircuits.Cash.Proof.epsR ℝ q15 q47)
                       have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 (@Eq.refl Bool true)
                       have q50 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q35 RankCircuits.Cash.Proof.eps q35 64 (@RankCircuits.Cash.Proof.epsR ℝ q15 q35)
                       have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q50 (@Eq.refl Bool true)
                       let q52 := RankCircuits.Cash.Proof.pre q3 64 q35
                       have q53 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q47)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q52)
                       have q54 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q49 q51 q53
                       have q55 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q46 q54 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q57 := @RankCircuits.Cash.Proof.epsL ℝ q15 RankCircuits.Cash.Proof.eps
                       have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q57) rfl
                       have q59 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q58
                       have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q57) rfl
                       have q61 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q59 q60
                       have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 4 q57) rfl
                       have q63 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q61 q62
                       have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 8 8 q57) rfl
                       have q65 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q63 q64
                       have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 16 16 q57) rfl
                       have q67 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q65 q66
                       have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 32 32 q57) rfl
                       have q69 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q67 q68
                       have q70 := RankCircuits.Cash.Proof.preL q3 _ _ _ 64 (@RankCircuits.Cash.Proof.epsL ℝ q15 q23)
                       have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
                       have q72 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q23)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                       have q73 := Grains.Proof.invert _ _ _ _ _ q69 (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q4⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q40 rfl) q71 q72
                       have q74 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q23 RankCircuits.Cash.Proof.eps q23 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q23)
                       let q75 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                       have q76 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q23 q75 q35 64 q74
                       have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 (@Eq.refl Bool true)
                       have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q75) (@Eq.refl Bool true)
                       have q79 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q75) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q52)
                       have q80 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q78 q77 q79
                       have q82 := Grains.Proof.pre_pos _ 400 _ q12 Grains.Proof.eps_pos
                       let q83 := Scale.T P.s
                       let q84 : ℝ := Nat.cast q83
                       have q85 := @RankCircuits.Cash.Proof.epsL ℝ q15 (RankCircuits.Cash.Proof.pre q84 400 RankCircuits.Cash.Proof.eps)
                       have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 64 q85) rfl
                       have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q3 q32 _ _ 64 (@RankCircuits.Cash.Proof.preR ℝ _ q84 q32 _ q32 400
                         (@RankCircuits.Cash.Proof.epsR ℝ q15 q32))) rfl
                       let q88 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 (RankCircuits.Cash.Proof.pre q84 400 RankCircuits.Cash.Proof.eps))
                       let q89 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 (RankCircuits.Cash.Proof.pre q84 400 q32))
                       have q90 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q86 q87 (@RankCircuits.Cash.Proof.aj ℝ q15 q88 q89)
                       have q91 := @RankCircuits.Cash.Proof.preR ℝ _ q84 q75 RankCircuits.Cash.Proof.eps q75 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q75)
                       have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q91 (@Eq.refl Bool true)
                       have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q3 q47 _ _ 64 (@RankCircuits.Cash.Proof.preR ℝ _ q84 q47 _ q47 400
                         (@RankCircuits.Cash.Proof.epsR ℝ q15 q47))) rfl
                       let q94 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q84 400 q75)
                       let q95 := RankCircuits.Cash.Proof.pre q84 400 q47
                       let q96 := RankCircuits.Cash.Proof.pre q3 64 q95
                       have q97 := @RankCircuits.Cash.Proof.aj ℝ q15 q94 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q96)
                       have q98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q92 q93 q97
                       have q99 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q90 q98 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       let q101 : ℝ := Nat.cast (SlotList.size l)
                       let q102 := q84 ^ 400
                       let q103 := RankCircuits.Cash.Proof.pre q102⁻¹ 1 RankCircuits.Cash.Proof.eps
                       have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q103) (@Eq.refl Bool true)
                       have q105 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q15) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q102⁻¹)) q104
                       have q106 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q15 1 q102) q105
                       have q107 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q108 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q102) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q103) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q103) q106 q107
                       have q109 := RankCircuits.Cash.Proof.preL q101 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q103)
                       have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q109 (@Eq.refl Bool true)
                       have q111 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q101) q108 q110
                       have q112 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q21 q111 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                       have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       let q114 := RankCircuits.Cash.Proof.pre q101 1 q103
                       have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q114 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q116 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q115 q113 q30
                       have q117 := @RankCircuits.Cash.Proof.normAtom ℝ q15 (SlotList.total (manifest r k l) (appraisal s x))
                       let q118 := RankCircuits.Cash.Proof.pre (SlotList.total (manifest r k l) (appraisal s x)) 1 RankCircuits.Cash.Proof.eps
                       have q119 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q118) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q114) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q47))
                       have q120 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q117 (RankCircuits.Cash.Proof.normNeg _ _ _ q112 q116) q119
                       have q121 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q120 (appraise_all r k _ n on)
                       have q122 := RankCircuits.Cash.Proof.preR q84 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q47)
                       have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q122 rfl
                       have q124 := @RankCircuits.Cash.Proof.preR ℝ _ q84 q114 RankCircuits.Cash.Proof.eps q114 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q114)
                       have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q124 (@Eq.refl Bool true)
                       let q126 := RankCircuits.Cash.Proof.pre q84 400 q114
                       let q127 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q126
                       let q128 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q95
                       have q129 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q125 q123 (@RankCircuits.Cash.Proof.aj ℝ q15 q127 q128)
                       have q130 := @RankCircuits.Cash.Proof.preR ℝ _ q84 q118 RankCircuits.Cash.Proof.eps q118 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q118)
                       have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q130 (@Eq.refl Bool true)
                       let q132 := RankCircuits.Cash.Proof.pre q84 400 q118
                       let q133 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q132
                       have q134 := @RankCircuits.Cash.Proof.aj ℝ q15 q133 (RankCircuits.Cash.Proof.node q127 q128)
                       have q135 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q131 q129 q134
                       have q136 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q121 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q82 rfl) q135
                       have q137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q84 _ _ _ 2 1 q57) rfl
                       have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q84 _ _ _ 1 1 q57) rfl
                       have q139 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q84 _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q84)) q138
                       have q140 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q139 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q84) q137
                       have q141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q84 _ _ _ 3 3 q57) rfl
                       have q142 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q140 q141
                       have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q84 _ _ _ 6 6 q57) rfl
                       have q144 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q142 q143
                       have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q84 _ _ _ 12 12 q57) rfl
                       have q146 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q144 q145
                       have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q84 _ _ _ 24 1 q57) rfl
                       have q148 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q146 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q84) q147
                       have q149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q84 _ _ _ 25 25 q57) rfl
                       have q150 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q148 q149
                       have q151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q84 _ _ _ 50 50 q57) rfl
                       have q152 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q150 q151
                       have q153 := RankCircuits.Cash.Proof.preB q84 _ _ _ 100 100 q57
                       have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q153 rfl
                       have q155 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q152 q154
                       have q156 := RankCircuits.Cash.Proof.preB q84 _ _ _ 200 200 q57
                       have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q156 rfl
                       have q158 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q155 q157
                       have q159 := RankCircuits.Cash.Proof.preL q84 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q15 q103)
                       have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q159 rfl
                       have q161 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q84 400 q103)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                       have q162 := Grains.Proof.invert _ _ _ _ _ q158 (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q102⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q82 rfl) q160 q161
                       let q163 := RankCircuits.Cash.Proof.pre q101 1 RankCircuits.Cash.Proof.eps
                       have q164 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q163) rfl
                       have q165 := @RankCircuits.Cash.Proof.preR ℝ _ q101 q103 RankCircuits.Cash.Proof.eps q103 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q103)
                       have q166 := @RankCircuits.Cash.Proof.preL ℝ _ q84 q103 q163 q114 400 q165
                       have q167 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q166 (@Eq.refl Bool true)
                       have q168 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q164 q167 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                       have q169 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q126 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q170 := @RankCircuits.Cash.Proof.left0 ℝ _ q127 q128 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q126) RankCircuits.Cash.Proof.z q128 q169 (@RankCircuits.Cash.Proof.azl ℝ q15 q128)
                       let q171 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q163
                       have q172 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q170 (@RankCircuits.Cash.Proof.aj ℝ q15 q128 q171)
                       have q173 := @RankCircuits.Cash.Proof.aj ℝ q15 q133 (RankCircuits.Cash.Proof.node q128 q171)
                       have q174 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q172 q173
                       have q175 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q136 (RankCircuits.Cash.Proof.heqMul _ _ _ q162 q168) q174
                       have q176 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q95 RankCircuits.Cash.Proof.eps q95 64 (@RankCircuits.Cash.Proof.epsR ℝ q15 q95)
                       have q177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q176 (@Eq.refl Bool true)
                       have q178 := RankCircuits.Cash.Proof.preR q3 _ _ _ 64 (@RankCircuits.Cash.Proof.epsR ℝ q15 q163)
                       have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q178 rfl
                       let q180 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q96
                       let q181 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q163)
                       have q182 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q177 q179 (@RankCircuits.Cash.Proof.aj ℝ q15 q180 q181)
                       have q183 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q132 RankCircuits.Cash.Proof.eps q132 64 (@RankCircuits.Cash.Proof.epsR ℝ q15 q132)
                       have q184 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q183 (@Eq.refl Bool true)
                       let q185 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q132)
                       have q186 := @RankCircuits.Cash.Proof.aj ℝ q15 q185 (RankCircuits.Cash.Proof.node q180 q181)
                       have q187 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q184 q182 q186
                       have q188 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q175 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q40 rfl) q187
                       let q189 := RankCircuits.Cash.Proof.node q88 q185
                       have q190 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q15 q88 q185) (@RankCircuits.Cash.Proof.aj ℝ q15 q189 q89)
                       have q191 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q96 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q192 := @RankCircuits.Cash.Proof.left1 ℝ _ q94 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q96) q180 RankCircuits.Cash.Proof.z q94 q191 (@RankCircuits.Cash.Proof.azr ℝ q15 q94)
                       have q193 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q192 (@RankCircuits.Cash.Proof.aj ℝ q15 q94 q181)
                       have q194 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q189 q89) (RankCircuits.Cash.Proof.node q94 q181)
                       have q195 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q190 q193 q194
                       have q197 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head q84 _ 1000000 _ (@Grains.Proof.tail _ q84 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q10)))
                       have q198 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail q84 _ 1000000 _ (@Grains.Proof.tail _ q84 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q10)))
                       have q199 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail q84 _ 1000000 _ (@Grains.Proof.tail _ q84 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q10)))
                       have q200 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q197 q198) (Grains.Proof.head _ _ _ _ q199)
                       have q201 := Grains.Proof.pre_pos _ 1 _ q200 Grains.Proof.eps_pos
                       have q202 := Grains.Proof.pre_pos _ 64 _ (Grains.Proof.lower _ _ _ q8 q9) q201
                       let q203 := Scale.H P.s
                       let q204 := RankCircuits.Cash.Proof.pre q203 1 RankCircuits.Cash.Proof.eps
                       have q205 := RankCircuits.Cash.Proof.preL q84 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q15 q204)
                       have q206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 64 64 q205) (@Eq.refl Bool true)
                       have q207 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q3 q132 q204 _ 64 64 (@RankCircuits.Cash.Proof.preL ℝ _ q84 q118 q204 _ 400
                         (@RankCircuits.Cash.Proof.preR ℝ _ q203 q118 _ q118 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q118)))) rfl
                       have q208 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q206 q207 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                       have q209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q3 _ q204 _ 64 64 (@RankCircuits.Cash.Proof.preL ℝ _ q84 q32 q204 _ 400
                         (@RankCircuits.Cash.Proof.preR ℝ _ q203 q32 _ q32 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q32)))) rfl
                       have q210 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q208 q209 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q211 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 _ q204 _ 64 (@RankCircuits.Cash.Proof.preL ℝ _ q84 q75 q204 _ 400
                         (@RankCircuits.Cash.Proof.preR ℝ _ q203 q75 _ q75 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q75)))) rfl
                       have q212 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q3 q163 q204 _ 64 64 (@RankCircuits.Cash.Proof.preR ℝ _ q203 q163 _ q163 1
                         (@RankCircuits.Cash.Proof.epsR ℝ q15 q163))) rfl
                       let q213 := RankCircuits.Cash.Proof.pre q203 1 q75
                       let q214 := RankCircuits.Cash.Proof.pre q3 64 (RankCircuits.Cash.Proof.pre q84 400 q213)
                       let q215 := RankCircuits.Cash.Proof.pre q203 1 q163
                       let q216 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 128 q215)
                       have q217 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q214) q216
                       have q218 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q211 q212 q217
                       have q219 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q210 q218 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                       let q221 : ℝ := Nat.cast (SlotList.size b.coupons)
                       let q222 := RankCircuits.Cash.Proof.pre q203⁻¹ 1 RankCircuits.Cash.Proof.eps
                       have q223 := RankCircuits.Cash.Proof.preL q221 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q222)
                       have q224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q223 rfl
                       have q225 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q221) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q203⁻¹)) q224
                       have q226 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q225 (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q4) q26) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q227 := RankCircuits.Cash.Proof.normAdd _ (q221 * Scale.dust P.s + DFunLike.coe volume (k • Book.Play.lots r + SlotList.bag l) / q4) _ _ _ q22 q226 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q228 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q118 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       let q229 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q118
                       have q230 := @RankCircuits.Cash.Proof.normNeg ℝ _ (SlotList.total (manifest r k l) (appraisal s x)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q118) q229 q117 q228
                       let q231 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32
                       let q232 := RankCircuits.Cash.Proof.pre q221 1 q222
                       have q233 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q229 q231) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q232) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q35))
                       have q234 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q15 q231 q229) q233
                       have q235 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q227 q230 q234
                       have q236 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q235 price
                       have q237 := @RankCircuits.Cash.Proof.preR ℝ _ q203 q232 RankCircuits.Cash.Proof.eps q232 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q232)
                       have q238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q237 (@Eq.refl Bool true)
                       have q239 := RankCircuits.Cash.Proof.preR q203 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q35)
                       have q240 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q239 (@Eq.refl Bool true)
                       let q241 := RankCircuits.Cash.Proof.pre q203 1 q232
                       let q242 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q241
                       let q243 := RankCircuits.Cash.Proof.pre q203 1 q35
                       let q244 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q243
                       have q245 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q238 q240 (@RankCircuits.Cash.Proof.ajs ℝ q15 q242 q244)
                       have q246 := RankCircuits.Cash.Proof.preR q203 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q118)
                       have q247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q246 (@Eq.refl Bool true)
                       have q248 := RankCircuits.Cash.Proof.preR q203 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q32)
                       have q249 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q248 rfl
                       let q250 := RankCircuits.Cash.Proof.pre q203 1 q118
                       let q251 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q250
                       let q252 := RankCircuits.Cash.Proof.pre q203 1 q32
                       let q253 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q252
                       have q254 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q247 q249 (@RankCircuits.Cash.Proof.aj ℝ q15 q251 q253)
                       let q255 := RankCircuits.Cash.Proof.node q251 q253
                       have q256 := @RankCircuits.Cash.Proof.ajs ℝ q15 q255 (RankCircuits.Cash.Proof.node q244 q242)
                       have q257 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q254 q245 q256
                       have q258 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q236 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q201 rfl) q257
                       have q259 := RankCircuits.Cash.Proof.preR q221 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q222)
                       have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q203 _ _ _ 1 q259) (@Eq.refl Bool true)
                       let q261 := RankCircuits.Cash.Proof.pre q221 1 RankCircuits.Cash.Proof.eps
                       have q262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q261) (@Eq.refl Bool true)
                       let q263 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q261
                       have q264 := @RankCircuits.Cash.Proof.aj ℝ q15 q263 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q241)
                       have q265 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q262 q260 q264
                       have q266 := RankCircuits.Cash.Proof.preL q203 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q222)
                       have q267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q266 rfl
                       have q268 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q203 1 q222)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                       have q269 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q203) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q203⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q201 rfl) q267 q268
                       have q270 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q241 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q271 := @RankCircuits.Cash.Proof.right1 ℝ _ q263 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q241) q242 RankCircuits.Cash.Proof.z q263 q270 (@RankCircuits.Cash.Proof.azr ℝ q15 q263)
                       have q272 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q271 (@RankCircuits.Cash.Proof.aj ℝ q15 q244 q263)
                       have q273 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q244 q263) q255
                       have q274 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q272 q273
                       have q275 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q258 (RankCircuits.Cash.Proof.heqMul _ _ _ q269 q265) q274
                       have q276 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q243 RankCircuits.Cash.Proof.eps q243 64 (@RankCircuits.Cash.Proof.epsR ℝ q15 q243)
                       have q277 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q276 (@Eq.refl Bool true)
                       have q278 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q261 RankCircuits.Cash.Proof.eps q261 64 (@RankCircuits.Cash.Proof.epsR ℝ q15 q261)
                       have q279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q278 (@Eq.refl Bool true)
                       let q280 := RankCircuits.Cash.Proof.pre q3 64 q243
                       have q281 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q280) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q261))
                       have q282 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q277 q279 q281
                       have q283 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q250 RankCircuits.Cash.Proof.eps q250 64 (@RankCircuits.Cash.Proof.epsR ℝ q15 q250)
                       have q284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q283 (@Eq.refl Bool true)
                       have q285 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q252 RankCircuits.Cash.Proof.eps q252 64 (@RankCircuits.Cash.Proof.epsR ℝ q15 q252)
                       have q286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q285 (@Eq.refl Bool true)
                       have q287 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q250)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 64 q252))
                       have q288 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q284 q286 q287
                       have q289 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q282 q288 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q290 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q275 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q40 rfl) q289
                       have q291 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q213) (@Eq.refl Bool true)
                       have q292 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q23 q213 q243 64 (RankCircuits.Cash.Proof.preR q203 _ _ _ 1 q74)
                       have q293 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q292 (@Eq.refl Bool true)
                       have q294 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q213) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q280)
                       have q295 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q291 q293 q294
                       have q296 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q290 (RankCircuits.Cash.Proof.heqMul _ _ _ q73 q295) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                         (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q280 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                       have q297 := @RankCircuits.Cash.Proof.preR ℝ _ q84 q213 RankCircuits.Cash.Proof.eps q213 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q213)
                       have q298 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q213 (RankCircuits.Cash.Proof.pre q84 400 RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.pre q84 400 q213) 64 q297
                       have q299 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q298 (@Eq.refl Bool true)
                       have q300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q3 q261 _ _ 64 64 (@RankCircuits.Cash.Proof.preR ℝ _ q84 q261 _ q261 400
                         (@RankCircuits.Cash.Proof.epsR ℝ q15 q261))) rfl
                       let q301 := RankCircuits.Cash.Proof.pre q84 400 q261
                       let q302 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 128 q301)
                       have q303 := @RankCircuits.Cash.Proof.aj ℝ q15 q302 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q214)
                       have q304 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q300 q299 q303
                       have q305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q3 q250 _ _ 64 64 (@RankCircuits.Cash.Proof.preR ℝ _ q84 q250 _ q250 400
                         (@RankCircuits.Cash.Proof.epsR ℝ q15 q250))) rfl
                       have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q3 q252 _ _ 64 64 (@RankCircuits.Cash.Proof.preR ℝ _ q84 q252 _ q252 400
                         (@RankCircuits.Cash.Proof.epsR ℝ q15 q252))) rfl
                       let q307 := RankCircuits.Cash.Proof.pre q3 128 (RankCircuits.Cash.Proof.pre q84 400 q250)
                       let q308 := RankCircuits.Cash.Proof.pre q3 128 (RankCircuits.Cash.Proof.pre q84 400 q252)
                       have q309 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q307) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q308)
                       have q310 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q305 q306 q309
                       have q311 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q304 q310 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q312 := Grains.Proof.pre_pos _ 64 _ (Grains.Proof.lower _ _ _ q8 q9) q82
                       have q313 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q296 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q312 rfl) q311
                       have q314 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q214 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q315 := @RankCircuits.Cash.Proof.right1 ℝ _ q302 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q214) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q214) RankCircuits.Cash.Proof.z q302 q314
                         (@RankCircuits.Cash.Proof.azr ℝ q15 q302)
                       have q316 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q315 (@RankCircuits.Cash.Proof.aj ℝ q15 q216 q302)
                       have q317 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q308 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q318 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q307 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       let q319 := RankCircuits.Cash.Proof.pre q84 400 q204
                       let q320 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 128 q319)
                       have q321 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q318 (@RankCircuits.Cash.Proof.azl ℝ q15 q320)
                       have q322 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q321 q317 (@RankCircuits.Cash.Proof.azr ℝ q15 q320)
                       have q323 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q216 q302) q320
                       have q324 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q316 q322 q323
                       have q326 := @RankCircuits.Cash.Proof.preL ℝ _ q3 RankCircuits.Cash.Proof.eps q215 q215 128 (@RankCircuits.Cash.Proof.epsL ℝ q15 q215)
                       have q327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q326 (@Eq.refl Bool true)
                       have q328 := @RankCircuits.Cash.Proof.preL ℝ _ q3 RankCircuits.Cash.Proof.eps q301 q301 128 (@RankCircuits.Cash.Proof.epsL ℝ q15 q301)
                       have q329 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q328 (@Eq.refl Bool true)
                       have q330 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q327 q329 (@RankCircuits.Cash.Proof.aj ℝ q15 q216 q302)
                       have q331 := @RankCircuits.Cash.Proof.preL ℝ _ q3 RankCircuits.Cash.Proof.eps q319 q319 128 (@RankCircuits.Cash.Proof.epsL ℝ q15 q319)
                       have q332 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q331 (@Eq.refl Bool true)
                       have q333 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q330 q332 q323
                       have q335 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q84 _ _ _ 4 1 q57) rfl
                       have q336 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q84 _ _ _ 2 2 q57) rfl
                       have q337 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q139 q336
                       have q338 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q337 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q84) q335
                       have q339 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q84 _ _ _ 5 5 q57) rfl
                       have q340 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q338 q339
                       have q341 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q84 _ _ _ 10 10 q57) rfl
                       have q342 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q340 q341
                       have q343 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q84 _ _ _ 20 20 q57) rfl
                       have q344 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q342 q343
                       have q345 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q15 q83 40) q344
                       have q346 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q163 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q347 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q101) q346
                       have q348 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q84 40 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q163)
                       have q349 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q345 q347 q348
                       have q350 := @RankCircuits.Cash.Proof.sendCmp ℝ q15 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size l) (q83 ^ 40 :) small
                       have q351 := RankCircuits.Cash.Proof.certify _ _ _ _ q349 q350
                       have q352 := RankCircuits.Cash.Proof.preR q203 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q163)
                       have q353 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q352 rfl
                       have q354 := RankCircuits.Cash.Proof.preL q84 _ _ _ 40 (@RankCircuits.Cash.Proof.epsL ℝ q15 q204)
                       have q355 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q354 rfl
                       let q356 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q84 40 q204)
                       have q357 := @RankCircuits.Cash.Proof.ajs ℝ q15 q356 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q215)
                       have q358 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q355 q353 q357
                       have q359 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q351 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q201 rfl) q358
                       have q361 := RankCircuits.Cash.Proof.preB q84 _ _ _ 40 360 (@RankCircuits.Cash.Proof.epsL ℝ q15 q261)
                       have q362 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q361 rfl
                       have q363 := RankCircuits.Cash.Proof.preB q84 _ _ _ 40 360 (@RankCircuits.Cash.Proof.epsL ℝ q15 q204)
                       have q364 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q363 rfl
                       let q365 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q319
                       have q366 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q364 q355 (@RankCircuits.Cash.Proof.ajs ℝ q15 q365 q356)
                       have q367 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q301) (RankCircuits.Cash.Proof.node q356 q365)
                       have q368 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q362 q366 q367
                       have q370 := @RankCircuits.Cash.Proof.sendCmp ℝ q15 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size b.coupons) (q83 ^ 50 :) len
                       have q371 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q15 q83 50) q150
                       have q372 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q261 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q373 := @RankCircuits.Cash.Proof.normNeg ℝ _ q221 q263 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q261) (@RankCircuits.Cash.Proof.normAtom ℝ q15 q221) q372
                       have q374 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q84 50 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q261)
                       have q375 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q371 q373 q374
                       have q376 := RankCircuits.Cash.Proof.certify _ _ _ _ q375 q370
                       have q377 := Grains.Proof.pre_pos _ 360 _ q12 Grains.Proof.eps_pos
                       have q378 := RankCircuits.Cash.Proof.preB q84 _ _ _ 50 360 q57
                       have q379 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q378 rfl
                       have q380 := RankCircuits.Cash.Proof.preR q84 _ _ _ 360 (@RankCircuits.Cash.Proof.epsR ℝ q15 q261)
                       have q381 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q380 rfl
                       let q382 := RankCircuits.Cash.Proof.pre q84 410 RankCircuits.Cash.Proof.eps
                       have q383 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q382) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q84 360 q261))
                       have q384 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q379 q381 q383
                       have q385 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q376 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q377 rfl) q384
                       have q387 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q197 q198) (Grains.Proof.head _ _ _ _ q199) 1 1 _ 0 _ _ (Grains.Proof.nil q203) rfl
                       have q388 := Grains.Proof.step _ _ _ q197 q198 0 0 _ 0 q204 q204 q387 rfl
                       have q389 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head q84 _ 1000000 _ (@Grains.Proof.tail _ q84 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q10))) 0 0 _ 0 q204 q204 q388 rfl
                       have q390 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ q84 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q10)) 0 360 _ 360 q204 q204 q389 rfl
                       let q391 := RankCircuits.Cash.Proof.pre q84 360 q204
                       have q392 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q8 q9) (Grains.Proof.head _ _ _ _ q10) 0 0 _ 360000000 q204 q391 q390 rfl
                       have q393 := Grains.Proof.step _ _ _ q8 q9 0 0 _ 23040000000 q204 q391 q392 rfl
                       have q394 := Grains.Proof.step _ _ _ q7 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 737280000000 q204 q391 q393 rfl
                       have q395 := Grains.Proof.step _ _ _ q6 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 23592960000000 q204 q391 q394 rfl
                       have q396 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q5 0 0 _ 23592960000000 q204 q391 q395 rfl
                       let q397 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q391
                       have q398 := Grains.Proof.repay 1000000 23592960000000 13 q204 q391 (RankCircuits.Cash.Proof.node q397 (RankCircuits.Cash.Proof.leaf
                         ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q204)) (Grains.Proof.b_one 1000000 rfl) q396 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                       have q399 := @RankCircuits.Cash.Proof.hpos ℝ q15 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                       have q400 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q391) rfl
                       have q401 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q204) rfl
                       let q402 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q391
                       let q403 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q204
                       have q404 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q400 q401 (@RankCircuits.Cash.Proof.aj ℝ q15 q402 q403)
                       have q405 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q398 q399 q404
                       have q406 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q197 q198) (Grains.Proof.head _ _ _ _ q199) 0 1 _ 1 _ _ (Grains.Proof.nil q203) rfl
                       have q407 := Grains.Proof.step _ _ _ q197 q198 0 0 _ 1000000 RankCircuits.Cash.Proof.eps q204 q406 rfl
                       have q408 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head q84 _ 1000000 _ (@Grains.Proof.tail _ q84 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q10))) 0 0 _ 1000000000000 RankCircuits.Cash.Proof.eps q204 q407 rfl
                       have q409 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ q84 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q10)) 410 360 _ 999999999999999950 RankCircuits.Cash.Proof.eps q204 q408 rfl
                       have q410 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q8 q9) (Grains.Proof.head _ _ _ _ q10) 0 0 _ 999999999999999950000000 q382 q391 q409 rfl
                       have q411 := Grains.Proof.step _ _ _ q8 q9 0 0 _ 63999999999999996800000000 q382 q391 q410 rfl
                       have q412 := Grains.Proof.step _ _ _ q7 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                         (Scale.grain P.s))))) 0 0 _ 2047999999999999897600000000 q382 q391 q411 rfl
                       have q413 := Grains.Proof.step _ _ _ q6 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535999999999996723200000000 q382 q391 q412 rfl
                       have q414 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q5 0 0 _ 65535999999999996723200000000 q382 q391 q413 rfl
                       have q415 := Grains.Proof.repay 1000000 65535999999999996723200000000 13 q382 q391 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                         ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q382) q397) (Grains.Proof.b_one 1000000 rfl) q414 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q397)
                       have q416 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q382) rfl
                       let q417 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q382
                       have q418 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q416 q400 (@RankCircuits.Cash.Proof.aj ℝ q15 q417 q402)
                       have q419 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q415 q399 q418
                       have q420 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 q391 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                       let q421 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q391
                       have q422 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q420 (@RankCircuits.Cash.Proof.aj ℝ q15 q421 q403)
                       have q423 := @RankCircuits.Cash.Proof.aj ℝ q15 q417 (RankCircuits.Cash.Proof.node q421 q403)
                       have q424 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q422 q423
                       have q425 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q405 q419 q424
                       have q426 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _
                         (Grains.Proof.pre_pos _ 360 _ q12 q201) rfl
                       have q427 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 q391 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                         (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                       have q428 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q427 (@RankCircuits.Cash.Proof.aj ℝ q15 q397 q403)
                       have q429 := @RankCircuits.Cash.Proof.aj ℝ q15 q417 (RankCircuits.Cash.Proof.node q397 q403)
                       have q430 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q428 q429
                       have q431 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q425 q426 q430
                       have q433 := fun (q1 : ¬Nat.cast k * proceeds s r x ≤ Bill.claim b x.w + q2 / q4 + 1) => have q39 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q38
                         (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q56 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q39 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q40 rfl) q55 :);
                         have q81 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q56 (RankCircuits.Cash.Proof.heqMul _ _ _ q73 q80) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                         (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q52 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q100 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q81 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q82 rfl) q99 :);
                         have q196 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q100 q188 q195 :);
                         have q220 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q196 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q202 rfl) q219 :);
                         have q325 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q220 q313 q324 :); have q334 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _
                         (Grains.Proof.pos (⟨1, 0, 0⟩) _ q14 rfl) q325 q333 :); have q360 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q334 q359 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q356 _ _ _
                         (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q215 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q356)
                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q369 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q13 rfl) q360 q368 :);
                         have q386 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q369 q385 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
                         (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                         have q432 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q386 q431 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q417 _ _ _ _
                         (@RankCircuits.Cash.Proof.cLeaf ℝ _ q382 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q397 q403 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q391 _ _ (@Eq.refl Bool true))
                         (@RankCircuits.Cash.Proof.cLeaf ℝ _ q204 _ _ (@Eq.refl Bool true)) q30) q30) :); (RankCircuits.Cash.Proof.hfalse q432 :)
                       exact Classical.byContradiction q433)⟩

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
