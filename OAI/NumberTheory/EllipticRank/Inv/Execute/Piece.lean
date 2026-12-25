-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Inv.Execute.Split
public import OAI.NumberTheory.EllipticRank.Inv.Execute.Resets

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

variable (s)

/-- One-token reference bundle. -/
@[implicit_reducible] def port (t : P.C.Tok) : Bundle P.W t.shape :=
  .single P.W (s.mask.port t)

/-- Identity instruction for leftover cargo. -/
@[implicit_reducible] def carry (t : P.C.Tok) : P.Op :=
  .stub (s.port t) (s.port t)

/-- Reference split of fork. -/
@[implicit_reducible] def fork (f : P.C.Fork) : P.Op :=
  ⟨_,_,s.mask.portfolio f.input,s.port f.k,s.port f.i⟩

variable {fast : Bool}

/-- Job as reference instruction. -/
@[implicit_reducible] def job : B.Job fast → P.Op
  | .reset a b _ => .stub (s.mask.portfolio a) (s.mask.portfolio b)
  | .split f _ => s.fork f

theorem port_rep (t) : s.mask.Represents (s.port t) {t} :=
  (SlotList.bag_single _).trans (s.mask.load_singleton t).symm

theorem carry_act (t) : (s.carry t).Action s.mask {t} {t} :=
  Op.action_stub (s.port_rep _) (s.port_rep _)

theorem job_act (j : B.Job fast) :
    (s.job j).Action s.mask j.trade.input.bag j.trade.output.bag := by
  cases j with
  | reset a b => exact Op.action_stub (s.mask.represents a) (s.mask.represents b)
  | split f =>
    refine ⟨s.mask.represents f.input,?_⟩
    change ((s.port f.k).prod (s.port f.i)).l.bag =
      s.mask.load ((SlotList.single f.k).prod (.single f.i)).bag
    simp only [port,_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.port_seed, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_stub, _root_.OAI.NumberTheory.EllipticRank.Inv.Coupon.slots_saw, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Stamp.l_one, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.l_portfolio, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_copies, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_key, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_fuse, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_aux, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi,map_add,Mask.load_singleton]

variable {t : P.C.Tok}

theorem wr_port (t) : wr (s.port t) = (s.mask.tag t).rate := wr_single _
theorem we_port (t) : we (s.port t) = (s.mask.tag t).err := we_single _

variable {s} in
set_option maxHeartbeats 4000000 in
theorem Near.diag (n : s.Near x) (h : B.Visible t) :
    x.w.delta (s.port t) (s.port t) ≤
      t.shape.vol / (P.s.G : ℝ)^59 + 1 / (P.s.T : ℝ)^350 := by
  have d := n.ready.diag h
  change x.w.q.diff (s.port t) (s.port t) ≤ _ at d
  rw [delta,s.wr_port,s.we_port]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Db.diff x.w.q (port s t) (port s t)
   let q3 := (s.mask.tag t).rate
   let q4 := (s.mask.tag t).err
   let q5 := Shape.vol (Catalog.Tok.shape t)
   let q6 : ℝ := Nat.cast P.s.G
   let q7 := q6 ^ 59
   let q8 : ℝ := Nat.cast (Scale.T P.s)
   let q9 := q8 ^ 350
   have q10 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q11 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q10
   have q12 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q14 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q15 := Grains.Proof.pre_pos _ 60 _ (Grains.Proof.lower _ _ _ q13 q14) Grains.Proof.eps_pos
   let q16 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q17 := @RankCircuits.Cash.Proof.certify _ q16 RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q5) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@Shape.vol_nonneg P.g (Catalog.Tok.shape t))
   have q18 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q19 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.head _ _ _ _ q18)
   have q20 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail q6 _ 64 _ q18)) 500 500 _ 0 _ _ (Grains.Proof.nil q8) rfl
   let q21 := RankCircuits.Cash.Proof.pre q8 500 RankCircuits.Cash.Proof.eps
   have q22 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.head _ _ _ _ q18) 0 0 _ 0 q21 q21 q20 rfl
   have q23 := Grains.Proof.step _ _ _ q13 q14 0 1 _ 1 q21 q21 q22 rfl
   let q24 := RankCircuits.Cash.Proof.pre q6 1 q21
   have q25 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 32 q21 q24 q23 rfl
   have q26 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1024 q21 q24 q25 rfl
   have q27 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q10 0 0 _ 1024 q21 q24 q26 rfl
   let q28 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24
   have q29 := Grains.Proof.repay 1000000 1024 13 q21 q24 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q21) q28)
     (Grains.Proof.b_one 1000000 rfl) q27 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q30 := @RankCircuits.Cash.Proof.hpos ℝ q16 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q21) rfl
   have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@RankCircuits.Cash.Proof.epsR ℝ q16 q24) rfl
   let q33 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q21
   have q34 := @RankCircuits.Cash.Proof.aj ℝ q16 q33 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q24)
   have q35 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q31 q32 q34
   have q36 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q29 q30 q35
   have q37 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail q6 _ 64 _ q18))
   have q38 := Grains.Proof.pre_pos _ 500 _ q37 Grains.Proof.eps_pos
   have q39 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q13 q14) q38
   have q40 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q39 rfl
   have q41 := @RankCircuits.Cash.Proof.aLeaf ℝ q16 q24 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q42 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q41 (@RankCircuits.Cash.Proof.aj ℝ q16 q33 q28)
   have q43 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q36 q40 q42
   let q44 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
   have q45 := RankCircuits.Cash.Proof.preR q8 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q16 q44)
   have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q6 _ _ _ 1 q45) (@Eq.refl Bool true)
   have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q45 rfl
   let q48 := RankCircuits.Cash.Proof.pre q8 500 q44
   have q49 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q48) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 1 q48))
   have q50 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q47 q46 q49
   have q51 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q17 q43 q50
   have q52 := Grains.Proof.pre_pos _ 400 _ q37 Grains.Proof.eps_pos
   let q53 := q6 ^ 60
   let q54 := RankCircuits.Cash.Proof.pre q53⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q55 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q16 q54)
   have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q55 (@Eq.refl Bool true)
   have q57 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q5) (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q53⁻¹)) q56
   have q58 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q16 q5 q53) q57
   have q59 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) q58 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   let q60 := q8 ^ 400
   let q61 := RankCircuits.Cash.Proof.pre q60⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q61) (@Eq.refl Bool true)
   have q63 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q16) (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q60⁻¹)) q62
   have q64 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q16 1 q60) q63
   have q65 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q59 q64 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q66 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   have q67 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q68 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q2) q67
   let q69 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q61
   let q70 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q66
   let q71 := RankCircuits.Cash.Proof.pre q5 1 q54
   let q72 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   have q73 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q71) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q72)) (RankCircuits.Cash.Proof.node q69 q70)
   have q74 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q16 q69 q70) q73
   have q75 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q65 q68 q74
   have q76 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q75 d
   have q77 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q71 RankCircuits.Cash.Proof.eps q71 400 (@RankCircuits.Cash.Proof.epsR ℝ q16 q71)
   have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 (@Eq.refl Bool true)
   have q79 := RankCircuits.Cash.Proof.preR q8 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q16 q72)
   have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 rfl
   let q81 := RankCircuits.Cash.Proof.pre q8 400 q71
   let q82 := RankCircuits.Cash.Proof.pre q8 400 q72
   have q83 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q82)
   have q84 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q78 q80 q83
   have q85 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q61 RankCircuits.Cash.Proof.eps q61 400 (@RankCircuits.Cash.Proof.epsR ℝ q16 q61)
   have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 (@Eq.refl Bool true)
   have q87 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q66 RankCircuits.Cash.Proof.eps q66 400 (@RankCircuits.Cash.Proof.epsR ℝ q16 q66)
   have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q87 (@Eq.refl Bool true)
   let q89 := RankCircuits.Cash.Proof.pre q8 400 q61
   let q90 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q89
   let q91 := RankCircuits.Cash.Proof.pre q8 400 q66
   have q92 := @RankCircuits.Cash.Proof.aj ℝ q16 q90 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q91)
   have q93 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q86 q88 q92
   have q94 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q84 q93 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q95 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q76 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q52 rfl) q94
   have q96 := @RankCircuits.Cash.Proof.epsL ℝ q16 RankCircuits.Cash.Proof.eps
   have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 1 1 q96) rfl
   have q98 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q8 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q8)) q97
   have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 2 1 q96) rfl
   have q100 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q98 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q99
   have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 3 3 q96) rfl
   have q102 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q100 q101
   have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 6 6 q96) rfl
   have q104 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q102 q103
   have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 12 12 q96) rfl
   have q106 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q104 q105
   have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 24 1 q96) rfl
   have q108 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q106 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q107
   have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 25 25 q96) rfl
   have q110 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q108 q109
   have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 50 50 q96) rfl
   have q112 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q110 q111
   have q113 := RankCircuits.Cash.Proof.preB q8 _ _ _ 100 100 q96
   have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 rfl
   have q115 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q112 q114
   have q116 := RankCircuits.Cash.Proof.preB q8 _ _ _ 200 200 q96
   have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q116 rfl
   have q118 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q115 q117
   have q119 := RankCircuits.Cash.Proof.preL q8 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q16 q61)
   have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q119 rfl
   have q121 := @RankCircuits.Cash.Proof.ajs ℝ q16 q90 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   let q122 := RankCircuits.Cash.Proof.pre q8 400 RankCircuits.Cash.Proof.eps
   let q123 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q122
   have q124 := Grains.Proof.invert q60 q123 q69 q90 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q90) q118 (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q60⁻¹)) (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q52 rfl) q120 q121
   have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q96 rfl
   have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q89) (@Eq.refl Bool true)
   have q127 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q89)
   have q128 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q125 q126 q127
   have q129 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q95 (RankCircuits.Cash.Proof.heqMul _ _ _ q124 q128) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.left0 ℝ _ q90 _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q89 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q130 := RankCircuits.Cash.Proof.pre q6 60 RankCircuits.Cash.Proof.eps
   have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q130) rfl
   have q132 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q81 RankCircuits.Cash.Proof.eps q81 60 (@RankCircuits.Cash.Proof.epsR ℝ q16 q81)
   have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q132 (@Eq.refl Bool true)
   let q134 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q130
   let q135 := RankCircuits.Cash.Proof.pre q6 60 q81
   let q136 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q135
   have q137 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q131 q133 (@RankCircuits.Cash.Proof.aj ℝ q16 q134 q136)
   have q138 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q82 RankCircuits.Cash.Proof.eps q82 60 (@RankCircuits.Cash.Proof.epsR ℝ q16 q82)
   have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q138 (@Eq.refl Bool true)
   let q140 := RankCircuits.Cash.Proof.node q134 q136
   let q141 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 60 q82)
   have q142 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q137 q139 (@RankCircuits.Cash.Proof.aj ℝ q16 q140 q141)
   have q143 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q91 RankCircuits.Cash.Proof.eps q91 60 (@RankCircuits.Cash.Proof.epsR ℝ q16 q91)
   have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q143 (@Eq.refl Bool true)
   let q145 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 60 q91)
   have q146 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.node q140 q141) q145
   have q147 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q142 q144 q146
   have q148 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q129 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q147
   have q149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 2 1 q96) rfl
   have q150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 1 q96) rfl
   have q151 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q6 _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q6)) q150
   have q152 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q151 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q6) q149
   have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 3 3 q96) rfl
   have q154 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q152 q153
   have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 6 1 q96) rfl
   have q156 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q154 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q6) q155
   have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 7 7 q96) rfl
   have q158 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q156 q157
   have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 14 1 q96) rfl
   have q160 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q158 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q6) q159
   have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 15 15 q96) rfl
   have q162 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q160 q161
   have q163 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 30 30 q96) rfl
   have q164 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q162 q163
   have q165 := RankCircuits.Cash.Proof.preL q6 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q16 q54)
   have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q165 rfl
   have q167 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 60 q54)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q168 := Grains.Proof.invert _ _ _ _ _ q164 (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q53⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q166 q167
   have q169 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q54 RankCircuits.Cash.Proof.eps q54 1 (@RankCircuits.Cash.Proof.epsR ℝ q16 q54)
   have q170 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q54 q44 q71 400 q169
   let q171 := RankCircuits.Cash.Proof.pre q8 400 q44
   have q172 := @RankCircuits.Cash.Proof.preL ℝ _ q6 q54 q171 q81 60 q170
   have q173 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q172 rfl
   have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q171) (@Eq.refl Bool true)
   let q175 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q171
   let q176 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q135
   have q177 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q174 q173 (@RankCircuits.Cash.Proof.ajs ℝ q16 q175 q176)
   have q178 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q135 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q179 := @RankCircuits.Cash.Proof.left1 ℝ _ q134 q136 q176 RankCircuits.Cash.Proof.z q134 q178 (@RankCircuits.Cash.Proof.azr ℝ q16 q134)
   let q180 := RankCircuits.Cash.Proof.node q175 q141
   have q181 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q179 (@RankCircuits.Cash.Proof.ajs ℝ q16 q141 q175) (@RankCircuits.Cash.Proof.aj ℝ q16 q134 q180)
   have q182 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.node q134 q180) q145
   have q183 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q181 q182
   have q184 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q148 (RankCircuits.Cash.Proof.heqMul _ _ _ q168 q177) q183
   have q185 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q6 q171 _ _ 59 (@RankCircuits.Cash.Proof.preB ℝ _ q8 q44 _ q44 400 350
     (@RankCircuits.Cash.Proof.epsR ℝ q16 q44))) rfl
   have q186 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q6 q82 _ _ 60 59 (@RankCircuits.Cash.Proof.preB ℝ _ q8 q72 _ q72 400 350
     (@RankCircuits.Cash.Proof.epsR ℝ q16 q72))) rfl
   let q187 := RankCircuits.Cash.Proof.pre q8 750 q44
   let q188 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 59 q187)
   let q189 := RankCircuits.Cash.Proof.pre q6 119 (RankCircuits.Cash.Proof.pre q8 750 q72)
   let q190 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q189
   have q191 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q185 q186 (@RankCircuits.Cash.Proof.ajs ℝ q16 q188 q190)
   let q192 := RankCircuits.Cash.Proof.pre q8 350 RankCircuits.Cash.Proof.eps
   have q193 := RankCircuits.Cash.Proof.preB q6 _ _ _ 60 59 (@RankCircuits.Cash.Proof.epsL ℝ q16 q192)
   have q194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q193 rfl
   let q195 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 119 q192)
   let q196 := RankCircuits.Cash.Proof.node q190 q188
   have q197 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q194 q191 (@RankCircuits.Cash.Proof.aj ℝ q16 q195 q196)
   have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q6 q91 q192 _ 60 59 (@RankCircuits.Cash.Proof.preB ℝ _ q8 q66 _ q66 400 350
     (@RankCircuits.Cash.Proof.epsR ℝ q16 q66))) rfl
   let q199 := RankCircuits.Cash.Proof.pre q6 119 (RankCircuits.Cash.Proof.pre q8 750 q66)
   let q200 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q199
   have q201 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.node q195 q196) q200
   have q202 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q197 q198 q201
   have q203 := Grains.Proof.pre_pos _ 350 _ q37 Grains.Proof.eps_pos
   have q204 := Grains.Proof.pre_pos _ 59 _ (Grains.Proof.lower _ _ _ q13 q14) q203
   have q205 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q184 (Grains.Proof.pos (⟨2, 0, 0⟩) _ q204 rfl) q202
   have q206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q66) (@Eq.refl Bool true)
   let q207 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q66
   have q208 := @RankCircuits.Cash.Proof.normMul ℝ _ 2 q2 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q66) q207 (@RankCircuits.Cash.Proof.normNat ℝ q16 2)
     (@RankCircuits.Cash.Proof.normAtom ℝ q16 q2) q206
   have q209 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q210 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) q209
   have q211 := @RankCircuits.Cash.Proof.ajs ℝ q16 q207 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q72)
   have q212 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q208 q210 q211
   have q213 := @RankCircuits.Cash.Proof.aLeaf ℝ q16 q72 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q214 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q72
   have q215 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q213 (@RankCircuits.Cash.Proof.aj ℝ q16 q214 q207)
   have q216 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q212 q210 q215
   let q217 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
   have q218 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨2, 0, 0⟩) (⟨20, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q217) rfl
   have q219 := @RankCircuits.Cash.Proof.aLeaf ℝ q16 q217 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q220 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q16 q4) q219
   have q221 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q16 10) q220 q218
   let q222 := RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ q217
   have q223 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.node q222 q214) q207
   have q224 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q16 q214 q222) q223
   have q225 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q216 q221 q224
   let q226 := RankCircuits.Cash.Proof.pre q7⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q227 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q16 q226)
   have q228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q227 (@Eq.refl Bool true)
   have q229 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q5) (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q7⁻¹)) q228
   have q230 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q16 q5 q7) q229
   let q231 := RankCircuits.Cash.Proof.pre q9⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q232 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q231) (@Eq.refl Bool true)
   have q233 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q16) (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q9⁻¹)) q232
   have q234 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q16 1 q9) q233
   have q235 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q230 q234 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q236 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q231 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q237 := @RankCircuits.Cash.Proof.azl ℝ q16 RankCircuits.Cash.Proof.z
   let q238 := RankCircuits.Cash.Proof.pre q5 1 q226
   have q239 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q238 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q240 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q236 q239 q237
   have q241 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q225 (RankCircuits.Cash.Proof.normNeg _ _ _ q235 q240) (@RankCircuits.Cash.Proof.both ℝ _ _ q207 _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q222 q214 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q214 _) (@RankCircuits.Cash.Proof.aj ℝ _ q222 _)) (@RankCircuits.Cash.Proof.ajs ℝ _ q207 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q243 := RankCircuits.Cash.Proof.preR q8 _ _ _ 350 (@RankCircuits.Cash.Proof.epsR ℝ q16 q72)
   have q244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q243 rfl
   have q245 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q231 RankCircuits.Cash.Proof.eps q231 350 (@RankCircuits.Cash.Proof.epsR ℝ q16 q231)
   have q246 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q245 (@Eq.refl Bool true)
   let q247 := RankCircuits.Cash.Proof.pre q8 350 q72
   let q248 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q247
   let q249 := RankCircuits.Cash.Proof.pre q8 350 q231
   let q250 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q249
   have q251 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q244 q246 (@RankCircuits.Cash.Proof.aj ℝ q16 q248 q250)
   have q252 := RankCircuits.Cash.Proof.preR q8 _ _ _ 350 (@RankCircuits.Cash.Proof.epsR ℝ q16 q217)
   have q253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) q252 rfl
   let q254 := RankCircuits.Cash.Proof.pre q8 350 q217
   let q255 := RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ q254
   have q256 := @RankCircuits.Cash.Proof.aj ℝ q16 q255 (RankCircuits.Cash.Proof.node q248 q250)
   have q257 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q253 q251 q256
   have q258 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q238 RankCircuits.Cash.Proof.eps q238 350 (@RankCircuits.Cash.Proof.epsR ℝ q16 q238)
   have q259 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q258 (@Eq.refl Bool true)
   have q260 := RankCircuits.Cash.Proof.preR q8 _ _ _ 350 (@RankCircuits.Cash.Proof.epsR ℝ q16 q66)
   have q261 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q260 rfl
   let q262 := RankCircuits.Cash.Proof.pre q8 350 q238
   let q263 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q262
   let q264 := RankCircuits.Cash.Proof.pre q8 350 q66
   let q265 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q264
   have q266 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q259 q261 (@RankCircuits.Cash.Proof.ajs ℝ q16 q263 q265)
   have q267 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q257 q266 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 4 1 q96) rfl
   have q270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 2 2 q96) rfl
   have q271 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q98 q270
   have q272 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q271 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q269
   have q273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 5 5 q96) rfl
   have q274 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q272 q273
   have q275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 10 10 q96) rfl
   have q276 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q274 q275
   have q277 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 20 1 q96) rfl
   have q278 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q276 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q277
   have q279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 21 21 q96) rfl
   have q280 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q278 q279
   have q281 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 42 1 q96) rfl
   have q282 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q280 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q281
   have q283 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 43 43 q96) rfl
   have q284 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q282 q283
   have q285 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 86 1 q96) rfl
   have q286 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q284 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q285
   have q287 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 87 87 q96) rfl
   have q288 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q286 q287
   have q289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 174 1 q96) rfl
   have q290 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q288 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q289
   have q291 := RankCircuits.Cash.Proof.preB q8 _ _ _ 175 175 q96
   have q292 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q291 rfl
   have q293 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q290 q292
   have q294 := RankCircuits.Cash.Proof.preL q8 _ _ _ 350 (@RankCircuits.Cash.Proof.epsL ℝ q16 q231)
   have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q294 rfl
   let q296 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q249
   have q297 := @RankCircuits.Cash.Proof.ajs ℝ q16 q296 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q298 := Grains.Proof.invert _ _ _ _ _ q293 (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q9⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q203 rfl) q295 q297
   have q299 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q96 rfl
   have q300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q249) (@Eq.refl Bool true)
   have q301 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q296
   have q302 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q296 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q296 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q296) q299 q300 q301
   have q303 := @RankCircuits.Cash.Proof.ajs ℝ q16 q255 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q304 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q249 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q305 := @RankCircuits.Cash.Proof.left1 ℝ _ q248 q250 q296 RankCircuits.Cash.Proof.z q248 q304 (@RankCircuits.Cash.Proof.azr ℝ q16 q248)
   let q306 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q255
   have q307 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q303 q305 (@RankCircuits.Cash.Proof.aj ℝ q16 q306 q248)
   have q308 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.node q306 q248) (RankCircuits.Cash.Proof.node q265 q263)
   have q309 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q307 q308
   have q311 := Grains.Proof.pre_pos _ 59 _ (Grains.Proof.lower _ _ _ q13 q14) Grains.Proof.eps_pos
   have q312 := @RankCircuits.Cash.Proof.epsL ℝ q16 (RankCircuits.Cash.Proof.pre q6 59 RankCircuits.Cash.Proof.eps)
   have q313 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q312 rfl
   have q314 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q254 RankCircuits.Cash.Proof.eps q254 59 (@RankCircuits.Cash.Proof.epsR ℝ q16 q254)
   have q315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) q314 (@Eq.refl Bool true)
   let q316 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 59 RankCircuits.Cash.Proof.eps)
   let q317 := RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 59 q254)
   have q318 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q313 q315 (@RankCircuits.Cash.Proof.aj ℝ q16 q316 q317)
   have q319 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q247 RankCircuits.Cash.Proof.eps q247 59 (@RankCircuits.Cash.Proof.epsR ℝ q16 q247)
   have q320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q319 (@Eq.refl Bool true)
   let q321 := RankCircuits.Cash.Proof.node q316 q317
   let q322 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre q6 59 q247)
   have q323 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q318 q320 (@RankCircuits.Cash.Proof.aj ℝ q16 q321 q322)
   have q324 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q264 RankCircuits.Cash.Proof.eps q264 59 (@RankCircuits.Cash.Proof.epsR ℝ q16 q264)
   have q325 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q324 (@Eq.refl Bool true)
   have q326 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q262 RankCircuits.Cash.Proof.eps q262 59 (@RankCircuits.Cash.Proof.epsR ℝ q16 q262)
   have q327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q326 (@Eq.refl Bool true)
   let q328 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 59 q264)
   let q329 := RankCircuits.Cash.Proof.pre q6 59 q262
   let q330 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q329
   have q331 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q325 q327 (@RankCircuits.Cash.Proof.aj ℝ q16 q328 q330)
   have q332 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q323 q331 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q334 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 28 1 q96) rfl
   have q335 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 14 14 q96) rfl
   have q336 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q158 q335
   have q337 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q336 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q6) q334
   have q338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 29 29 q96) rfl
   have q339 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q337 q338
   have q340 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 58 1 q96) rfl
   have q341 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q339 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q6) q340
   have q342 := RankCircuits.Cash.Proof.preL q6 _ _ _ 59 (@RankCircuits.Cash.Proof.epsL ℝ q16 q226)
   have q343 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q342 rfl
   have q344 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 59 q226)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q345 := Grains.Proof.invert _ _ _ _ _ q341 (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q7⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q311 rfl) q343 q344
   have q346 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q226 RankCircuits.Cash.Proof.eps q226 1 (@RankCircuits.Cash.Proof.epsR ℝ q16 q226)
   have q347 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q226 q44 q238 350 q346
   let q348 := RankCircuits.Cash.Proof.pre q8 350 q44
   have q349 := @RankCircuits.Cash.Proof.preL ℝ _ q6 q226 q348 q262 59 q347
   have q350 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q349 rfl
   have q351 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q348) (@Eq.refl Bool true)
   let q352 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q348
   let q353 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q329
   have q354 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q351 q350 (@RankCircuits.Cash.Proof.ajs ℝ q16 q352 q353)
   have q355 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q329 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q356 := @RankCircuits.Cash.Proof.left1 ℝ _ q328 q330 q353 RankCircuits.Cash.Proof.z q328 q355 (@RankCircuits.Cash.Proof.azr ℝ q16 q328)
   have q357 := @RankCircuits.Cash.Proof.right0 ℝ _ q353 q352 (RankCircuits.Cash.Proof.node q328 q330) q328 (RankCircuits.Cash.Proof.node q328 q352) q356 (@RankCircuits.Cash.Proof.aj ℝ q16 q328 q352)
   have q358 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.node q328 q352) (RankCircuits.Cash.Proof.node q321 q322)
   have q359 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q357 q358
   have q361 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q6 q264 q122 _ 59 60 (@RankCircuits.Cash.Proof.preB ℝ _ q8 q66 _ q66 350 400
     (@RankCircuits.Cash.Proof.epsR ℝ q16 q66))) rfl
   have q362 := RankCircuits.Cash.Proof.preB q8 _ _ _ 350 400 (@RankCircuits.Cash.Proof.epsR ℝ q16 q44)
   have q363 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q6 _ _ _ 60 q362) rfl
   let q364 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q199
   let q365 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 60 q187)
   have q366 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q361 q363 (@RankCircuits.Cash.Proof.aj ℝ q16 q364 q365)
   have q367 := RankCircuits.Cash.Proof.preB q6 _ _ _ 59 60 (@RankCircuits.Cash.Proof.epsL ℝ q16 q122)
   have q368 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q367 rfl
   have q369 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q6 q254 q122 _ 59 60 (@RankCircuits.Cash.Proof.preB ℝ _ q8 q217 _ q217 350 400
     (@RankCircuits.Cash.Proof.epsR ℝ q16 q217))) rfl
   let q370 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 119 q122)
   let q371 := RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 119 (RankCircuits.Cash.Proof.pre q8 750 q217))
   have q372 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q368 q369 (@RankCircuits.Cash.Proof.aj ℝ q16 q370 q371)
   have q373 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q6 q247 q122 _ 59 60 (@RankCircuits.Cash.Proof.preB ℝ _ q8 q72 _ q72 350 400
     (@RankCircuits.Cash.Proof.epsR ℝ q16 q72))) rfl
   let q374 := RankCircuits.Cash.Proof.node q370 q371
   let q375 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q189
   have q376 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q372 q373 (@RankCircuits.Cash.Proof.aj ℝ q16 q374 q375)
   have q377 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q366 q376 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q378 := Grains.Proof.pre_pos _ 60 _ (Grains.Proof.lower _ _ _ q13 q14) q52
   have q380 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q199 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q381 := @RankCircuits.Cash.Proof.right0 ℝ _ q364 q365 q200 RankCircuits.Cash.Proof.z q365 q380 (@RankCircuits.Cash.Proof.azl ℝ q16 q365)
   have q382 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q189 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q383 := @RankCircuits.Cash.Proof.left0 ℝ _ q190 q188 q375 RankCircuits.Cash.Proof.z q188 q382 (@RankCircuits.Cash.Proof.azl ℝ q16 q188)
   let q384 := RankCircuits.Cash.Proof.node q374 q195
   have q385 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q16 q195 q374) q383 (@RankCircuits.Cash.Proof.aj ℝ q16 q384 q188)
   let q386 := RankCircuits.Cash.Proof.node q384 q188
   have q387 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q381 q385 (@RankCircuits.Cash.Proof.aj ℝ q16 q365 q386)
   have q389 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q6 q192 _ _ 59 60 (@RankCircuits.Cash.Proof.preB ℝ _ q8 _ q217 q217 350 400
     (@RankCircuits.Cash.Proof.epsL ℝ q16 q217))) rfl
   have q390 := RankCircuits.Cash.Proof.preB q6 _ _ _ 59 60 (RankCircuits.Cash.Proof.preB q8 _ _ _ 350 50 q96)
   have q391 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q390 rfl
   have q392 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q389 q391 (@RankCircuits.Cash.Proof.ajs ℝ q16 q371 q370)
   have q393 := RankCircuits.Cash.Proof.preB q6 _ _ _ 59 60 (@RankCircuits.Cash.Proof.epsR ℝ q16 q192)
   have q394 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q393 rfl
   have q395 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q392 q394 (@RankCircuits.Cash.Proof.aj ℝ q16 q374 q195)
   have q396 := RankCircuits.Cash.Proof.preB q8 _ _ _ 350 400 (@RankCircuits.Cash.Proof.epsL ℝ q16 q44)
   have q397 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preL q6 _ _ _ 59 q396) (@Eq.refl Bool true)
   have q398 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q395 q397 (@RankCircuits.Cash.Proof.aj ℝ q16 q384 q188)
   have q399 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 59 1 q396) rfl
   have q400 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q398 q399 (@RankCircuits.Cash.Proof.ajs ℝ q16 q386 q365)
   have q402 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q6 _ q21 _ 60 (@RankCircuits.Cash.Proof.preB ℝ _ q8 q217 _ q217 400 500
     (@RankCircuits.Cash.Proof.epsR ℝ q16 q217))) rfl
   have q403 := RankCircuits.Cash.Proof.preL q6 _ _ _ 60 (RankCircuits.Cash.Proof.preB q8 _ _ _ 50 500 q96)
   have q404 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q403 rfl
   let q405 := RankCircuits.Cash.Proof.pre q6 60 (RankCircuits.Cash.Proof.pre q8 900 q217)
   let q406 := RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ q405
   let q407 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 60 (RankCircuits.Cash.Proof.pre q8 550 RankCircuits.Cash.Proof.eps))
   have q408 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q402 q404 (@RankCircuits.Cash.Proof.ajs ℝ q16 q406 q407)
   have q409 := RankCircuits.Cash.Proof.preL q6 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q16 q21)
   have q410 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q409 rfl
   let q411 := RankCircuits.Cash.Proof.node q407 q406
   let q412 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 60 q21)
   have q413 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q408 q410 (@RankCircuits.Cash.Proof.aj ℝ q16 q411 q412)
   have q414 := RankCircuits.Cash.Proof.preB q8 _ _ _ 400 500 (@RankCircuits.Cash.Proof.epsR ℝ q16 q44)
   have q415 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q414 rfl
   let q416 := RankCircuits.Cash.Proof.node q411 q412
   let q417 := RankCircuits.Cash.Proof.pre q8 900 q44
   let q418 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q417
   have q419 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q413 q415 (@RankCircuits.Cash.Proof.aj ℝ q16 q416 q418)
   have q420 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q6 _ _ _ 1 q414) rfl
   let q421 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 1 q417)
   have q422 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.node q416 q418) q421
   have q423 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q419 q420 q422
   let q425 := q8 ^ 500
   let q426 := RankCircuits.Cash.Proof.pre q425⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q427 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q426) (@Eq.refl Bool true)
   have q428 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q16) (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q425⁻¹)) q427
   have q429 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q16 1 q425) q428
   have q430 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q217 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q431 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q4) q430
   let q432 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q426
   have q433 := @RankCircuits.Cash.Proof.ajs ℝ q16 q432 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q217)
   have q434 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q429 q431 q433
   have q435 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q434 (Ready.err (ready n) h)
   have q436 := RankCircuits.Cash.Proof.preR q8 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q16 q217)
   have q437 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q436 rfl
   have q438 := @RankCircuits.Cash.Proof.preR ℝ _ q8 q426 RankCircuits.Cash.Proof.eps q426 500 (@RankCircuits.Cash.Proof.epsR ℝ q16 q426)
   have q439 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q438 (@Eq.refl Bool true)
   let q440 := RankCircuits.Cash.Proof.pre q8 500 q426
   let q441 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q440
   have q442 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q8 500 q217)) q441
   have q443 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q437 q439 q442
   have q444 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q435 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q38 rfl) q443
   have q445 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 7 7 q96) rfl
   have q446 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 6 1 q96) rfl
   have q447 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q102 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q446
   have q448 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q447 q445
   have q449 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 14 1 q96) rfl
   have q450 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q448 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q449
   have q451 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 15 15 q96) rfl
   have q452 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q450 q451
   have q453 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 30 1 q96) rfl
   have q454 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q452 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q453
   have q455 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 31 31 q96) rfl
   have q456 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q454 q455
   have q457 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 62 62 q96) rfl
   have q458 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q456 q457
   have q459 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 124 1 q96) rfl
   have q460 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q458 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q8) q459
   have q461 := RankCircuits.Cash.Proof.preB q8 _ _ _ 125 125 q96
   have q462 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q461 rfl
   have q463 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q460 q462
   have q464 := RankCircuits.Cash.Proof.preB q8 _ _ _ 250 250 q96
   have q465 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q464 rfl
   have q466 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q463 q465
   have q467 := RankCircuits.Cash.Proof.preL q8 _ _ _ 500 (@RankCircuits.Cash.Proof.epsL ℝ q16 q426)
   have q468 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q467 rfl
   have q469 := @RankCircuits.Cash.Proof.ajs ℝ q16 q441 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q470 := Grains.Proof.invert q425 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21) q432 q441 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q441) q466
     (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q425⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q38 rfl) q468 q469
   have q471 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q440) (@Eq.refl Bool true)
   have q472 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q440)
   have q473 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q125 q471 q472
   have q474 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q444 (RankCircuits.Cash.Proof.heqMul _ _ _ q470 q473) (@RankCircuits.Cash.Proof.both ℝ _ _ q441 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q440 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
   let q475 := RankCircuits.Cash.Proof.pre q6 60 q122
   have q476 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q475) (@Eq.refl Bool true)
   have q477 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q6 _ q122 _ 60 (@RankCircuits.Cash.Proof.preB ℝ _ q8 q217 _ q217 500 400
     (@RankCircuits.Cash.Proof.epsR ℝ q16 q217))) rfl
   let q478 := RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ q475
   let q479 := RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ q405
   have q480 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q476 q477 (@RankCircuits.Cash.Proof.ajs ℝ q16 q478 q479)
   have q481 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q474 (Grains.Proof.pos (⟨20, 0, 0⟩) _ q378 rfl) q480
   have q482 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q405 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
   have q483 := @RankCircuits.Cash.Proof.left1 ℝ _ q407 q406 q479 RankCircuits.Cash.Proof.z q407 q482 (@RankCircuits.Cash.Proof.azr ℝ q16 q407)
   let q484 := RankCircuits.Cash.Proof.node q478 q412
   have q485 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q483 (@RankCircuits.Cash.Proof.ajs ℝ q16 q412 q478) (@RankCircuits.Cash.Proof.aj ℝ q16 q407 q484)
   let q486 := RankCircuits.Cash.Proof.node q407 q484
   have q487 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q485 (@RankCircuits.Cash.Proof.aj ℝ q16 q486 q418)
   let q488 := RankCircuits.Cash.Proof.node q486 q418
   have q489 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q487 (@RankCircuits.Cash.Proof.aj ℝ q16 q488 q421)
   have q491 := RankCircuits.Cash.Proof.preR q6 _ _ _ 60 (@RankCircuits.Cash.Proof.epsR ℝ q16 q122)
   have q492 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) q491 rfl
   have q493 := RankCircuits.Cash.Proof.preB q8 _ _ _ 400 100 q96
   have q494 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preR q6 _ _ _ 60 q493) rfl
   have q495 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q492 q494 (@RankCircuits.Cash.Proof.aj ℝ q16 q478 q412)
   have q496 := RankCircuits.Cash.Proof.preB q8 _ _ _ 400 150 q96
   have q497 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q6 _ _ _ 60 q496) rfl
   have q498 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q497 q495 (@RankCircuits.Cash.Proof.aj ℝ q16 q407 q484)
   have q499 := RankCircuits.Cash.Proof.preB q8 _ _ _ 400 500 (@RankCircuits.Cash.Proof.epsL ℝ q16 q44)
   have q500 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q499 rfl
   let q501 := RankCircuits.Cash.Proof.pre q8 150 RankCircuits.Cash.Proof.eps
   let q502 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 60 q501)
   let q503 := RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ q130
   let q504 := RankCircuits.Cash.Proof.pre q8 100 RankCircuits.Cash.Proof.eps
   let q505 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 60 q504)
   let q506 := RankCircuits.Cash.Proof.node q503 q505
   have q507 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.node q502 q506) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q48) q123 q486 q418 q488 q498 q500 (@RankCircuits.Cash.Proof.aj ℝ q16 q486 q418)
   have q508 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q6 _ _ _ 1 q499) rfl
   have q509 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q507 q508 (@RankCircuits.Cash.Proof.aj ℝ q16 q488 q421)
   have q512 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q130) rfl
   have q513 := RankCircuits.Cash.Proof.preL q6 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q16 q504)
   have q514 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q513 rfl
   have q515 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q512 q514 (@RankCircuits.Cash.Proof.aj ℝ q16 q503 q505)
   have q516 := RankCircuits.Cash.Proof.preL q6 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q16 q501)
   have q517 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q516 rfl
   have q518 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q515 q517 (@RankCircuits.Cash.Proof.ajs ℝ q16 q506 q502)
   have q520 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail q6 _ 64 _ q18)) 100 150 _ 50 _ _ (Grains.Proof.nil q8) rfl
   have q521 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.head _ _ _ _ q18) 0 0 _ 50000000 q504 q501 q520 rfl
   have q522 := Grains.Proof.step _ _ _ q13 q14 0 0 _ 3200000000 q504 q501 q521 rfl
   have q523 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 102400000000 q504 q501 q522 rfl
   have q524 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 3276800000000 q504 q501 q523 rfl
   have q525 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q10 0 0 _ 3276800000000 q504 q501 q524 rfl
   let q526 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q501
   have q527 := Grains.Proof.repay 1000000 3276800000000 13 q504 q501 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q504) q526)
     (Grains.Proof.b_one 1000000 rfl) q525 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q528 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q504) rfl
   have q529 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q501) rfl
   let q530 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q504
   have q531 := @RankCircuits.Cash.Proof.aj ℝ q16 q530 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q501)
   have q532 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q528 q529 q531
   have q533 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q527 q30 q532
   have q534 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail q6 _ 64 _ q18)) 0 150 _ 150 _ _ (Grains.Proof.nil q8) rfl
   have q535 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.head _ _ _ _ q18) 0 0 _ 150000000 RankCircuits.Cash.Proof.eps q501 q534 rfl
   have q536 := Grains.Proof.step _ _ _ q13 q14 0 0 _ 9600000000 RankCircuits.Cash.Proof.eps q501 q535 rfl
   have q537 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 307200000000 RankCircuits.Cash.Proof.eps q501 q536 rfl
   have q538 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 9830400000000 RankCircuits.Cash.Proof.eps q501 q537 rfl
   have q539 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q10 0 0 _ 9830400000000 RankCircuits.Cash.Proof.eps q501 q538 rfl
   have q540 := Grains.Proof.repay 1000000 9830400000000 13 RankCircuits.Cash.Proof.eps q501 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q526) (Grains.Proof.b_one 1000000 rfl) q539 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q526)
   have q541 := @RankCircuits.Cash.Proof.hpos ℝ q16 (⟨1, 0, 49999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q542 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 49999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 20, 0⟩) q96 rfl
   have q543 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 49999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 49999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@RankCircuits.Cash.Proof.epsR ℝ q16 q501) rfl
   have q544 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 49999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q501)
   have q545 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q542 q543 q544
   have q546 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q540 q541 q545
   have q547 := @RankCircuits.Cash.Proof.ajs ℝ q16 q530 (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ RankCircuits.Cash.Proof.eps)
   have q548 := @RankCircuits.Cash.Proof.aLeaf ℝ q16 q501 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 49999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨11, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   let q549 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ RankCircuits.Cash.Proof.eps) q530
   have q550 := @RankCircuits.Cash.Proof.aj ℝ q16 q549 (RankCircuits.Cash.Proof.leaf ⟨11, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q501)
   have q551 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q547 q548 q550
   have q552 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q533 q546 q551
   have q553 := Grains.Proof.pre_pos _ 150 _ q37 Grains.Proof.eps_pos
   have q554 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999989, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q553 rfl
   have q555 := @RankCircuits.Cash.Proof.aLeaf ℝ q16 q501 (⟨11, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999989, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q556 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q555 (@RankCircuits.Cash.Proof.aj ℝ q16 q549 q526)
   have q557 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q552 q554 q556
   have q559 := fun (q1 : ¬2 * q2 - q3 - q3 + 10 * (q4 + q4) ≤ q5 / q7 + 1 / q9) => have q242 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q241 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q268 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q242 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q203 rfl) q267 :); have q310 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q268
     (RankCircuits.Cash.Proof.heqMul _ _ _ q298 q302) q309 :); have q333 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q310 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q311 rfl) q332 :);
     have q360 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q333 (RankCircuits.Cash.Proof.heqMul _ _ _ q345 q354) q359 :); have q379 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q360
     (Grains.Proof.pos (⟨1, 0, 0⟩) _ q378 rfl) q377 :); have q388 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q205 q379 q387 :);
     have q401 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q204 rfl) q388 q400 :); have q424 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q401 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q38 rfl) q423 :);
     have q490 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q424 q481 q489 :); have q510 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q52 rfl) q490 q509 :); have q511 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q51 q510 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q48 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
     have q519 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q511 q518 :); have q558 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q519 q557
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ q549 q526 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q530 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q504 _ _
     (@Eq.refl Bool true)) q237) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q501 _ _ (@Eq.refl Bool true)) q237) :); (RankCircuits.Cash.Proof.hfalse q558 :)
   exact Classical.byContradiction q559)

/-- Reset net risk bounded above by discrepancy (projection free). -/
theorem priced_stub {α : Shape P.g} (a b : Bundle P.W α) (f : ℝ)
    (ha : ∀ {x : State W}, Ready B.toCabinet s.mask x ((P.s.T : ℝ)^300) → x.w.Has a.slots)
    (hf : ∀ {x}, s.Near x → x.w.delta a b ≤
      f + α.vol / (P.s.G : ℝ)^58 + 1 / (P.s.T : ℝ)^300) :
    s.Priced (.stub a b) f := by
  intro x y n r
  change x.w.risk a.stub b (.nil _) - 2 * y.w.q.proj a.stub ≤
    f + (α.prod (.empty _)).vol / _ + _
  rw [y.sound.proj_empty a.stub (ha r),mul_zero,sub_zero,Shape.vol_prod,Shape.vol_empty,add_zero]
  exact (x.sound.risk_stub a b (ha n.ready)).trans (hf n)

/-- Carry essentially free by diagonal absorption. -/
theorem priced_carry (h : B.Visible t) : s.Priced (s.carry t) 0 :=
  s.priced_stub _ _ _ (fun r => r.port h)
    (fun n => by (set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1
                  let q2 := delta qi1.w (port s t) (port s t)
                  let q3 := Shape.vol (Catalog.Tok.shape t)
                  let q4 : ℝ := Nat.cast P.s.G
                  let q5 := q4 ^ 58
                  let q6 : ℝ := Nat.cast (Scale.T P.s)
                  let q7 := q6 ^ 300
                  have q8 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                  have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q8
                  have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                  have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                  have q12 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                  have q13 := Grains.Proof.pre_pos _ 59 _ (Grains.Proof.lower _ _ _ q11 q12) Grains.Proof.eps_pos
                  let q14 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                  have q15 := @RankCircuits.Cash.Proof.certify _ q14 RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)
                    (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@Shape.vol_nonneg P.g (Catalog.Tok.shape t))
                  have q16 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                  have q17 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q11 q12) (Grains.Proof.head _ _ _ _ q16)
                  have q18 := Grains.Proof.step _ _ _ q17 (@Grains.Proof.head _ q6 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q16)) 350 350 _ 0 _ _ (Grains.Proof.nil q6) rfl
                  let q19 := RankCircuits.Cash.Proof.pre q6 350 RankCircuits.Cash.Proof.eps
                  have q20 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q11 q12) (Grains.Proof.head _ _ _ _ q16) 0 0 _ 0 q19 q19 q18 rfl
                  have q21 := Grains.Proof.step _ _ _ q11 q12 0 1 _ 1 q19 q19 q20 rfl
                  let q22 := RankCircuits.Cash.Proof.pre q4 1 q19
                  have q23 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 32 q19 q22 q21 rfl
                  have q24 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1024 q19 q22 q23 rfl
                  have q25 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q8 0 0 _ 1024 q19 q22 q24 rfl
                  let q26 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q22
                  have q27 := Grains.Proof.repay 1000000 1024 13 q19 q22 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q19) q26)
                    (Grains.Proof.b_one 1000000 rfl) q25 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                  have q28 := @RankCircuits.Cash.Proof.hpos ℝ q14 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                  have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                    (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q14 q19) rfl
                  have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                    (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q14 q22) rfl
                  let q31 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q19
                  have q32 := @RankCircuits.Cash.Proof.aj ℝ q14 q31 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q22)
                  have q33 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q29 q30 q32
                  have q34 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q27 q28 q33
                  have q35 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head _ q6 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q16))
                  have q36 := Grains.Proof.pre_pos _ 350 _ q35 Grains.Proof.eps_pos
                  have q37 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q11 q12) q36
                  have q38 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q37 rfl
                  have q39 := @RankCircuits.Cash.Proof.aLeaf ℝ q14 q22 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                    (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                  have q40 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q39 (@RankCircuits.Cash.Proof.aj ℝ q14 q31 q26)
                  have q41 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q34 q38 q40
                  let q42 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                  have q43 := RankCircuits.Cash.Proof.preR q6 _ _ _ 350 (@RankCircuits.Cash.Proof.epsR ℝ q14 q42)
                  have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q4 _ _ _ 1 q43) (@Eq.refl Bool true)
                  have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q43 rfl
                  let q46 := RankCircuits.Cash.Proof.pre q6 350 q42
                  let q47 := RankCircuits.Cash.Proof.pre q4 1 q46
                  have q48 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q46) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47)
                  have q49 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q45 q44 q48
                  have q50 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q15 q41 q49
                  let q51 := RankCircuits.Cash.Proof.pre q5⁻¹ 1 RankCircuits.Cash.Proof.eps
                  have q52 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q14 q51)
                  have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 (@Eq.refl Bool true)
                  have q54 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q14 q3) (@RankCircuits.Cash.Proof.normAtom ℝ q14 (q5⁻¹)) q53
                  have q55 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q14 q3 q5) q54
                  have q56 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q14) q55 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                  let q57 := RankCircuits.Cash.Proof.pre q7⁻¹ 1 RankCircuits.Cash.Proof.eps
                  have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q14 q57) (@Eq.refl Bool true)
                  have q59 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q14) (@RankCircuits.Cash.Proof.normAtom ℝ q14 (q7⁻¹)) q58
                  have q60 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q14 1 q7) q59
                  have q61 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q56 q60 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                  have q62 := @RankCircuits.Cash.Proof.cLeaf ℝ q14 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q63 := @RankCircuits.Cash.Proof.azl ℝ q14 RankCircuits.Cash.Proof.z
                  let q64 := RankCircuits.Cash.Proof.pre q3 1 q51
                  have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q14 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q66 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q62 q65 q63
                  have q67 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q14 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q61 q66) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
                    (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                  have q69 := Grains.Proof.pre_pos _ 300 _ q35 Grains.Proof.eps_pos
                  have q70 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q64 RankCircuits.Cash.Proof.eps q64 300 (@RankCircuits.Cash.Proof.epsR ℝ q14 q64)
                  have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q70 (@Eq.refl Bool true)
                  let q72 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                  have q73 := RankCircuits.Cash.Proof.preR q6 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q14 q72)
                  have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 (@Eq.refl Bool true)
                  let q75 := RankCircuits.Cash.Proof.pre q6 300 q64
                  let q76 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q75
                  let q77 := RankCircuits.Cash.Proof.pre q6 300 q72
                  let q78 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q77
                  have q79 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q71 q74 (@RankCircuits.Cash.Proof.aj ℝ q14 q76 q78)
                  have q80 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q57 RankCircuits.Cash.Proof.eps q57 300 (@RankCircuits.Cash.Proof.epsR ℝ q14 q57)
                  have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q80 (@Eq.refl Bool true)
                  let q82 := RankCircuits.Cash.Proof.pre q6 300 q57
                  have q83 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q82) (RankCircuits.Cash.Proof.node q76 q78)
                  have q84 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q81 q79 q83
                  have q86 := @RankCircuits.Cash.Proof.epsL ℝ q14 RankCircuits.Cash.Proof.eps
                  have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 1 q86) rfl
                  have q88 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q6 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q6)) q87
                  have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 2 2 q86) rfl
                  have q90 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q88 q89
                  have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 4 4 q86) rfl
                  have q92 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q90 q91
                  have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 8 1 q86) rfl
                  have q94 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q92 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q6) q93
                  have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 9 9 q86) rfl
                  have q96 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q94 q95
                  have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 18 18 q86) rfl
                  have q98 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q96 q97
                  have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 36 1 q86) rfl
                  have q100 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q98 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q6) q99
                  have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 37 37 q86) rfl
                  have q102 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q100 q101
                  have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 74 1 q86) rfl
                  have q104 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q102 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q6) q103
                  have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 75 75 q86) rfl
                  have q106 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q104 q105
                  have q107 := RankCircuits.Cash.Proof.preB q6 _ _ _ 150 150 q86
                  have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q107 rfl
                  have q109 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q106 q108
                  have q110 := RankCircuits.Cash.Proof.preL q6 _ _ _ 300 (@RankCircuits.Cash.Proof.epsL ℝ q14 q57)
                  have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q110 rfl
                  let q112 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q82
                  have q113 := @RankCircuits.Cash.Proof.ajs ℝ q14 q112 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                  have q114 := Grains.Proof.invert _ _ _ _ _ q109 (@RankCircuits.Cash.Proof.normAtom ℝ q14 (q7⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q69 rfl) q111 q113
                  have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q86 rfl
                  have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q14 q82) (@Eq.refl Bool true)
                  have q117 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q112
                  have q118 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q112 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                    ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q112 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q112) q115 q116 q117
                  have q120 := Grains.Proof.pre_pos _ 58 _ (Grains.Proof.lower _ _ _ q11 q12) Grains.Proof.eps_pos
                  have q121 := @RankCircuits.Cash.Proof.epsL ℝ q14 (RankCircuits.Cash.Proof.pre q4 58 RankCircuits.Cash.Proof.eps)
                  have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q121 rfl
                  have q123 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q75 RankCircuits.Cash.Proof.eps q75 58 (@RankCircuits.Cash.Proof.epsR ℝ q14 q75)
                  have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q123 (@Eq.refl Bool true)
                  have q125 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q77 RankCircuits.Cash.Proof.eps q77 58 (@RankCircuits.Cash.Proof.epsR ℝ q14 q77)
                  have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q125 (@Eq.refl Bool true)
                  let q127 := RankCircuits.Cash.Proof.pre q4 58 q75
                  have q128 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q127) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 58 q77))
                  have q129 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q124 q126 q128
                  have q130 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q122 q129 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                  have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 1 q86) rfl
                  have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q86) rfl
                  have q134 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q4 _ (@RankCircuits.Cash.Proof.normAtom ℝ q14 q4)) q133
                  have q135 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q134 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q4) q132
                  have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 3 3 q86) rfl
                  have q137 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q135 q136
                  have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 6 1 q86) rfl
                  have q139 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q137 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q4) q138
                  have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 7 7 q86) rfl
                  have q141 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q139 q140
                  have q142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 14 14 q86) rfl
                  have q143 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q141 q142
                  have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 28 1 q86) rfl
                  have q145 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q143 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q4) q144
                  have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 29 29 q86) rfl
                  have q147 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q145 q146
                  have q148 := RankCircuits.Cash.Proof.preL q4 _ _ _ 58 (@RankCircuits.Cash.Proof.epsL ℝ q14 q51)
                  have q149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q148 rfl
                  have q150 := @RankCircuits.Cash.Proof.ajs ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 58 q51)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                  have q151 := Grains.Proof.invert _ _ _ _ _ q147 (@RankCircuits.Cash.Proof.normAtom ℝ q14 (q5⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q120 rfl) q149 q150
                  have q152 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q51 RankCircuits.Cash.Proof.eps q51 1 (@RankCircuits.Cash.Proof.epsR ℝ q14 q51)
                  have q153 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q51 q42 q64 300 q152
                  let q154 := RankCircuits.Cash.Proof.pre q6 300 q42
                  have q155 := @RankCircuits.Cash.Proof.preL ℝ _ q4 q51 q154 q75 58 q153
                  have q156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q155 rfl
                  have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q14 q154) (@Eq.refl Bool true)
                  have q158 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q154) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q127)
                  have q159 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q157 q156 q158
                  have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q4 q154 q19 _ 59 (@RankCircuits.Cash.Proof.preB ℝ _ q6 q42 _ q42 300 350
                    (@RankCircuits.Cash.Proof.epsR ℝ q14 q42))) rfl
                  have q162 := RankCircuits.Cash.Proof.preB q4 _ _ _ 58 59 (@RankCircuits.Cash.Proof.epsL ℝ q14 q19)
                  have q163 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q162 rfl
                  let q164 := RankCircuits.Cash.Proof.pre q6 650 q42
                  let q165 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 59 q164)
                  let q166 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 117 q19)
                  have q167 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q161 q163 (@RankCircuits.Cash.Proof.aj ℝ q14 q165 q166)
                  have q168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q4 q77 q19 _ 58 59 (@RankCircuits.Cash.Proof.preB ℝ _ q6 q72 _ q72 300 350
                    (@RankCircuits.Cash.Proof.epsR ℝ q14 q72))) rfl
                  let q169 := RankCircuits.Cash.Proof.pre q4 117 (RankCircuits.Cash.Proof.pre q6 650 q72)
                  have q170 := @RankCircuits.Cash.Proof.ajs ℝ q14 (RankCircuits.Cash.Proof.node q165 q166) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q169)
                  have q171 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q167 q168 q170
                  have q172 := Grains.Proof.pre_pos _ 59 _ (Grains.Proof.lower _ _ _ q11 q12) q36
                  let q174 := q4 ^ 59
                  let q175 := RankCircuits.Cash.Proof.pre q174⁻¹ 1 RankCircuits.Cash.Proof.eps
                  have q176 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q14 q175)
                  have q177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q176 (@Eq.refl Bool true)
                  have q178 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q14 q3) (@RankCircuits.Cash.Proof.normAtom ℝ q14 (q174⁻¹)) q177
                  have q179 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q14 q3 q174) q178
                  let q180 := q6 ^ 350
                  let q181 := RankCircuits.Cash.Proof.pre q180⁻¹ 1 RankCircuits.Cash.Proof.eps
                  have q182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q14 q181) (@Eq.refl Bool true)
                  have q183 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q14) (@RankCircuits.Cash.Proof.normAtom ℝ q14 (q180⁻¹)) q182
                  have q184 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q14 1 q180) q183
                  have q185 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q179 q184 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                  have q186 := @RankCircuits.Cash.Proof.cLeaf ℝ q14 q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q187 := @RankCircuits.Cash.Proof.normNeg ℝ _ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q72) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q72) (@RankCircuits.Cash.Proof.normAtom ℝ q14 q2) q186
                  let q188 := RankCircuits.Cash.Proof.pre q3 1 q175
                  have q189 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q188) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q181)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q72)
                  have q190 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q185 q187 q189
                  have q191 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q190 (Near.diag n h)
                  have q192 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q188 RankCircuits.Cash.Proof.eps q188 350 (@RankCircuits.Cash.Proof.epsR ℝ q14 q188)
                  have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q192 (@Eq.refl Bool true)
                  have q194 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q181 RankCircuits.Cash.Proof.eps q181 350 (@RankCircuits.Cash.Proof.epsR ℝ q14 q181)
                  have q195 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q194 (@Eq.refl Bool true)
                  let q196 := RankCircuits.Cash.Proof.pre q6 350 q188
                  let q197 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q196
                  let q198 := RankCircuits.Cash.Proof.pre q6 350 q181
                  let q199 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q198
                  have q200 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q193 q195 (@RankCircuits.Cash.Proof.ajs ℝ q14 q197 q199)
                  have q201 := RankCircuits.Cash.Proof.preR q6 _ _ _ 350 (@RankCircuits.Cash.Proof.epsR ℝ q14 q72)
                  have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q201 rfl
                  let q203 := RankCircuits.Cash.Proof.pre q6 350 q72
                  let q204 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q203
                  have q205 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.node q199 q197) q204
                  have q206 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q200 q202 q205
                  have q207 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q191 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q36 rfl) q206
                  have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 5 5 q86) rfl
                  have q209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 4 1 q86) rfl
                  have q210 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q90 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q6) q209
                  have q211 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q210 q208
                  have q212 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 10 10 q86) rfl
                  have q213 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q211 q212
                  have q214 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 20 1 q86) rfl
                  have q215 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q213 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q6) q214
                  have q216 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 21 21 q86) rfl
                  have q217 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q215 q216
                  have q218 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 42 1 q86) rfl
                  have q219 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q217 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q6) q218
                  have q220 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 43 43 q86) rfl
                  have q221 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q219 q220
                  have q222 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 86 1 q86) rfl
                  have q223 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q221 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q6) q222
                  have q224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 87 87 q86) rfl
                  have q225 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q223 q224
                  have q226 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 174 1 q86) rfl
                  have q227 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q225 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q6) q226
                  have q228 := RankCircuits.Cash.Proof.preB q6 _ _ _ 175 175 q86
                  have q229 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q228 rfl
                  have q230 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q227 q229
                  have q231 := RankCircuits.Cash.Proof.preL q6 _ _ _ 350 (@RankCircuits.Cash.Proof.epsL ℝ q14 q181)
                  have q232 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q231 rfl
                  have q233 := @RankCircuits.Cash.Proof.ajs ℝ q14 q199 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                  have q234 := Grains.Proof.invert q180 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q181) q199 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                    ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q199) q230 (@RankCircuits.Cash.Proof.normAtom ℝ q14 (q180⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q36 rfl) q232 q233
                  have q235 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q86 rfl
                  have q236 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q14 q198) (@Eq.refl Bool true)
                  have q237 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q198)
                  have q238 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q235 q236 q237
                  have q239 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q197
                  have q240 := @RankCircuits.Cash.Proof.cLeaf ℝ q14 q198 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q241 := @RankCircuits.Cash.Proof.azr ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                  have q242 := @RankCircuits.Cash.Proof.right1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q198) q199 RankCircuits.Cash.Proof.z
                    (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q240 q241
                  have q243 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q242 q239
                  have q244 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q197) q204
                  have q245 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q243 q244
                  have q246 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q207 (RankCircuits.Cash.Proof.heqMul _ _ _ q234 q238) q245
                  let q247 := RankCircuits.Cash.Proof.pre q4 59 RankCircuits.Cash.Proof.eps
                  have q248 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q14 q247) rfl
                  have q249 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q196 RankCircuits.Cash.Proof.eps q196 59 (@RankCircuits.Cash.Proof.epsR ℝ q14 q196)
                  have q250 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q249 (@Eq.refl Bool true)
                  let q251 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q247
                  let q252 := RankCircuits.Cash.Proof.pre q4 59 q196
                  let q253 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q252
                  have q254 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q248 q250 (@RankCircuits.Cash.Proof.ajs ℝ q14 q251 q253)
                  have q255 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q203 RankCircuits.Cash.Proof.eps q203 59 (@RankCircuits.Cash.Proof.epsR ℝ q14 q203)
                  have q256 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q255 (@Eq.refl Bool true)
                  have q257 := @RankCircuits.Cash.Proof.ajs ℝ q14 (RankCircuits.Cash.Proof.node q253 q251) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 59 q203))
                  have q258 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q254 q256 q257
                  have q259 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q246 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q13 rfl) q258
                  have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 58 1 q86) rfl
                  have q261 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q147 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q4) q260
                  have q262 := RankCircuits.Cash.Proof.preL q4 _ _ _ 59 (@RankCircuits.Cash.Proof.epsL ℝ q14 q175)
                  have q263 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q262 rfl
                  have q264 := @RankCircuits.Cash.Proof.ajs ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 59 q175)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                  have q265 := Grains.Proof.invert _ _ _ _ _ q261 (@RankCircuits.Cash.Proof.normAtom ℝ q14 (q174⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q13 rfl) q263 q264
                  have q266 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q14 q46) (@Eq.refl Bool true)
                  have q267 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q175 RankCircuits.Cash.Proof.eps q175 1 (@RankCircuits.Cash.Proof.epsR ℝ q14 q175)
                  have q268 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q175 q42 q188 350 q267
                  have q269 := @RankCircuits.Cash.Proof.preL ℝ _ q4 q175 q46 q196 59 q268
                  have q270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q269 rfl
                  have q271 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q46) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q252)
                  have q272 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q266 q270 q271
                  have q273 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q259 (RankCircuits.Cash.Proof.heqMul _ _ _ q265 q272) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ q251 _
                    (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.left0 ℝ _ q253 q251 _ _ q251 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q252 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q251))
                    (@RankCircuits.Cash.Proof.aj ℝ _ _ q251))
                  have q274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q4 q203 _ _ 59 58 (@RankCircuits.Cash.Proof.preB ℝ _ q6 q72 _ q72 350 300
                    (@RankCircuits.Cash.Proof.epsR ℝ q14 q72))) rfl
                  have q275 := RankCircuits.Cash.Proof.preB q6 _ _ _ 350 300 (@RankCircuits.Cash.Proof.epsR ℝ q14 q42)
                  have q276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q4 _ _ _ 58 q275) rfl
                  let q277 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q169
                  let q278 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 58 q164)
                  have q279 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q274 q276 (@RankCircuits.Cash.Proof.ajs ℝ q14 q277 q278)
                  let q280 := RankCircuits.Cash.Proof.pre q6 300 RankCircuits.Cash.Proof.eps
                  have q281 := RankCircuits.Cash.Proof.preB q4 _ _ _ 59 58 (@RankCircuits.Cash.Proof.epsL ℝ q14 q280)
                  have q282 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q281 rfl
                  let q283 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 117 q280)
                  have q284 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.node q278 q277) q283
                  have q285 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q279 q282 q284
                  have q286 := Grains.Proof.pre_pos _ 58 _ (Grains.Proof.lower _ _ _ q11 q12) q69
                  have q287 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q273 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q286 rfl) q285
                  have q289 := RankCircuits.Cash.Proof.preB q6 _ _ _ 300 350 (@RankCircuits.Cash.Proof.epsL ℝ q14 q42)
                  have q290 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q4 _ _ _ 58 q289) (@Eq.refl Bool true)
                  have q291 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 58 1 q289) rfl
                  have q292 := RankCircuits.Cash.Proof.preB q4 _ _ _ 58 59 (@RankCircuits.Cash.Proof.epsR ℝ q14 q280)
                  have q293 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q292 rfl
                  have q294 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q291 q293 (@RankCircuits.Cash.Proof.aj ℝ q14 q165 q283)
                  have q295 := RankCircuits.Cash.Proof.preB q4 _ _ _ 58 59 (RankCircuits.Cash.Proof.preB q6 _ _ _ 300 50 q86)
                  have q296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q295 rfl
                  have q297 := @RankCircuits.Cash.Proof.ajs ℝ q14 q166 (RankCircuits.Cash.Proof.node q165 q283)
                  have q298 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q296 q294 q297
                  have q299 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q290 q298 (@RankCircuits.Cash.Proof.aj ℝ _ q278 _)
                  have q301 := @RankCircuits.Cash.Proof.cLeaf ℝ q14 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q302 := @RankCircuits.Cash.Proof.cLeaf ℝ q14 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q303 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q47) q251 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47) RankCircuits.Cash.Proof.z q251 q302 (@RankCircuits.Cash.Proof.azl ℝ q14 q251)
                  let q304 := RankCircuits.Cash.Proof.pre q6 50 RankCircuits.Cash.Proof.eps
                  let q305 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 59 q304)
                  have q306 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q303 (@RankCircuits.Cash.Proof.aj ℝ q14 q305 q251)
                  have q307 := @RankCircuits.Cash.Proof.azl ℝ q14 (RankCircuits.Cash.Proof.node q305 q251)
                  have q308 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q301 q306 q307
                  have q310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q14 q247) rfl
                  have q311 := RankCircuits.Cash.Proof.preL q4 _ _ _ 59 (@RankCircuits.Cash.Proof.epsL ℝ q14 q304)
                  have q312 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q311 rfl
                  have q313 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q310 q312 (@RankCircuits.Cash.Proof.ajs ℝ q14 q251 q305)
                  have q315 := Grains.Proof.step _ _ _ q17 (@Grains.Proof.head _ q6 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q16)) 0 50 _ 50 _ _ (Grains.Proof.nil q6) rfl
                  have q316 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q11 q12) (Grains.Proof.head _ _ _ _ q16) 0 0 _ 50000000 RankCircuits.Cash.Proof.eps q304 q315 rfl
                  have q317 := Grains.Proof.step _ _ _ q11 q12 0 0 _ 3200000000 RankCircuits.Cash.Proof.eps q304 q316 rfl
                  have q318 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                    (Scale.grain P.s))))) 0 0 _ 102400000000 RankCircuits.Cash.Proof.eps q304 q317 rfl
                  have q319 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 3276800000000 RankCircuits.Cash.Proof.eps q304 q318 rfl
                  have q320 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q8 0 0 _ 3276800000000 RankCircuits.Cash.Proof.eps q304 q319 rfl
                  let q321 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q304
                  have q322 := Grains.Proof.repay 1000000 3276800000000 13 RankCircuits.Cash.Proof.eps q304 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                    ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q321) (Grains.Proof.b_one 1000000 rfl) q320 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                  have q323 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                    (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q86 rfl
                  have q324 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                    (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q14 q304) rfl
                  have q325 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                    ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q304)
                  have q326 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q323 q324 q325
                  have q327 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q322 q28 q326
                  have q328 := Grains.Proof.pre_pos _ 50 _ q35 Grains.Proof.eps_pos
                  have q329 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q328 rfl
                  have q330 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q321
                  have q331 := @RankCircuits.Cash.Proof.aLeaf ℝ q14 q304 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                    (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                  have q332 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q331 q330
                  have q333 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q327 q329 q332
                  have q335 := fun (q1 : ¬q2 ≤ 0 + q3 / q5 + 1 / q7) => have q68 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q67 (@RankCircuits.Cash.Proof.negLE ℝ _ q2 _ q1) :);
                    have q85 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q68 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q69 rfl) q84 :); have q119 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q85
                    (RankCircuits.Cash.Proof.heqMul _ _ _ q114 q118) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ q112 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q82 _ _ (@Eq.refl Bool true))
                    (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q131 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q119 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q120 rfl) q130 :);
                    have q160 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q131 (RankCircuits.Cash.Proof.heqMul _ _ _ q151 q159) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                    (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q127 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                    (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q173 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q160 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q172 rfl) q171 :);
                    have q288 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q173 q287 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q283 q278 _ _
                    (@RankCircuits.Cash.Proof.right1 ℝ _ q278 q277 _ _ q278 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q169 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q278)) (@RankCircuits.Cash.Proof.left0 ℝ _ q165 q166 q283 _ _
                    (@RankCircuits.Cash.Proof.aj ℝ _ q165 q283) (@RankCircuits.Cash.Proof.aj ℝ _ _ q166)) (@RankCircuits.Cash.Proof.aj ℝ _ q278 _)) :); have q300 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _
                    (Grains.Proof.pos (⟨1, 0, 0⟩) _ q286 rfl) q288 q299 :); have q309 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q50 q300 q308 :);
                    have q314 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q13 rfl) q309 q313 :); have q334 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q314 q333
                    (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q321 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q304 _ _ (@Eq.refl Bool true)) q63) :);
                    (RankCircuits.Cash.Proof.hfalse q334 :)
                  exact Classical.byContradiction q335))

set_option maxHeartbeats 4000000 in
/-- Fork essentially free in net-risk terms:
risk bounded above (up to fees) by twice image rate by mixed bounds
and rate balance;
twice-projection credit roughly twice image rate. -/
theorem priced_fork {f} (h : B.Knows f) : s.Priced (s.fork f) 0 := by
  intro x y n r
  change x.w.risk (s.mask.portfolio f.input) (s.port f.k) (s.port f.i) -
    2 * y.w.q.proj (s.mask.portfolio f.input) ≤
    0 + (f.K.shape.prod f.I.shape).vol / _ + _
  have k := (n.ready.witness h false).kernel rfl
  have i := (n.ready.witness h true).wire rfl
  change x.w.q.minusK _ (s.port f.k) ≤ _ at k
  change x.w.wire _ (s.port f.i) ≤ _ at i
  have a := (r.witness h false).rate
  have b := (r.witness h true).rate
  rw [if_neg Bool.false_ne_true] at a
  rw [if_pos rfl] at b
  rw [risk,s.wr_port,s.wr_port]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Mask.portfolio s.mask (Catalog.Fork.input f)
   let q3 := Db.minusK x.w.q q2 (port s (Catalog.Fork.k f))
   let q4 := x.w.wire q2 (port s (Catalog.Fork.i f))
   let q5 := wr q2
   let q6 := (s.mask.tag (Catalog.Fork.k f)).rate
   let q7 := (s.mask.tag (Catalog.Fork.i f)).rate
   have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q9 := Db.proj y.w.q q2
   let q10 := Shape.vol (Shape.prod (Shape.Code.shape f.K) (Shape.Code.shape f.I))
   let q11 : ℝ := Nat.cast P.s.G
   let q12 := q11 ^ 58
   let q13 : ℝ := Nat.cast (Scale.T P.s)
   let q14 := q13 ^ 300
   let q15 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q16 := RankCircuits.Cash.Proof.pre q9 1 RankCircuits.Cash.Proof.eps
   have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q18 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q9) q17
   let q19 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
   let q20 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19
   let q21 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q16
   have q22 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q7) q18 (@RankCircuits.Cash.Proof.aj ℝ q15 q20 q21)
   have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q25 := @RankCircuits.Cash.Proof.azl ℝ q15 RankCircuits.Cash.Proof.z
   let q26 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q19
   let q27 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q16
   have q28 := @RankCircuits.Cash.Proof.both ℝ _ q20 q21 q26 q27 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q23 q24 q25
   have q29 := @RankCircuits.Cash.Proof.normNeg _ q15 _ _ _ q22 q28
   let q30 := (s.mask.tag (Catalog.Fork.child f true)).rate - q9
   let q31 := |q30|
   let q32 := RankCircuits.Cash.Proof.pre q31 1 RankCircuits.Cash.Proof.eps
   let q33 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32
   have q34 := @RankCircuits.Cash.Proof.aj ℝ q15 q33 (RankCircuits.Cash.Proof.node q26 q27)
   have q35 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q31) q29 q34
   let q36 := |q30|
   let q37 := -q30
   have q38 := @And.right (0 ≤ q36) (q30 ≤ q36 ∧ q37 ≤ q36 ∧ (q36 = q30 ∨ q36 = q37)) (@RankCircuits.Cash.Rules.abs_rule ℝ q15 q30)
   have q39 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q35 (And.left q38)
   have q40 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q41 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q40
   have q42 := Grains.Proof.lower _ _ _ q41 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q43 := Grains.Proof.lower _ _ _ q42 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q44 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q45 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q46 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q43 q44) (Grains.Proof.head _ _ _ _ q45)
   have q47 := Grains.Proof.lower _ _ _ q46 (@Grains.Proof.head _ q13 1000000 _ (@Grains.Proof.tail q11 _ 64 _ q45))
   have q48 := Grains.Proof.pre_pos _ 400 _ q47 Grains.Proof.eps_pos
   have q49 := @RankCircuits.Cash.Proof.preR ℝ _ q13 q19 RankCircuits.Cash.Proof.eps q19 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q19)
   have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q49 (@Eq.refl Bool true)
   have q51 := @RankCircuits.Cash.Proof.preR ℝ _ q13 q16 RankCircuits.Cash.Proof.eps q16 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q16)
   have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 (@Eq.refl Bool true)
   let q53 := RankCircuits.Cash.Proof.pre q13 400 q19
   let q54 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q53
   let q55 := RankCircuits.Cash.Proof.pre q13 400 q16
   let q56 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q55
   have q57 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q50 q52 (@RankCircuits.Cash.Proof.ajs ℝ q15 q54 q56)
   have q58 := @RankCircuits.Cash.Proof.preR ℝ _ q13 q32 RankCircuits.Cash.Proof.eps q32 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q32)
   have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 (@Eq.refl Bool true)
   let q60 := RankCircuits.Cash.Proof.pre q13 400 q32
   have q61 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q60) (RankCircuits.Cash.Proof.node q56 q54)
   have q62 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q59 q57 q61
   have q63 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q39 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q48 rfl) q62
   have q64 := Grains.Proof.pre_pos _ 60 _ (Grains.Proof.lower _ _ _ q43 q44) Grains.Proof.eps_pos
   have q65 := @Shape.vol_nonneg P.g (Shape.prod (Shape.Code.shape f.K) (Shape.Code.shape f.I))
   have q66 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q10 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q10) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ _) q25) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q65
   have q67 := Grains.Proof.step _ _ _ q46 (@Grains.Proof.head _ q13 1000000 _ (@Grains.Proof.tail q11 _ 64 _ q45)) 400 400 _ 0 _ _ (Grains.Proof.nil q13) rfl
   let q68 := RankCircuits.Cash.Proof.pre q13 400 RankCircuits.Cash.Proof.eps
   have q69 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q43 q44) (Grains.Proof.head _ _ _ _ q45) 0 0 _ 0 q68 q68 q67 rfl
   have q70 := Grains.Proof.step _ _ _ q43 q44 0 2 _ 2 q68 q68 q69 rfl
   let q71 := RankCircuits.Cash.Proof.pre q11 2 q68
   have q72 := Grains.Proof.step _ _ _ q42 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 64 q68 q71 q70 rfl
   have q73 := Grains.Proof.step _ _ _ q41 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 2048 q68 q71 q72 rfl
   have q74 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q40 0 0 _ 2048 q68 q71 q73 rfl
   let q75 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q71
   have q76 := Grains.Proof.repay 1000000 2048 13 q68 q71 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q68) q75)
     (Grains.Proof.b_one 1000000 rfl) q74 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q77 := @RankCircuits.Cash.Proof.hpos ℝ q15 (⟨1, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q68) rfl
   have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@RankCircuits.Cash.Proof.epsR ℝ q15 q71) rfl
   let q80 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q68
   have q81 := @RankCircuits.Cash.Proof.aj ℝ q15 q80 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q71)
   have q82 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q78 q79 q81
   have q83 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q76 q77 q82
   have q84 := Grains.Proof.pre_pos _ 2 _ (Grains.Proof.lower _ _ _ q43 q44) q48
   have q85 := Grains.Proof.pos (⟨249999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q84 rfl
   have q86 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 q71 (⟨1, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨249999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q87 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q86 (@RankCircuits.Cash.Proof.aj ℝ q15 q80 q75)
   have q88 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q83 q85 q87
   let q89 := RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps
   have q90 := RankCircuits.Cash.Proof.preR q13 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q89)
   have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q11 _ _ _ 2 q90) (@Eq.refl Bool true)
   have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) q90 rfl
   let q93 := RankCircuits.Cash.Proof.pre q13 400 q89
   let q94 := RankCircuits.Cash.Proof.pre q11 2 q93
   let q95 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q94
   have q96 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q93) q95
   have q97 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q92 q91 q96
   have q98 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q66 q88 q97
   let q99 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q99) (@Eq.refl Bool true)
   have q101 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q15 2) (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) q100
   let q102 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
   have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q102) (@Eq.refl Bool true)
   have q104 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q15 2) (@RankCircuits.Cash.Proof.normAtom ℝ q15 q4) q103
   let q105 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q99
   let q106 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q102
   have q107 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q101 q104 (@RankCircuits.Cash.Proof.ajs ℝ q15 q105 q106)
   let q108 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
   have q109 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q108 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q110 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q5) q109
   let q111 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q108
   have q112 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q111 q106) q105
   have q113 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q15 q106 q111) q112
   have q114 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q107 q110 q113
   let q115 := RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps
   have q116 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q115 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q117 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q6) q116
   let q118 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q115
   let q119 := RankCircuits.Cash.Proof.node q118 q106
   have q120 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q15 q106 q118) (@RankCircuits.Cash.Proof.aj ℝ q15 q111 q119)
   have q121 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q111 q119) q105
   have q122 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q120 q121
   have q123 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q114 q117 q122
   have q124 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q7) q23
   have q125 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q123 q124 (@RankCircuits.Cash.Proof.left1 ℝ _ _ q105 q26 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q105 q26) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q126 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q16 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q16) (@Eq.refl Bool true)
   have q128 := @RankCircuits.Cash.Proof.normMul ℝ _ 2 q9 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q27 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q16) (@RankCircuits.Cash.Proof.normNat ℝ q15 2)
     (@RankCircuits.Cash.Proof.normAtom ℝ q15 q9) q127
   have q129 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q125 (RankCircuits.Cash.Proof.normNeg _ _ _ q128 q126) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q26 q105 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q26 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q105)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q130 := RankCircuits.Cash.Proof.pre q12⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q131 := RankCircuits.Cash.Proof.preL q10 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q130)
   have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q131 (@Eq.refl Bool true)
   have q133 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q10) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q12⁻¹)) q132
   have q134 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q15 q10 q12) q133
   have q135 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q15) q134 (@RankCircuits.Cash.Proof.azl ℝ _ _)
   let q136 := RankCircuits.Cash.Proof.pre q14⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q136) (@Eq.refl Bool true)
   have q138 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q15) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q14⁻¹)) q137
   have q139 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q15 1 q14) q138
   have q140 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q135 q139 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q141 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q136 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q142 := RankCircuits.Cash.Proof.pre q10 1 q130
   have q143 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q142 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q144 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q141 q143 q25
   let q145 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q136
   let q146 := RankCircuits.Cash.Proof.node q106 q145
   have q147 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q15 q106 q145) (@RankCircuits.Cash.Proof.aj ℝ q15 q118 q146)
   let q148 := RankCircuits.Cash.Proof.node q118 q146
   have q149 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q147 (@RankCircuits.Cash.Proof.aj ℝ q15 q111 q148)
   let q150 := RankCircuits.Cash.Proof.node q26 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q16)
   let q151 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q142
   let q152 := RankCircuits.Cash.Proof.node q151 q150
   have q153 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q15 q150 q151) (@RankCircuits.Cash.Proof.aj ℝ q15 q152 q105)
   have q154 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q111 q148) (RankCircuits.Cash.Proof.node q152 q105)
   have q155 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q149 q153 q154
   have q156 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q129 (RankCircuits.Cash.Proof.normNeg _ _ _ q140 q144) q155
   have q158 := Grains.Proof.pre_pos _ 300 _ q47 Grains.Proof.eps_pos
   have q159 := @RankCircuits.Cash.Proof.preR ℝ _ q13 q102 RankCircuits.Cash.Proof.eps q102 300 (@RankCircuits.Cash.Proof.epsR ℝ q15 q102)
   have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q159 (@Eq.refl Bool true)
   have q161 := @RankCircuits.Cash.Proof.preR ℝ _ q13 q136 RankCircuits.Cash.Proof.eps q136 300 (@RankCircuits.Cash.Proof.epsR ℝ q15 q136)
   have q162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q161 (@Eq.refl Bool true)
   let q163 := RankCircuits.Cash.Proof.pre q13 300 q102
   let q164 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q163
   let q165 := RankCircuits.Cash.Proof.pre q13 300 q136
   let q166 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q165
   have q167 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q160 q162 (@RankCircuits.Cash.Proof.aj ℝ q15 q164 q166)
   have q168 := @RankCircuits.Cash.Proof.preR ℝ _ q13 q115 RankCircuits.Cash.Proof.eps q115 300 (@RankCircuits.Cash.Proof.epsR ℝ q15 q115)
   have q169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q168 (@Eq.refl Bool true)
   let q170 := RankCircuits.Cash.Proof.pre q13 300 q115
   let q171 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q170
   let q172 := RankCircuits.Cash.Proof.node q164 q166
   have q173 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q169 q167 (@RankCircuits.Cash.Proof.ajs ℝ q15 q171 q172)
   have q174 := @RankCircuits.Cash.Proof.preR ℝ _ q13 q108 RankCircuits.Cash.Proof.eps q108 300 (@RankCircuits.Cash.Proof.epsR ℝ q15 q108)
   have q175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q174 (@Eq.refl Bool true)
   let q176 := RankCircuits.Cash.Proof.pre q13 300 q108
   let q177 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q176
   have q178 := @RankCircuits.Cash.Proof.aj ℝ q15 q177 (RankCircuits.Cash.Proof.node q172 q171)
   have q179 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q175 q173 q178
   have q180 := @RankCircuits.Cash.Proof.preR ℝ _ q13 q142 RankCircuits.Cash.Proof.eps q142 300 (@RankCircuits.Cash.Proof.epsR ℝ q15 q142)
   have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q180 (@Eq.refl Bool true)
   have q182 := RankCircuits.Cash.Proof.preR q13 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q15 q19)
   have q183 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q182 rfl
   have q184 := RankCircuits.Cash.Proof.preR q13 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q15 q16)
   have q185 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q184 rfl
   let q186 := RankCircuits.Cash.Proof.pre q13 300 q19
   let q187 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q186
   let q188 := RankCircuits.Cash.Proof.pre q13 300 q16
   let q189 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q188
   have q190 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q183 q185 (@RankCircuits.Cash.Proof.ajs ℝ q15 q187 q189)
   let q191 := RankCircuits.Cash.Proof.pre q13 300 q142
   let q192 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q191
   let q193 := RankCircuits.Cash.Proof.node q189 q187
   have q194 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q181 q190 (@RankCircuits.Cash.Proof.aj ℝ q15 q192 q193)
   have q195 := @RankCircuits.Cash.Proof.preR ℝ _ q13 q99 RankCircuits.Cash.Proof.eps q99 300 (@RankCircuits.Cash.Proof.epsR ℝ q15 q99)
   have q196 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q195 (@Eq.refl Bool true)
   let q197 := RankCircuits.Cash.Proof.node q192 q193
   let q198 := RankCircuits.Cash.Proof.pre q13 300 q99
   let q199 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q198
   have q200 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q194 q196 (@RankCircuits.Cash.Proof.aj ℝ q15 q197 q199)
   have q201 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q179 q200 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q203 := @RankCircuits.Cash.Proof.epsL ℝ q15 RankCircuits.Cash.Proof.eps
   have q204 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q13 _ _ _ 1 1 q203) rfl
   have q205 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q13 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q13)) q204
   have q206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q13 _ _ _ 2 2 q203) rfl
   have q207 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q205 q206
   have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q13 _ _ _ 4 4 q203) rfl
   have q209 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q207 q208
   have q210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q13 _ _ _ 8 1 q203) rfl
   have q211 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q209 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q13) q210
   have q212 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q13 _ _ _ 9 9 q203) rfl
   have q213 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q211 q212
   have q214 := RankCircuits.Cash.Proof.preB q13 _ _ _ 18 18 q203
   have q215 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q214 rfl
   have q216 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q213 q215
   have q217 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q13 _ _ _ 36 1 q203) rfl
   have q218 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q216 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q13) q217
   have q219 := RankCircuits.Cash.Proof.preB q13 _ _ _ 37 37 q203
   have q220 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q219 rfl
   have q221 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q218 q220
   have q222 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q13 _ _ _ 74 1 q203) rfl
   have q223 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q221 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q13) q222
   have q224 := RankCircuits.Cash.Proof.preB q13 _ _ _ 75 75 q203
   have q225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q224 rfl
   have q226 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q223 q225
   have q227 := RankCircuits.Cash.Proof.preB q13 _ _ _ 150 150 q203
   have q228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q227 rfl
   have q229 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q226 q228
   have q230 := RankCircuits.Cash.Proof.preL q13 _ _ _ 300 (@RankCircuits.Cash.Proof.epsL ℝ q15 q136)
   have q231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q230 rfl
   let q232 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q165
   have q233 := @RankCircuits.Cash.Proof.ajs ℝ q15 q232 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q234 := Grains.Proof.invert _ _ _ _ _ q229 (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q14⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q158 rfl) q231 q233
   have q235 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q203 rfl
   have q236 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q165) (@Eq.refl Bool true)
   have q237 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q232
   have q238 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q232 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q232 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q232) q235 q236 q237
   have q239 := @RankCircuits.Cash.Proof.ajs ℝ q15 q177 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q240 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q165 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q241 := @RankCircuits.Cash.Proof.left1 ℝ _ q164 q166 q232 RankCircuits.Cash.Proof.z q164 q240 (@RankCircuits.Cash.Proof.azr ℝ q15 q164)
   let q242 := RankCircuits.Cash.Proof.node q164 q171
   have q243 := @RankCircuits.Cash.Proof.left0 ℝ _ q172 q171 q232 q164 q242 q241 (@RankCircuits.Cash.Proof.aj ℝ q15 q164 q171)
   let q244 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q177
   have q245 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q239 q243 (@RankCircuits.Cash.Proof.aj ℝ q15 q244 q242)
   have q246 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q244 q242) (RankCircuits.Cash.Proof.node q197 q199)
   have q247 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q245 q246
   have q249 := Grains.Proof.pre_pos _ 58 _ (Grains.Proof.lower _ _ _ q43 q44) Grains.Proof.eps_pos
   have q250 := @RankCircuits.Cash.Proof.epsL ℝ q15 (RankCircuits.Cash.Proof.pre q11 58 RankCircuits.Cash.Proof.eps)
   have q251 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q250 rfl
   have q252 := @RankCircuits.Cash.Proof.preR ℝ _ q11 q176 RankCircuits.Cash.Proof.eps q176 58 (@RankCircuits.Cash.Proof.epsR ℝ q15 q176)
   have q253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q252 (@Eq.refl Bool true)
   let q254 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q11 58 RankCircuits.Cash.Proof.eps)
   let q255 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q11 58 q176)
   have q256 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q251 q253 (@RankCircuits.Cash.Proof.ajs ℝ q15 q254 q255)
   have q257 := @RankCircuits.Cash.Proof.preR ℝ _ q11 q163 RankCircuits.Cash.Proof.eps q163 58 (@RankCircuits.Cash.Proof.epsR ℝ q15 q163)
   have q258 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q257 (@Eq.refl Bool true)
   have q259 := @RankCircuits.Cash.Proof.preR ℝ _ q11 q170 RankCircuits.Cash.Proof.eps q170 58 (@RankCircuits.Cash.Proof.epsR ℝ q15 q170)
   have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q259 (@Eq.refl Bool true)
   let q261 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 58 q163)
   let q262 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q11 58 q170)
   have q263 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q258 q260 (@RankCircuits.Cash.Proof.ajs ℝ q15 q261 q262)
   have q264 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q256 q263 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q265 := @RankCircuits.Cash.Proof.preR ℝ _ q11 q188 RankCircuits.Cash.Proof.eps q188 58 (@RankCircuits.Cash.Proof.epsR ℝ q15 q188)
   have q266 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q265 (@Eq.refl Bool true)
   have q267 := @RankCircuits.Cash.Proof.preR ℝ _ q11 q186 RankCircuits.Cash.Proof.eps q186 58 (@RankCircuits.Cash.Proof.epsR ℝ q15 q186)
   have q268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q267 (@Eq.refl Bool true)
   let q269 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre q11 58 q188)
   let q270 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q11 58 q186)
   have q271 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q266 q268 (@RankCircuits.Cash.Proof.ajs ℝ q15 q269 q270)
   have q272 := @RankCircuits.Cash.Proof.preR ℝ _ q11 q191 RankCircuits.Cash.Proof.eps q191 58 (@RankCircuits.Cash.Proof.epsR ℝ q15 q191)
   have q273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q272 (@Eq.refl Bool true)
   let q274 := RankCircuits.Cash.Proof.pre q11 58 q191
   let q275 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q274
   let q276 := RankCircuits.Cash.Proof.node q270 q269
   have q277 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q273 q271 (@RankCircuits.Cash.Proof.aj ℝ q15 q275 q276)
   have q278 := @RankCircuits.Cash.Proof.preR ℝ _ q11 q198 RankCircuits.Cash.Proof.eps q198 58 (@RankCircuits.Cash.Proof.epsR ℝ q15 q198)
   have q279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q278 (@Eq.refl Bool true)
   let q280 := RankCircuits.Cash.Proof.node q275 q276
   let q281 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 58 q198)
   have q282 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q277 q279 (@RankCircuits.Cash.Proof.aj ℝ q15 q280 q281)
   have q283 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q264 q282 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q285 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 2 1 q203) rfl
   have q286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 1 1 q203) rfl
   have q287 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q11 _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q11)) q286
   have q288 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q287 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q11) q285
   have q289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 3 3 q203) rfl
   have q290 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q288 q289
   have q291 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 6 1 q203) rfl
   have q292 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q290 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q11) q291
   have q293 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 7 7 q203) rfl
   have q294 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q292 q293
   have q295 := RankCircuits.Cash.Proof.preB q11 _ _ _ 14 14 q203
   have q296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q295 rfl
   have q297 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q294 q296
   have q298 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 28 1 q203) rfl
   have q299 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q297 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q11) q298
   have q300 := RankCircuits.Cash.Proof.preB q11 _ _ _ 29 29 q203
   have q301 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q300 rfl
   have q302 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q299 q301
   have q303 := RankCircuits.Cash.Proof.preL q11 _ _ _ 58 (@RankCircuits.Cash.Proof.epsL ℝ q15 q130)
   have q304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q303 rfl
   have q305 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 58 q130)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q306 := Grains.Proof.invert _ _ _ _ _ q302 (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q12⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q249 rfl) q304 q305
   have q307 := @RankCircuits.Cash.Proof.preR ℝ _ q10 q130 RankCircuits.Cash.Proof.eps q130 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q130)
   have q308 := @RankCircuits.Cash.Proof.preR ℝ _ q13 q130 q89 q142 300 q307
   let q309 := RankCircuits.Cash.Proof.pre q13 300 q89
   have q310 := @RankCircuits.Cash.Proof.preL ℝ _ q11 q130 q309 q191 58 q308
   have q311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q310 rfl
   have q312 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q309) (@Eq.refl Bool true)
   let q313 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q309
   let q314 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q274
   have q315 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q312 q311 (@RankCircuits.Cash.Proof.aj ℝ q15 q313 q314)
   let q316 := RankCircuits.Cash.Proof.node q255 q313
   have q317 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q15 q255 q313) (@RankCircuits.Cash.Proof.aj ℝ q15 q316 q254)
   let q318 := RankCircuits.Cash.Proof.node q262 q261
   let q319 := RankCircuits.Cash.Proof.node q316 q254
   have q320 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q317 (@RankCircuits.Cash.Proof.aj ℝ q15 q318 q319)
   have q321 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q274 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q322 := @RankCircuits.Cash.Proof.left0 ℝ _ q275 q276 q314 RankCircuits.Cash.Proof.z q276 q321 (@RankCircuits.Cash.Proof.azl ℝ q15 q276)
   let q323 := RankCircuits.Cash.Proof.node q276 q281
   have q324 := @RankCircuits.Cash.Proof.left0 ℝ _ q280 q281 q314 q276 q323 q322 (@RankCircuits.Cash.Proof.aj ℝ q15 q276 q281)
   have q325 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q318 q319) q323
   have q326 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q320 q324 q325
   have q328 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q11 q170 q68 _ 58 60 (@RankCircuits.Cash.Proof.preB ℝ _ q13 q115 _ q115 300 400
     (@RankCircuits.Cash.Proof.epsR ℝ q15 q115))) rfl
   have q329 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q11 q163 q68 _ 58 60 (@RankCircuits.Cash.Proof.preB ℝ _ q13 q102 _ q102 300 400
     (@RankCircuits.Cash.Proof.epsR ℝ q15 q102))) rfl
   let q330 := RankCircuits.Cash.Proof.pre q13 700 q115
   let q331 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q11 118 q330)
   let q332 := RankCircuits.Cash.Proof.pre q11 118 (RankCircuits.Cash.Proof.pre q13 700 q102)
   let q333 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q332
   have q334 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q328 q329 (@RankCircuits.Cash.Proof.ajs ℝ q15 q331 q333)
   have q335 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q11 q176 q68 _ 58 60 (@RankCircuits.Cash.Proof.preB ℝ _ q13 q108 _ q108 300 400
     (@RankCircuits.Cash.Proof.epsR ℝ q15 q108))) rfl
   have q336 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q11 q309 q68 _ 60 (@RankCircuits.Cash.Proof.preB ℝ _ q13 q89 _ q89 300 400
     (@RankCircuits.Cash.Proof.epsR ℝ q15 q89))) rfl
   let q337 := RankCircuits.Cash.Proof.pre q13 700 q108
   let q338 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q11 118 q337)
   let q339 := RankCircuits.Cash.Proof.pre q13 700 q89
   let q340 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q11 60 q339)
   have q341 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q335 q336 (@RankCircuits.Cash.Proof.aj ℝ q15 q338 q340)
   have q342 := RankCircuits.Cash.Proof.preB q11 _ _ _ 58 60 (@RankCircuits.Cash.Proof.epsL ℝ q15 q68)
   have q343 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q342 rfl
   let q344 := RankCircuits.Cash.Proof.node q338 q340
   let q345 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q11 118 q68)
   have q346 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q341 q343 (@RankCircuits.Cash.Proof.ajs ℝ q15 q344 q345)
   have q347 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q334 q346 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q348 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q11 q186 q68 _ 58 60 (@RankCircuits.Cash.Proof.preB ℝ _ q13 q19 _ q19 300 400
     (@RankCircuits.Cash.Proof.epsR ℝ q15 q19))) rfl
   have q349 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q11 q188 q68 _ 58 60 (@RankCircuits.Cash.Proof.preB ℝ _ q13 q16 _ q16 300 400
     (@RankCircuits.Cash.Proof.epsR ℝ q15 q16))) rfl
   let q350 := RankCircuits.Cash.Proof.pre q13 700 q19
   let q351 := RankCircuits.Cash.Proof.pre q11 118 q350
   let q352 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q351
   let q353 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre q11 118 (RankCircuits.Cash.Proof.pre q13 700 q16))
   have q354 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q348 q349 (@RankCircuits.Cash.Proof.ajs ℝ q15 q352 q353)
   have q355 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q11 q198 q68 _ 58 60 (@RankCircuits.Cash.Proof.preB ℝ _ q13 q99 _ q99 300 400
     (@RankCircuits.Cash.Proof.epsR ℝ q15 q99))) rfl
   let q356 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 118 (RankCircuits.Cash.Proof.pre q13 700 q99))
   have q357 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.node q353 q352) q356
   have q358 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q354 q355 q357
   have q359 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q347 q358 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q360 := Grains.Proof.pre_pos _ 60 _ (Grains.Proof.lower _ _ _ q43 q44) q48
   let q362 := q11 ^ 60
   let q363 := RankCircuits.Cash.Proof.pre q362⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q364 := RankCircuits.Cash.Proof.preL q10 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q363)
   have q365 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q364 (@Eq.refl Bool true)
   have q366 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q10) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q362⁻¹)) q365
   have q367 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q15 q10 q362) q366
   have q368 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q7) q367 (@RankCircuits.Cash.Proof.ajs ℝ _ q20 _)
   let q369 := q13 ^ 400
   let q370 := RankCircuits.Cash.Proof.pre q369⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q371 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q370) (@Eq.refl Bool true)
   have q372 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q15) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q369⁻¹)) q371
   have q373 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q15 1 q369) q372
   have q374 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q368 q373 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q20 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q20))
   have q375 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q376 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q102
   have q377 := @RankCircuits.Cash.Proof.normNeg ℝ _ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q102) q376 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q4) q375
   let q378 := RankCircuits.Cash.Proof.pre q10 1 q363
   let q379 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q378
   let q380 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q370
   let q381 := RankCircuits.Cash.Proof.node q379 q380
   have q382 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q381 q376) q20
   have q383 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q15 q381 q376) q382
   have q384 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q374 q377 q383
   have q385 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q384 i
   have q386 := @RankCircuits.Cash.Proof.preR ℝ _ q13 q378 RankCircuits.Cash.Proof.eps q378 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q378)
   have q387 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q386 (@Eq.refl Bool true)
   have q388 := @RankCircuits.Cash.Proof.preR ℝ _ q13 q370 RankCircuits.Cash.Proof.eps q370 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q370)
   have q389 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q388 (@Eq.refl Bool true)
   let q390 := RankCircuits.Cash.Proof.pre q13 400 q378
   let q391 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q390
   let q392 := RankCircuits.Cash.Proof.pre q13 400 q370
   let q393 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q392
   have q394 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q387 q389 (@RankCircuits.Cash.Proof.aj ℝ q15 q391 q393)
   have q395 := RankCircuits.Cash.Proof.preR q13 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q102)
   have q396 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q395 rfl
   let q397 := RankCircuits.Cash.Proof.node q391 q393
   let q398 := RankCircuits.Cash.Proof.pre q13 400 q102
   let q399 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q398
   have q400 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q394 q396 (@RankCircuits.Cash.Proof.aj ℝ q15 q397 q399)
   have q401 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
   let q402 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q53
   have q403 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q397 q399) q402
   have q404 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q400 q401 q403
   have q405 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q385 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q48 rfl) q404
   have q406 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q13 _ _ _ 3 3 q203) rfl
   have q407 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q13 _ _ _ 2 1 q203) rfl
   have q408 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q205 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q13) q407
   have q409 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q408 q406
   have q410 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q13 _ _ _ 6 6 q203) rfl
   have q411 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q409 q410
   have q412 := RankCircuits.Cash.Proof.preB q13 _ _ _ 12 12 q203
   have q413 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q412 rfl
   have q414 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q411 q413
   have q415 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q13 _ _ _ 24 1 q203) rfl
   have q416 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q414 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q13) q415
   have q417 := RankCircuits.Cash.Proof.preB q13 _ _ _ 25 25 q203
   have q418 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q417 rfl
   have q419 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q416 q418
   have q420 := RankCircuits.Cash.Proof.preB q13 _ _ _ 50 50 q203
   have q421 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q420 rfl
   have q422 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q419 q421
   have q423 := RankCircuits.Cash.Proof.preB q13 _ _ _ 100 100 q203
   have q424 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q423 rfl
   have q425 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q422 q424
   have q426 := RankCircuits.Cash.Proof.preB q13 _ _ _ 200 200 q203
   have q427 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q426 rfl
   have q428 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q425 q427
   have q429 := RankCircuits.Cash.Proof.preL q13 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q15 q370)
   have q430 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q429 rfl
   have q431 := @RankCircuits.Cash.Proof.ajs ℝ q15 q393 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q432 := Grains.Proof.invert q369 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q68) q380 q393 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q393) q428
     (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q369⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q48 rfl) q430 q431
   have q433 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q203 rfl
   have q434 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q392) (@Eq.refl Bool true)
   let q435 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q392
   have q436 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q435
   have q437 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q433 q434 q436
   have q438 := @RankCircuits.Cash.Proof.ajs ℝ q15 q391 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q439 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q392 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q440 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q391
   have q441 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q438 q439 (@RankCircuits.Cash.Proof.azr ℝ q15 q440)
   have q442 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q441 (@RankCircuits.Cash.Proof.aj ℝ q15 q440 q399)
   have q443 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q440 q399) q402
   have q444 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q442 q443
   have q445 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q405 (RankCircuits.Cash.Proof.heqMul _ _ _ q432 q437) q444
   let q446 := RankCircuits.Cash.Proof.pre q11 60 RankCircuits.Cash.Proof.eps
   have q447 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q446) rfl
   have q448 := @RankCircuits.Cash.Proof.preR ℝ _ q11 q390 RankCircuits.Cash.Proof.eps q390 60 (@RankCircuits.Cash.Proof.epsR ℝ q15 q390)
   have q449 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q448 (@Eq.refl Bool true)
   let q450 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q446
   let q451 := RankCircuits.Cash.Proof.pre q11 60 q390
   let q452 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q451
   have q453 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q447 q449 (@RankCircuits.Cash.Proof.aj ℝ q15 q450 q452)
   have q454 := @RankCircuits.Cash.Proof.preR ℝ _ q11 q398 RankCircuits.Cash.Proof.eps q398 60 (@RankCircuits.Cash.Proof.epsR ℝ q15 q398)
   have q455 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q454 (@Eq.refl Bool true)
   let q456 := RankCircuits.Cash.Proof.node q450 q452
   let q457 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q11 60 q398)
   have q458 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q453 q455 (@RankCircuits.Cash.Proof.aj ℝ q15 q456 q457)
   have q459 := @RankCircuits.Cash.Proof.preR ℝ _ q11 q53 RankCircuits.Cash.Proof.eps q53 60 (@RankCircuits.Cash.Proof.epsR ℝ q15 q53)
   have q460 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q459 (@Eq.refl Bool true)
   let q461 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 60 q53)
   have q462 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q456 q457) q461
   have q463 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q458 q460 q462
   have q464 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q445 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q64 rfl) q463
   have q465 := RankCircuits.Cash.Proof.preB q11 _ _ _ 15 15 q203
   have q466 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q465 rfl
   have q467 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 14 1 q203) rfl
   have q468 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q294 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q11) q467
   have q469 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q468 q466
   have q470 := RankCircuits.Cash.Proof.preB q11 _ _ _ 30 30 q203
   have q471 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q470 rfl
   have q472 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q469 q471
   have q473 := RankCircuits.Cash.Proof.preL q11 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q15 q363)
   have q474 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q473 rfl
   have q475 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 60 q363)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q476 := Grains.Proof.invert _ _ _ _ _ q472 (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q362⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q64 rfl) q474 q475
   have q477 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q93) (@Eq.refl Bool true)
   have q478 := @RankCircuits.Cash.Proof.preR ℝ _ q10 q363 RankCircuits.Cash.Proof.eps q363 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q363)
   have q479 := @RankCircuits.Cash.Proof.preR ℝ _ q13 q363 q89 q378 400 q478
   have q480 := @RankCircuits.Cash.Proof.preL ℝ _ q11 q363 q93 q390 60 q479
   have q481 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q480 rfl
   let q482 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q93
   let q483 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q451
   have q484 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q477 q481 (@RankCircuits.Cash.Proof.ajs ℝ q15 q482 q483)
   have q485 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q451 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q486 := @RankCircuits.Cash.Proof.left1 ℝ _ q450 q452 q483 RankCircuits.Cash.Proof.z q450 q485 (@RankCircuits.Cash.Proof.azr ℝ q15 q450)
   let q487 := RankCircuits.Cash.Proof.node q482 q457
   have q488 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q486 (@RankCircuits.Cash.Proof.ajs ℝ q15 q457 q482) (@RankCircuits.Cash.Proof.aj ℝ q15 q450 q487)
   have q489 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q450 q487) q461
   have q490 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q488 q489
   have q491 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q464 (RankCircuits.Cash.Proof.heqMul _ _ _ q476 q484) q490
   have q492 := RankCircuits.Cash.Proof.preB q13 _ _ _ 400 300 (@RankCircuits.Cash.Proof.epsR ℝ q15 q89)
   have q493 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preR q11 _ _ _ 58 q492) rfl
   have q494 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q11 q398 _ _ 60 58 (@RankCircuits.Cash.Proof.preB ℝ _ q13 q102 _ q102 400 300
     (@RankCircuits.Cash.Proof.epsR ℝ q15 q102))) rfl
   let q495 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 58 q339)
   let q496 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q332
   have q497 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q493 q494 (@RankCircuits.Cash.Proof.ajs ℝ q15 q495 q496)
   let q498 := RankCircuits.Cash.Proof.pre q13 300 RankCircuits.Cash.Proof.eps
   have q499 := RankCircuits.Cash.Proof.preB q11 _ _ _ 60 58 (@RankCircuits.Cash.Proof.epsL ℝ q15 q498)
   have q500 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q499 rfl
   let q501 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 118 q498)
   let q502 := RankCircuits.Cash.Proof.node q496 q495
   have q503 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q500 q497 (@RankCircuits.Cash.Proof.ajs ℝ q15 q501 q502)
   have q504 := RankCircuits.Cash.Proof.preB q13 _ _ _ 400 300 (@RankCircuits.Cash.Proof.epsR ℝ q15 q19)
   have q505 := RankCircuits.Cash.Proof.preB q11 _ _ _ 60 58 q504
   have q506 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q505 rfl
   have q507 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q502 q501) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q351)
   have q508 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q503 q506 q507
   have q509 := Grains.Proof.pre_pos _ 58 _ (Grains.Proof.lower _ _ _ q43 q44) q158
   have q510 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q491 (Grains.Proof.pos (⟨2, 0, 0⟩) _ q509 rfl) q508
   have q511 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q332 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q512 := @RankCircuits.Cash.Proof.right0 ℝ _ q496 q495 q333 RankCircuits.Cash.Proof.z q495 q511 (@RankCircuits.Cash.Proof.azl ℝ q15 q495)
   let q513 := RankCircuits.Cash.Proof.node q495 q331
   have q514 := @RankCircuits.Cash.Proof.left0 ℝ _ q333 q331 q502 q495 q513 q512 (@RankCircuits.Cash.Proof.aj ℝ q15 q495 q331)
   let q515 := RankCircuits.Cash.Proof.node q501 q345
   have q516 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q15 q345 q501) (@RankCircuits.Cash.Proof.aj ℝ q15 q515 q344)
   let q517 := RankCircuits.Cash.Proof.node q515 q344
   have q518 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q514 q516 (@RankCircuits.Cash.Proof.aj ℝ q15 q513 q517)
   have q519 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 q351 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   let q520 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q351
   have q521 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q519 (@RankCircuits.Cash.Proof.aj ℝ q15 q353 q520)
   let q522 := RankCircuits.Cash.Proof.node q353 q520
   have q523 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q521 (@RankCircuits.Cash.Proof.aj ℝ q15 q356 q522)
   have q524 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q513 q517) (RankCircuits.Cash.Proof.node q356 q522)
   have q525 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q518 q523 q524
   have q527 := @RankCircuits.Cash.Proof.preB ℝ _ q13 RankCircuits.Cash.Proof.eps q89 q89 300 400 (@RankCircuits.Cash.Proof.epsL ℝ q15 q89)
   have q528 := @RankCircuits.Cash.Proof.preB ℝ _ q11 q498 q93 q339 58 2 q527
   have q529 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q528 (@Eq.refl Bool true)
   have q530 := @RankCircuits.Cash.Proof.preB ℝ _ q13 RankCircuits.Cash.Proof.eps q108 q108 300 400 (@RankCircuits.Cash.Proof.epsL ℝ q15 q108)
   let q531 := RankCircuits.Cash.Proof.pre q13 400 q108
   have q532 := @RankCircuits.Cash.Proof.preB ℝ _ q11 q498 q531 q337 58 60 q530
   have q533 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q532 (@Eq.refl Bool true)
   have q534 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q529 q533 (@RankCircuits.Cash.Proof.ajs ℝ q15 q340 q338)
   have q535 := RankCircuits.Cash.Proof.preB q11 _ _ _ 58 60 (@RankCircuits.Cash.Proof.epsR ℝ q15 q498)
   have q536 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q535 rfl
   have q537 := RankCircuits.Cash.Proof.preB q13 _ _ _ 300 100 q203
   have q538 := RankCircuits.Cash.Proof.preB q11 _ _ _ 58 60 q537
   have q539 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q538 rfl
   have q540 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q536 q539 (@RankCircuits.Cash.Proof.aj ℝ q15 q501 q345)
   have q541 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q534 q540 (@RankCircuits.Cash.Proof.ajs ℝ q15 q344 q515)
   have q542 := @RankCircuits.Cash.Proof.preB ℝ _ q13 RankCircuits.Cash.Proof.eps q115 q115 300 400 (@RankCircuits.Cash.Proof.epsL ℝ q15 q115)
   let q543 := RankCircuits.Cash.Proof.pre q13 400 q115
   have q544 := @RankCircuits.Cash.Proof.preB ℝ _ q11 q498 q543 q330 58 60 q542
   have q545 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q544 (@Eq.refl Bool true)
   have q546 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preL q11 _ _ _ 58 q527) rfl
   have q547 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q546 q545 (@RankCircuits.Cash.Proof.aj ℝ q15 q495 q331)
   have q548 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q541 q547 (@RankCircuits.Cash.Proof.ajs ℝ q15 q517 q513)
   have q549 := @RankCircuits.Cash.Proof.preB ℝ _ q13 RankCircuits.Cash.Proof.eps q19 q19 300 400 (@RankCircuits.Cash.Proof.epsL ℝ q15 q19)
   have q550 := @RankCircuits.Cash.Proof.preB ℝ _ q11 q498 q53 q350 58 60 q549
   have q551 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q550 (@Eq.refl Bool true)
   have q552 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q11 q498 q55 _ 58 60 (@RankCircuits.Cash.Proof.preB ℝ _ q13 _ q16 q16 300 400
     (@RankCircuits.Cash.Proof.epsL ℝ q15 q16))) rfl
   have q553 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q552 q551 (@RankCircuits.Cash.Proof.aj ℝ q15 q353 q520)
   have q554 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q11 q498 _ _ 58 60 (@RankCircuits.Cash.Proof.preB ℝ _ q13 _ q99 q99 300 400
     (@RankCircuits.Cash.Proof.epsL ℝ q15 q99))) rfl
   have q555 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q554 q553 (@RankCircuits.Cash.Proof.aj ℝ q15 q356 q522)
   have q556 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q548 q555 q524
   have q558 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q11 q93 q68 _ 2 60 (@RankCircuits.Cash.Proof.preB ℝ _ q13 q89 _ q89 400 400
     (@RankCircuits.Cash.Proof.epsR ℝ q15 q89))) rfl
   have q559 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q11 q531 q68 _ 60 60 (@RankCircuits.Cash.Proof.preB ℝ _ q13 q108 _ q108 400 400
     (@RankCircuits.Cash.Proof.epsR ℝ q15 q108))) rfl
   let q560 := RankCircuits.Cash.Proof.pre q13 800 q89
   let q561 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q11 62 q560)
   let q562 := RankCircuits.Cash.Proof.pre q11 120 (RankCircuits.Cash.Proof.pre q13 800 q108)
   have q563 := @RankCircuits.Cash.Proof.aj ℝ q15 q561 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q562)
   have q564 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q558 q559 q563
   have q565 := RankCircuits.Cash.Proof.preB q11 _ _ _ 60 60 (@RankCircuits.Cash.Proof.epsL ℝ q15 q68)
   have q566 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q565 rfl
   have q567 := RankCircuits.Cash.Proof.preB q13 _ _ _ 100 400 q203
   have q568 := RankCircuits.Cash.Proof.preB q11 _ _ _ 60 60 q567
   have q569 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q568 rfl
   let q570 := RankCircuits.Cash.Proof.pre q11 120 q68
   let q571 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q570
   let q572 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q11 120 (RankCircuits.Cash.Proof.pre q13 500 RankCircuits.Cash.Proof.eps))
   have q573 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q566 q569 (@RankCircuits.Cash.Proof.ajs ℝ q15 q571 q572)
   have q574 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q564 q573 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q575 := RankCircuits.Cash.Proof.preB q13 _ _ _ 400 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q89)
   have q576 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preR q11 _ _ _ 60 q575) rfl
   have q577 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q11 q543 q68 _ 60 60 (@RankCircuits.Cash.Proof.preB ℝ _ q13 q115 _ q115 400 400
     (@RankCircuits.Cash.Proof.epsR ℝ q15 q115))) rfl
   let q578 := RankCircuits.Cash.Proof.pre q11 60 q560
   let q579 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q578
   let q580 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q11 120 (RankCircuits.Cash.Proof.pre q13 800 q115))
   have q581 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q576 q577 (@RankCircuits.Cash.Proof.aj ℝ q15 q579 q580)
   have q582 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q574 q581 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q583 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q11 q55 q68 _ 60 60 (@RankCircuits.Cash.Proof.preB ℝ _ q13 q16 _ q16 400 400
     (@RankCircuits.Cash.Proof.epsR ℝ q15 q16))) rfl
   have q584 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q11 q53 q68 _ 60 60 (@RankCircuits.Cash.Proof.preB ℝ _ q13 q19 _ q19 400 400
     (@RankCircuits.Cash.Proof.epsR ℝ q15 q19))) rfl
   let q585 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre q11 120 (RankCircuits.Cash.Proof.pre q13 800 q16))
   let q586 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 120 (RankCircuits.Cash.Proof.pre q13 800 q19))
   have q587 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q583 q584 (@RankCircuits.Cash.Proof.aj ℝ q15 q585 q586)
   have q588 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q11 _ q68 _ 60 60 (@RankCircuits.Cash.Proof.preB ℝ _ q13 q99 _ q99 400 400
     (@RankCircuits.Cash.Proof.epsR ℝ q15 q99))) rfl
   let q589 := RankCircuits.Cash.Proof.pre q11 120 (RankCircuits.Cash.Proof.pre q13 800 q99)
   let q590 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q589
   let q591 := RankCircuits.Cash.Proof.node q585 q586
   have q592 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q588 q587 (@RankCircuits.Cash.Proof.ajs ℝ q15 q590 q591)
   have q593 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q582 q592 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q595 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ q5 _ _ q379 _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q5) q367 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q379)) q373
     (@RankCircuits.Cash.Proof.left1 ℝ _ q379 _ q380 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q380) (@RankCircuits.Cash.Proof.aj ℝ _ q379 _))
   have q596 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q597 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q99
   have q598 := @RankCircuits.Cash.Proof.normNeg ℝ _ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q99) q597 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) q596
   let q599 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q108
   have q600 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q379 (RankCircuits.Cash.Proof.node q599 q380)) q597
   have q601 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q595 q598 q600
   have q602 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q601 k
   have q603 := RankCircuits.Cash.Proof.preR q13 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q108)
   have q604 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q603 rfl
   let q605 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q531
   have q606 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q604 q389 (@RankCircuits.Cash.Proof.aj ℝ q15 q605 q393)
   let q607 := RankCircuits.Cash.Proof.node q605 q393
   have q608 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q387 q606 (@RankCircuits.Cash.Proof.aj ℝ q15 q391 q607)
   have q609 := RankCircuits.Cash.Proof.preR q13 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q99)
   have q610 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q609 rfl
   let q611 := RankCircuits.Cash.Proof.pre q13 400 q99
   let q612 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q611
   have q613 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q391 q607) q612
   have q614 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q608 q610 q613
   have q615 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q602 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q48 rfl) q614
   have q616 := @RankCircuits.Cash.Proof.left1 ℝ _ q605 q393 q435 RankCircuits.Cash.Proof.z q605 q439 (@RankCircuits.Cash.Proof.azr ℝ q15 q605)
   let q617 := RankCircuits.Cash.Proof.node q440 q605
   have q618 := @RankCircuits.Cash.Proof.both ℝ _ q391 q607 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q435 q440 q605 q617 q438 q616 (@RankCircuits.Cash.Proof.aj ℝ q15 q440 q605)
   have q619 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q618 (@RankCircuits.Cash.Proof.aj ℝ q15 q617 q612)
   have q620 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q615 (RankCircuits.Cash.Proof.heqMul _ _ _ q432 q437) q619
   have q621 := @RankCircuits.Cash.Proof.preR ℝ _ q11 q531 RankCircuits.Cash.Proof.eps q531 60 (@RankCircuits.Cash.Proof.epsR ℝ q15 q531)
   have q622 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q621 (@Eq.refl Bool true)
   let q623 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 60 q531)
   have q624 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q453 q622 (@RankCircuits.Cash.Proof.ajs ℝ q15 q456 q623)
   have q625 := @RankCircuits.Cash.Proof.preR ℝ _ q11 q611 RankCircuits.Cash.Proof.eps q611 60 (@RankCircuits.Cash.Proof.epsR ℝ q15 q611)
   have q626 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q625 (@Eq.refl Bool true)
   let q627 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q11 60 q611)
   have q628 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q623 q456) q627
   have q629 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q624 q626 q628
   have q630 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q620 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q64 rfl) q629
   let q631 := RankCircuits.Cash.Proof.node q623 q450
   have q632 := @RankCircuits.Cash.Proof.left1 ℝ _ q623 q456 q483 q450 q631 q486 (@RankCircuits.Cash.Proof.aj ℝ q15 q623 q450)
   have q633 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q632 (@RankCircuits.Cash.Proof.aj ℝ q15 q631 q482)
   have q634 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q631 q482) q627
   have q635 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q633 q634
   have q636 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q630 (RankCircuits.Cash.Proof.heqMul _ _ _ q476 q484) q635
   have q637 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q11 q531 q68 _ 60 60 (@RankCircuits.Cash.Proof.preB ℝ _ q13 q108 _ q108 400 400
     (@RankCircuits.Cash.Proof.epsR ℝ q15 q108))) rfl
   have q638 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q565 rfl
   let q639 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q562
   have q640 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q637 q638 (@RankCircuits.Cash.Proof.ajs ℝ q15 q639 q571)
   have q641 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preR q11 _ _ _ 60 q575) rfl
   let q642 := RankCircuits.Cash.Proof.node q571 q639
   have q643 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q640 q641 (@RankCircuits.Cash.Proof.aj ℝ q15 q642 q579)
   have q644 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q11 q611 q68 _ 60 60 (@RankCircuits.Cash.Proof.preB ℝ _ q13 q99 _ q99 400 400
     (@RankCircuits.Cash.Proof.epsR ℝ q15 q99))) rfl
   let q645 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q589
   have q646 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q642 q579) q645
   have q647 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q643 q644 q646
   have q648 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q636 (Grains.Proof.pos (⟨2, 0, 0⟩) _ q360 rfl) q647
   have q649 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 q570 (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
   let q650 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q570
   have q651 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q649 (@RankCircuits.Cash.Proof.aj ℝ q15 q572 q650)
   have q652 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 q562 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   let q653 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q562
   have q654 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q652 (@RankCircuits.Cash.Proof.aj ℝ q15 q561 q653)
   let q655 := RankCircuits.Cash.Proof.node q572 q650
   let q656 := RankCircuits.Cash.Proof.node q561 q653
   have q657 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q651 q654 (@RankCircuits.Cash.Proof.aj ℝ q15 q655 q656)
   have q658 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 q578 (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
   let q659 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q578
   have q660 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q658 (@RankCircuits.Cash.Proof.aj ℝ q15 q659 q580)
   let q661 := RankCircuits.Cash.Proof.node q655 q656
   let q662 := RankCircuits.Cash.Proof.node q659 q580
   have q663 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q657 q660 (@RankCircuits.Cash.Proof.aj ℝ q15 q661 q662)
   have q664 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q589 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q665 := @RankCircuits.Cash.Proof.left1 ℝ _ q591 q590 q645 RankCircuits.Cash.Proof.z q591 q664 (@RankCircuits.Cash.Proof.azr ℝ q15 q591)
   have q666 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q661 q662) q591
   have q667 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q663 q665 q666
   have q669 := RankCircuits.Cash.Proof.preB q13 _ _ _ 400 400 (@RankCircuits.Cash.Proof.epsL ℝ q15 q89)
   have q670 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 60 2 q669) rfl
   have q671 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q11 q68 q531 _ 60 60 (@RankCircuits.Cash.Proof.preB ℝ _ q13 _ q108 q108 400 400
     (@RankCircuits.Cash.Proof.epsL ℝ q15 q108))) rfl
   have q672 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q670 q671 (@RankCircuits.Cash.Proof.aj ℝ q15 q561 q653)
   have q673 := RankCircuits.Cash.Proof.preB q11 _ _ _ 60 60 (@RankCircuits.Cash.Proof.epsR ℝ q15 q68)
   have q674 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q673 rfl
   have q675 := RankCircuits.Cash.Proof.preB q13 _ _ _ 400 100 q203
   have q676 := RankCircuits.Cash.Proof.preB q11 _ _ _ 60 60 q675
   have q677 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q676 rfl
   have q678 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q674 q677 (@RankCircuits.Cash.Proof.ajs ℝ q15 q650 q572)
   have q679 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q672 q678 (@RankCircuits.Cash.Proof.ajs ℝ q15 q656 q655)
   have q680 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (RankCircuits.Cash.Proof.preL q11 _ _ _ 60 q669) rfl
   have q681 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q11 q68 q543 _ 60 60 (@RankCircuits.Cash.Proof.preB ℝ _ q13 _ q115 q115 400 400
     (@RankCircuits.Cash.Proof.epsL ℝ q15 q115))) rfl
   have q682 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q680 q681 (@RankCircuits.Cash.Proof.aj ℝ q15 q659 q580)
   have q683 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q679 q682 (@RankCircuits.Cash.Proof.aj ℝ q15 q661 q662)
   have q684 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q11 q68 q55 _ 60 60 (@RankCircuits.Cash.Proof.preB ℝ _ q13 _ q16 q16 400 400
     (@RankCircuits.Cash.Proof.epsL ℝ q15 q16))) rfl
   have q685 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q11 q68 q53 _ 60 60 (@RankCircuits.Cash.Proof.preB ℝ _ q13 _ q19 q19 400 400
     (@RankCircuits.Cash.Proof.epsL ℝ q15 q19))) rfl
   have q686 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q684 q685 (@RankCircuits.Cash.Proof.aj ℝ q15 q585 q586)
   have q687 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q683 q686 q666
   have q689 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q690 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q94) q623 q95 RankCircuits.Cash.Proof.z q623 q689 (@RankCircuits.Cash.Proof.azl ℝ q15 q623)
   let q691 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q446
   let q692 := RankCircuits.Cash.Proof.pre q13 100 RankCircuits.Cash.Proof.eps
   let q693 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q11 60 q692)
   let q694 := RankCircuits.Cash.Proof.node q691 q693
   have q695 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q690 (@RankCircuits.Cash.Proof.aj ℝ q15 q623 q694)
   have q696 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q93 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   let q697 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q11 60 q543)
   have q698 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q696 (@RankCircuits.Cash.Proof.azl ℝ q15 q697)
   let q699 := RankCircuits.Cash.Proof.node q623 q694
   have q700 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q695 q698 (@RankCircuits.Cash.Proof.aj ℝ q15 q699 q697)
   let q701 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre q11 60 q55)
   have q702 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q699 q697) (RankCircuits.Cash.Proof.node q701 q461)
   have q703 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q700 q702
   have q705 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q446) rfl
   have q706 := RankCircuits.Cash.Proof.preL q11 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q15 q692)
   have q707 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q706 rfl
   have q708 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q705 q707 (@RankCircuits.Cash.Proof.aj ℝ q15 q691 q693)
   have q709 := @RankCircuits.Cash.Proof.preL ℝ _ q11 RankCircuits.Cash.Proof.eps q531 q531 60 (@RankCircuits.Cash.Proof.epsL ℝ q15 q531)
   have q710 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q709 (@Eq.refl Bool true)
   have q711 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q708 q710 (@RankCircuits.Cash.Proof.ajs ℝ q15 q694 q623)
   have q712 := @RankCircuits.Cash.Proof.preL ℝ _ q11 RankCircuits.Cash.Proof.eps q543 q543 60 (@RankCircuits.Cash.Proof.epsL ℝ q15 q543)
   have q713 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q712 (@Eq.refl Bool true)
   have q714 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q711 q713 (@RankCircuits.Cash.Proof.aj ℝ q15 q699 q697)
   have q715 := @RankCircuits.Cash.Proof.preL ℝ _ q11 RankCircuits.Cash.Proof.eps q55 q55 60 (@RankCircuits.Cash.Proof.epsL ℝ q15 q55)
   have q716 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q715 (@Eq.refl Bool true)
   have q717 := @RankCircuits.Cash.Proof.preL ℝ _ q11 RankCircuits.Cash.Proof.eps q53 q53 60 (@RankCircuits.Cash.Proof.epsL ℝ q15 q53)
   have q718 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q717 (@Eq.refl Bool true)
   have q719 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q716 q718 (@RankCircuits.Cash.Proof.aj ℝ q15 q701 q461)
   have q720 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q714 q719 q702
   have q722 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q6) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q5 q9 q599 q21 _
     (@RankCircuits.Cash.Proof.normAtom ℝ q15 q5) q18 (@RankCircuits.Cash.Proof.aj ℝ _ q599 q21)) (@RankCircuits.Cash.Proof.both ℝ _ q599 q21 q111 q27 _ _ _ q109 q24 q25)) (@RankCircuits.Cash.Proof.right0 ℝ _ q111 q27 _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ q111) (@RankCircuits.Cash.Proof.aj ℝ _ _ q27))
   have q723 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q108 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q724 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q115
   have q725 := @RankCircuits.Cash.Proof.both ℝ _ q111 q724 q599 q118 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q723 q116 q25
   have q726 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q725 q17 q25
   have q727 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q115 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q728 := @RankCircuits.Cash.Proof.both ℝ _ q599 q118 q111 q724 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q109 q727 q25
   have q729 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q599 q118) q21 (RankCircuits.Cash.Proof.node q111 q724) q27 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q728 q24 q25
   have q730 := RankCircuits.Cash.Proof.normNeg _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q722 q726) q729
   let q731 := (s.mask.tag (Catalog.Fork.child f false)).rate - (q5 - q9)
   let q732 := |q731|
   let q733 := RankCircuits.Cash.Proof.pre q732 1 RankCircuits.Cash.Proof.eps
   let q734 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q733
   let q735 := RankCircuits.Cash.Proof.node q111 q734
   have q736 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q15 q734 q111) (@RankCircuits.Cash.Proof.aj ℝ q15 q735 q724)
   have q737 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q735 q724) q27
   have q738 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q736 q737
   have q739 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q732) q730 q738
   let q740 := |q731|
   let q741 := -q731
   have q742 := @And.right (0 ≤ q740) (q731 ≤ q740 ∧ q741 ≤ q740 ∧ (q740 = q731 ∨ q740 = q741)) (@RankCircuits.Cash.Rules.abs_rule ℝ q15 q731)
   have q743 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q739 (And.left (And.right q742))
   have q744 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q603 rfl
   have q745 := @RankCircuits.Cash.Proof.preR ℝ _ q13 q733 RankCircuits.Cash.Proof.eps q733 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q733)
   have q746 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q745 (@Eq.refl Bool true)
   let q747 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q531
   let q748 := RankCircuits.Cash.Proof.pre q13 400 q733
   let q749 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q748
   have q750 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q744 q746 (@RankCircuits.Cash.Proof.aj ℝ q15 q747 q749)
   have q751 := RankCircuits.Cash.Proof.preR q13 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q15 q115)
   have q752 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q751 rfl
   have q753 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q747 q749) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q543)
   have q754 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q750 q752 q753
   have q755 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q754 q52 (@RankCircuits.Cash.Proof.aj ℝ _ _ q56)
   have q756 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q743 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q48 rfl) q755
   have q757 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q543 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q758 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q531 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q759 := @RankCircuits.Cash.Proof.right0 ℝ _ q747 q749 q605 RankCircuits.Cash.Proof.z q749 q758 (@RankCircuits.Cash.Proof.azl ℝ q15 q749)
   let q760 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q692
   let q761 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ RankCircuits.Cash.Proof.eps) q760
   have q762 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q759 (@RankCircuits.Cash.Proof.aj ℝ q15 q761 q749)
   let q763 := RankCircuits.Cash.Proof.node q761 q749
   have q764 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q762 q757 (@RankCircuits.Cash.Proof.azr ℝ q15 q763)
   have q765 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 q55 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q766 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q55
   have q767 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q765 (@RankCircuits.Cash.Proof.aj ℝ q15 q766 q402)
   let q768 := RankCircuits.Cash.Proof.node q766 q402
   have q769 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q764 q767 (@RankCircuits.Cash.Proof.aj ℝ q15 q763 q768)
   have q771 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q733 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q772 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q733
   have q773 := @RankCircuits.Cash.Proof.normNeg ℝ _ q732 q734 q772 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q732) q771
   have q774 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q373 q773 (@RankCircuits.Cash.Proof.ajs ℝ q15 q380 q772)
   have q775 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q774 a
   have q776 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q745 rfl
   have q777 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q748) q393
   have q778 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q776 q389 q777
   have q779 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q775 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q48 rfl) q778
   have q780 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q779 (RankCircuits.Cash.Proof.heqMul _ _ _ q432 q437) (@RankCircuits.Cash.Proof.right1 ℝ _ _ q435 _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ _ q393 q435 _ _ q439 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q781 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q748 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q782 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 RankCircuits.Cash.Proof.eps (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
   have q783 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps) q760
   let q784 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps) q760
   have q785 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ RankCircuits.Cash.Proof.eps) q760 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps) q784 q782 q783
   have q786 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q785 q781 (@RankCircuits.Cash.Proof.azr ℝ q15 q784)
   have q787 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q786 (@RankCircuits.Cash.Proof.aj ℝ q15 q784 q768)
   have q790 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q791 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32
   have q792 := @RankCircuits.Cash.Proof.normNeg ℝ _ q31 q33 q791 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q31) q790
   have q793 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q373 q792 (@RankCircuits.Cash.Proof.aj ℝ q15 q380 q791)
   have q794 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q793 b
   have q795 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q58 rfl
   have q796 := @RankCircuits.Cash.Proof.aj ℝ q15 q393 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q60)
   have q797 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q389 q795 q796
   have q798 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q794 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q48 rfl) q797
   have q799 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q798 (RankCircuits.Cash.Proof.heqMul _ _ _ q432 q437) (@RankCircuits.Cash.Proof.left0 ℝ _ q393 _ _ _ _
     (@RankCircuits.Cash.Proof.right1 ℝ _ _ q435 q393 _ _ q439 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q800 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q801 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 RankCircuits.Cash.Proof.eps (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) rfl
   have q802 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ RankCircuits.Cash.Proof.eps) q760
   let q803 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ RankCircuits.Cash.Proof.eps) q760
   have q804 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps) q760 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨6, 0, 0⟩ RankCircuits.Cash.Proof.eps) q803 q801 q802
   have q805 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q804 q800 (@RankCircuits.Cash.Proof.azr ℝ q15 q803)
   have q807 := Grains.Proof.step _ _ _ q46 (@Grains.Proof.head _ q13 1000000 _ (@Grains.Proof.tail q11 _ 64 _ q45)) 0 100 _ 100 _ _ (Grains.Proof.nil q13) rfl
   have q808 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q43 q44) (Grains.Proof.head _ _ _ _ q45) 0 0 _ 100000000 RankCircuits.Cash.Proof.eps q692 q807 rfl
   have q809 := Grains.Proof.step _ _ _ q43 q44 0 0 _ 6400000000 RankCircuits.Cash.Proof.eps q692 q808 rfl
   have q810 := Grains.Proof.step _ _ _ q42 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 204800000000 RankCircuits.Cash.Proof.eps q692 q809 rfl
   have q811 := Grains.Proof.step _ _ _ q41 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 6553600000000 RankCircuits.Cash.Proof.eps q692 q810 rfl
   have q812 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q40 0 0 _ 6553600000000 RankCircuits.Cash.Proof.eps q692 q811 rfl
   let q813 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q692
   have q814 := Grains.Proof.repay 1000000 6553600000000 13 RankCircuits.Cash.Proof.eps q692 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q813) (Grains.Proof.b_one 1000000 rfl) q812 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q815 := @RankCircuits.Cash.Proof.hpos ℝ q15 (⟨3, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q816 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨3, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 6, 0⟩) q203 rfl
   have q817 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨3, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q692) rfl
   have q818 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨3, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q692)
   have q819 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q816 q817 q818
   have q820 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q814 q815 q819
   have q821 := Grains.Proof.pre_pos _ 100 _ q47 Grains.Proof.eps_pos
   have q822 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q821 rfl
   have q823 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ RankCircuits.Cash.Proof.eps) q813
   have q824 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 q692 (⟨3, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q825 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q824 q823
   have q826 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q820 q822 q825
   have q827 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 RankCircuits.Cash.Proof.eps (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
   have q828 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q692 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q829 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q827 q828 q25
   have q831 := fun (q1 : ¬2 * q3 + 2 * q4 - q5 - q6 - q7 - 2 * q9 ≤ 0 + q10 / q12 + 1 / q14) => have q157 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q156 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q202 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q157 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q158 rfl) q201 :); have q248 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q202
     (RankCircuits.Cash.Proof.heqMul _ _ _ q234 q238) q247 :); have q284 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q248 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q249 rfl) q283 :);
     have q327 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q284 (RankCircuits.Cash.Proof.heqMul _ _ _ q306 q315) q326 :); have q361 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q327
     (Grains.Proof.pos (⟨1, 0, 0⟩) _ q360 rfl) q359 :); have q526 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q361 q510 q525 :);
     have q557 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q509 rfl) q526 q556 :); have q594 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q557 (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q360 rfl) q593 :); have q668 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q594 q648 q667 :);
     have q688 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q360 rfl) q668 q687 :); have q704 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q98 q688 q703 :);
     have q721 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q64 rfl) q704 q720 :); have q770 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q721 q756 q769 :);
     have q788 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q770 q780 q787 :);
     have q789 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q63 q788 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q784 q768 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q784)
     (@RankCircuits.Cash.Proof.both ℝ _ q56 q54 q766 q402 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q55 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q53 _ _ (@Eq.refl Bool true)) q25)
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q806 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q789 q799 q805 :);
     have q830 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q806 q826 q829 :); (RankCircuits.Cash.Proof.hfalse q830 :)
   exact Classical.byContradiction q831)

set_option maxHeartbeats 4000000 in
/-- Job net-risk bound with frozen fee, by the above and reset calmness. -/
theorem priced_job (j : B.Job fast) : s.Priced (s.job j) (s.jobFee j) := by
  cases j with
  | @reset α a b _ _ m =>
    have g := (B.small_reset m).sub (m := a.slots) (by rw [SlotList.bag_prod]; exact le_self_add)
    exact s.priced_stub (s.mask.portfolio a) (s.mask.portfolio b) (s.charge a b)
      (fun r => r.has g.fits (by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 : ℝ := Nat.cast (SlotList.size (Bundle.slots a))
                                  let q3 : ℝ := Nat.cast (Scale.T P.s)
                                  let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                  have q5 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                  have q6 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q5) rfl
                                  have q7 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q6
                                  have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q5) rfl
                                  have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 4 q5) rfl
                                  have q10 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q7 q8) q9
                                  have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 8 1 q5) rfl
                                  have q12 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q10 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q11
                                  have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 9 9 q5) rfl
                                  have q14 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q12 q13
                                  have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 18 18 q5) rfl
                                  have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q14 q15
                                  have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 36 1 q5) rfl
                                  have q18 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q16 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q17
                                  have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 37 37 q5) rfl
                                  have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q19
                                  have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 74 1 q5) rfl
                                  have q22 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q20 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q21
                                  have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 75 75 q5) rfl
                                  have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q23
                                  have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 150 150 q5) rfl
                                  have q26 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q24 q25
                                  let q27 := RankCircuits.Cash.Proof.pre q3 300 RankCircuits.Cash.Proof.eps
                                  have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q29 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q26 q28) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                  let q31 : ℝ := Nat.cast P.s.M
                                  have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q31 _ _ _ 2 2 q5) rfl
                                  have q33 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _))
                                    (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ _ _ _ _ 1 1 q5) rfl)) q32
                                  have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q31 _ _ _ 4 1 q5) rfl
                                  have q35 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q33 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q31) q34
                                  have q36 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 P.s.M 5) q35
                                  have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q38 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q37
                                  let q39 := RankCircuits.Cash.Proof.pre q31 5 RankCircuits.Cash.Proof.eps
                                  have q40 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q39) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps))
                                  have q41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q36 q38 q40
                                  have q42 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size (Bundle.slots a)) (P.s.M ^ 5) (Cabinet.Small.size g)
                                  have q44 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                  have q45 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q44
                                  have q46 := Grains.Proof.lower _ _ _ q45 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                  have q47 := Grains.Proof.lower _ _ _ q46 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                  have q48 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                  have q49 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                  have q50 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q47 q48) (Grains.Proof.head _ _ _ _ q49)
                                  have q51 := Grains.Proof.step _ _ _ q50 (@Grains.Proof.head q31 q3 1000000 _ (@Grains.Proof.tail _ q31 64 _ q49)) 0 300 _ 300 _ _ (Grains.Proof.nil q3) rfl
                                  have q52 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q47 q48) (Grains.Proof.head _ _ _ _ q49) 5 0 _ 299999995 RankCircuits.Cash.Proof.eps q27 q51 rfl
                                  have q53 := Grains.Proof.step _ _ _ q47 q48 0 0 _ 19199999680 q39 q27 q52 rfl
                                  have q54 := Grains.Proof.step _ _ _ q46 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 614399989760 q39 q27 q53 rfl
                                  have q55 := Grains.Proof.step _ _ _ q45 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 19660799672320 q39 q27 q54 rfl
                                  have q56 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 19660799672320 q39 q27 q55 rfl
                                  let q57 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q27
                                  have q58 := Grains.Proof.repay 1000000 19660799672320 13 q39 q27 (RankCircuits.Cash.Proof.node q57 (RankCircuits.Cash.Proof.leaf
                                    ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q39)) (Grains.Proof.b_one 1000000 rfl) q56 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                  have q59 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                  have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                    (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q27) rfl
                                  have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                    (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q39) rfl
                                  let q62 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q39
                                  have q63 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q27) q62
                                  have q64 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q60 q61 q63
                                  have q65 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q58 q59 q64
                                  have q66 := Grains.Proof.lower _ _ _ q50 (@Grains.Proof.head q31 q3 1000000 _ (@Grains.Proof.tail _ q31 64 _ q49))
                                  have q67 := Grains.Proof.pre_pos _ 300 _ q66 Grains.Proof.eps_pos
                                  have q68 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q67 rfl
                                  have q69 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q27 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                    (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                  have q70 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q69 (@RankCircuits.Cash.Proof.aj ℝ q4 q57 q62)
                                  have q71 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q65 q68 q70
                                  have q73 := fun (q1 : ¬q2 ≤ q3 ^ 300) => have q30 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q29 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                    have q43 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q30 (RankCircuits.Cash.Proof.certify _ _ _ _ q41 q42) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q37
                                    (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q72 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q43 q71
                                    (@RankCircuits.Cash.Proof.both ℝ _ _ _ q57 q62 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q27 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q39 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                                    (RankCircuits.Cash.Proof.hfalse q72 :)
                                  exact Classical.byContradiction q73))) (fun n => by (set_option backward.isDefEq.respectTransparency false in
                                                                                       rename_i qi1 qi2 qi3
                                                                                       let q2 := delta qi3.w (Mask.portfolio s.mask a) (Mask.portfolio s.mask b)
                                                                                       let q3 : ℝ := Nat.cast P.s.G
                                                                                       let q4 := q3 ^ 58
                                                                                       let q5 : ℝ := Nat.cast (Scale.T P.s)
                                                                                       let q6 := q5 ^ 300
                                                                                       have q7 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                                       have q8 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q7
                                                                                       have q9 := Grains.Proof.lower _ _ _ q8 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                                       have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                         (Scale.grain P.s)))))
                                                                                       have q11 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                         (Scale.grain P.s)))))
                                                                                       have q12 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                         (Scale.grain P.s)))))
                                                                                       have q13 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q10 q11) (Grains.Proof.head _ _ _ _ q12)
                                                                                       have q14 := Grains.Proof.lower _ _ _ q13 (@Grains.Proof.head _ q5 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q12))
                                                                                       have q15 := Grains.Proof.pre_pos _ 300 _ q14 Grains.Proof.eps_pos
                                                                                       have q16 := Grains.Proof.pre_pos _ 58 _ (Grains.Proof.lower _ _ _ q10 q11) Grains.Proof.eps_pos
                                                                                       let q17 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                       have q18 := @RankCircuits.Cash.Proof.normAtom ℝ q17 (Shape.vol α)
                                                                                       have q19 := @RankCircuits.Cash.Proof.azl ℝ q17 RankCircuits.Cash.Proof.z
                                                                                       have q20 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q17) q19
                                                                                       let q21 := RankCircuits.Cash.Proof.pre (Shape.vol α) 1 RankCircuits.Cash.Proof.eps
                                                                                       have q22 := @RankCircuits.Cash.Proof.azr ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21)
                                                                                       have q23 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q18 q20 q22
                                                                                       have q24 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q23 (@Shape.vol_nonneg P.g α)
                                                                                       have q25 := RankCircuits.Cash.Proof.preR q5 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q17 q21)
                                                                                       have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                                                                                       have q27 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q24 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q26
                                                                                       have q28 := @RankCircuits.Cash.Proof.normAtom ℝ q17 (charge s a b)
                                                                                       have q29 := @RankCircuits.Cash.Rules.div_rule ℝ q17 (Shape.vol α) q4
                                                                                       let q30 := RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                                                       have q31 := RankCircuits.Cash.Proof.preL (Shape.vol α) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q17 q30)
                                                                                       have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 (@Eq.refl Bool true)
                                                                                       have q33 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q18 (@RankCircuits.Cash.Proof.normAtom ℝ q17 (q4⁻¹)) q32
                                                                                       have q34 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q28 (Eq.trans q29 q33) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                       let q35 := RankCircuits.Cash.Proof.pre q6⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                                                       have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q17 q35) (@Eq.refl Bool true)
                                                                                       have q37 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q17) (@RankCircuits.Cash.Proof.normAtom ℝ q17 (q6⁻¹)) q36
                                                                                       have q38 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q17 1 q6) q37
                                                                                       have q39 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q34 q38 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                       let q40 := RankCircuits.Cash.Proof.pre (charge s a b) 1 RankCircuits.Cash.Proof.eps
                                                                                       have q41 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                       have q42 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                       let q43 := RankCircuits.Cash.Proof.pre (Shape.vol α) 1 q30
                                                                                       have q44 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                       have q45 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q42 q44 q19
                                                                                       have q46 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q41 q45 q19
                                                                                       let q47 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                                                                       let q48 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47
                                                                                       let q49 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q40
                                                                                       have q50 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.node q49 q48) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                                         ⟨0, 1, 0⟩ q35) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43))
                                                                                       have q51 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q17 q48 q49) q50
                                                                                       have q52 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q17 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q39 q46) q51
                                                                                       have q54 := RankCircuits.Cash.Proof.preR q5 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q17 q40)
                                                                                       have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q54 rfl
                                                                                       have q56 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q47 RankCircuits.Cash.Proof.eps q47 300 (@RankCircuits.Cash.Proof.epsR ℝ q17 q47)
                                                                                       have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 (@Eq.refl Bool true)
                                                                                       let q58 := RankCircuits.Cash.Proof.pre q5 300 q40
                                                                                       let q59 := RankCircuits.Cash.Proof.pre q5 300 q47
                                                                                       have q60 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q58) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q59)
                                                                                       have q61 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q55 q57 q60
                                                                                       have q62 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q35 RankCircuits.Cash.Proof.eps q35 300 (@RankCircuits.Cash.Proof.epsR ℝ q17 q35)
                                                                                       have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q62 (@Eq.refl Bool true)
                                                                                       have q64 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q43 RankCircuits.Cash.Proof.eps q43 300 (@RankCircuits.Cash.Proof.epsR ℝ q17 q43)
                                                                                       have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q64 (@Eq.refl Bool true)
                                                                                       let q66 := RankCircuits.Cash.Proof.pre q5 300 q35
                                                                                       let q67 := RankCircuits.Cash.Proof.pre q5 300 q43
                                                                                       have q68 := @RankCircuits.Cash.Proof.ajs ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q66) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q67)
                                                                                       have q69 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q63 q65 q68
                                                                                       have q70 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q61 q69 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                       have q72 := @RankCircuits.Cash.Proof.epsL ℝ q17 RankCircuits.Cash.Proof.eps
                                                                                       have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q72) rfl
                                                                                       have q74 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q5 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q5)) q73
                                                                                       have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 2 q72) rfl
                                                                                       have q76 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q74 q75
                                                                                       have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 4 4 q72) rfl
                                                                                       have q78 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q76 q77
                                                                                       have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 8 1 q72) rfl
                                                                                       have q80 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q78 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q5) q79
                                                                                       have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 9 9 q72) rfl
                                                                                       have q82 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q80 q81
                                                                                       have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 18 18 q72) rfl
                                                                                       have q84 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q82 q83
                                                                                       have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 36 1 q72) rfl
                                                                                       have q86 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q84 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q5) q85
                                                                                       have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 37 37 q72) rfl
                                                                                       have q88 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q86 q87
                                                                                       have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 74 1 q72) rfl
                                                                                       have q90 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q88 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q5) q89
                                                                                       have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 75 75 q72) rfl
                                                                                       have q92 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q90 q91
                                                                                       have q93 := RankCircuits.Cash.Proof.preB q5 _ _ _ 150 150 q72
                                                                                       have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q93 rfl
                                                                                       have q95 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q92 q94
                                                                                       have q96 := RankCircuits.Cash.Proof.preL q5 _ _ _ 300 (@RankCircuits.Cash.Proof.epsL ℝ q17 q35)
                                                                                       have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q96 rfl
                                                                                       let q98 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q66
                                                                                       have q99 := @RankCircuits.Cash.Proof.ajs ℝ q17 q98 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                       have q100 := Grains.Proof.invert _ _ _ _ _ q95 (@RankCircuits.Cash.Proof.normAtom ℝ q17 (q6⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q97 q99
                                                                                       have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q72 rfl
                                                                                       have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q66) (@Eq.refl Bool true)
                                                                                       have q103 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q98
                                                                                       have q104 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q98 (RankCircuits.Cash.Proof.leaf
                                                                                         ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q98 (RankCircuits.Cash.Proof.node
                                                                                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q98) q101 q102 q103
                                                                                       let q106 := RankCircuits.Cash.Proof.pre q3 58 RankCircuits.Cash.Proof.eps
                                                                                       have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q17 q106) rfl
                                                                                       have q108 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q58 RankCircuits.Cash.Proof.eps q58 58 (@RankCircuits.Cash.Proof.epsR ℝ q17 q58)
                                                                                       have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q108 (@Eq.refl Bool true)
                                                                                       have q110 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q59 RankCircuits.Cash.Proof.eps q59 58 (@RankCircuits.Cash.Proof.epsR ℝ q17 q59)
                                                                                       have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q110 (@Eq.refl Bool true)
                                                                                       let q112 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 58 q58)
                                                                                       let q113 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 58 q59)
                                                                                       have q114 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q109 q111 (@RankCircuits.Cash.Proof.aj ℝ q17 q112 q113)
                                                                                       have q115 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q107 q114 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                       have q116 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q67 RankCircuits.Cash.Proof.eps q67 58 (@RankCircuits.Cash.Proof.epsR ℝ q17 q67)
                                                                                       have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q116 (@Eq.refl Bool true)
                                                                                       let q118 := RankCircuits.Cash.Proof.pre q3 58 q67
                                                                                       have q119 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q112 q113) (RankCircuits.Cash.Proof.leaf
                                                                                         ⟨0, 1, 0⟩ q106)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q118)
                                                                                       have q120 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q115 q117 q119
                                                                                       have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q72) rfl
                                                                                       have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q72) rfl
                                                                                       have q124 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ q17 q3)) q123
                                                                                       have q125 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q124 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q3) q122
                                                                                       have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 3 q72) rfl
                                                                                       have q127 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q125 q126
                                                                                       have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 1 q72) rfl
                                                                                       have q129 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q127 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q3) q128
                                                                                       have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 7 7 q72) rfl
                                                                                       have q131 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q129 q130
                                                                                       have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 14 14 q72) rfl
                                                                                       have q133 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q131 q132
                                                                                       have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 28 1 q72) rfl
                                                                                       have q135 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q133 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q3) q134
                                                                                       have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 29 29 q72) rfl
                                                                                       have q137 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q135 q136
                                                                                       have q138 := RankCircuits.Cash.Proof.preL q3 _ _ _ 58 (@RankCircuits.Cash.Proof.epsL ℝ q17 q30)
                                                                                       have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q138 rfl
                                                                                       have q140 := @RankCircuits.Cash.Proof.ajs ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 58 q30))
                                                                                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                       have q141 := Grains.Proof.invert _ _ _ _ _ q137 (@RankCircuits.Cash.Proof.normAtom ℝ q17 (q4⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q16 rfl) q139 q140
                                                                                       have q142 := @RankCircuits.Cash.Proof.preR ℝ _ (Shape.vol α) q30 RankCircuits.Cash.Proof.eps q30 1 (@RankCircuits.Cash.Proof.epsR ℝ q17 q30)
                                                                                       have q143 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q30 q21 q43 300 q142
                                                                                       let q144 := RankCircuits.Cash.Proof.pre q5 300 q21
                                                                                       have q145 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q30 q144 q67 58 q143
                                                                                       have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q145 rfl
                                                                                       have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q17 q144) (@Eq.refl Bool true)
                                                                                       have q148 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q144) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q118)
                                                                                       have q149 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q147 q146 q148
                                                                                       have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q106) rfl
                                                                                       have q153 := @RankCircuits.Cash.Proof.preL ℝ _ q3 RankCircuits.Cash.Proof.eps q58 q58 58 (@RankCircuits.Cash.Proof.epsL ℝ q17 q58)
                                                                                       have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q153 (@Eq.refl Bool true)
                                                                                       have q155 := @RankCircuits.Cash.Proof.preL ℝ _ q3 RankCircuits.Cash.Proof.eps q59 q59 58 (@RankCircuits.Cash.Proof.epsL ℝ q17 q59)
                                                                                       have q156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q155 (@Eq.refl Bool true)
                                                                                       have q157 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q154 q156 (@RankCircuits.Cash.Proof.aj ℝ q17 q112 q113)
                                                                                       have q158 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q152 q157 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                       let q160 := q2 - charge s a b
                                                                                       let q161 := |q160|
                                                                                       have q162 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q17 q2)
                                                                                         (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ q49 q28 q41) (@RankCircuits.Cash.Proof.ajs ℝ q17 q48 q49)
                                                                                       have q163 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                       have q164 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                       let q165 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q47
                                                                                       have q166 := @RankCircuits.Cash.Proof.both ℝ _ q49 q48 (RankCircuits.Cash.Proof.leaf
                                                                                         ⟨1, 0, 0⟩ q40) q165 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q163 q164 q19
                                                                                       let q167 := RankCircuits.Cash.Proof.pre q161 1 RankCircuits.Cash.Proof.eps
                                                                                       let q168 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q167
                                                                                       have q169 := @RankCircuits.Cash.Proof.aj ℝ q17 q168 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q40) q165)
                                                                                       have q170 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q17 q161)
                                                                                         (RankCircuits.Cash.Proof.normNeg _ _ _ q162 q166) q169
                                                                                       let q171 := |q160|
                                                                                       let q172 := -q160
                                                                                       have q173 := @And.right (0 ≤ q171) (q160 ≤ q171 ∧ q172 ≤ q171 ∧ (q171 = q160 ∨ q171 = q172)) (@RankCircuits.Cash.Rules.abs_rule ℝ q17 q160)
                                                                                       have q174 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q170 (And.left q173)
                                                                                       have q175 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q167 RankCircuits.Cash.Proof.eps q167 300 (@RankCircuits.Cash.Proof.epsR ℝ q17 q167)
                                                                                       have q176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q175 (@Eq.refl Bool true)
                                                                                       have q177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
                                                                                       have q178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q56 rfl
                                                                                       let q179 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q58
                                                                                       let q180 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q59
                                                                                       have q181 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q177 q178 (@RankCircuits.Cash.Proof.aj ℝ q17 q179 q180)
                                                                                       have q182 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 300 q167))
                                                                                         (RankCircuits.Cash.Proof.node q179 q180)
                                                                                       have q183 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q176 q181 q182
                                                                                       have q184 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q174 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q183
                                                                                       have q186 := Grains.Proof.pre_pos _ 400 _ q14 Grains.Proof.eps_pos
                                                                                       let q187 := RankCircuits.Cash.Proof.pre q5 400 RankCircuits.Cash.Proof.eps
                                                                                       have q188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q17 q187) rfl
                                                                                       have q189 := RankCircuits.Cash.Proof.preB q5 _ _ _ 300 400 (@RankCircuits.Cash.Proof.epsR ℝ q17 q167)
                                                                                       have q190 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q189 rfl
                                                                                       let q191 := RankCircuits.Cash.Proof.pre q5 700 q167
                                                                                       have q192 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q187) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q191)
                                                                                       have q193 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q188 q190 q192
                                                                                       let q195 := q5 ^ 400
                                                                                       let q196 := RankCircuits.Cash.Proof.pre q195⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                                                       have q197 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q17 q196) (@Eq.refl Bool true)
                                                                                       have q198 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q17) (@RankCircuits.Cash.Proof.normAtom ℝ q17 (q195⁻¹)) q197
                                                                                       have q199 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q17 1 q195) q198
                                                                                       have q200 := @RankCircuits.Cash.Proof.cLeaf ℝ q17 q167 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                       let q201 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q167
                                                                                       have q202 := @RankCircuits.Cash.Proof.normNeg ℝ _ q161 q168 q201 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q161) q200
                                                                                       let q203 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q196
                                                                                       have q204 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q199 q202 (@RankCircuits.Cash.Proof.ajs ℝ q17 q203 q201)
                                                                                       have q205 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q204 (@Near.charge _ _ _ _ _ _ _ _ _ qi1 qi2 n m)
                                                                                       have q206 := RankCircuits.Cash.Proof.preR q5 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q17 q167)
                                                                                       have q207 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q206 rfl
                                                                                       have q208 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q196 RankCircuits.Cash.Proof.eps q196 400 (@RankCircuits.Cash.Proof.epsR ℝ q17 q196)
                                                                                       have q209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q208 (@Eq.refl Bool true)
                                                                                       let q210 := RankCircuits.Cash.Proof.pre q5 400 q196
                                                                                       let q211 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q210
                                                                                       have q212 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 400 q167)) q211
                                                                                       have q213 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q207 q209 q212
                                                                                       have q214 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q205 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q186 rfl) q213
                                                                                       have q215 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 3 3 q72) rfl
                                                                                       have q216 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 1 q72) rfl
                                                                                       have q217 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q74 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q5) q216
                                                                                       have q218 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q217 q215
                                                                                       have q219 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 6 6 q72) rfl
                                                                                       have q220 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q218 q219
                                                                                       have q221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 12 12 q72) rfl
                                                                                       have q222 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q220 q221
                                                                                       have q223 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 24 1 q72) rfl
                                                                                       have q224 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q222 (@RankCircuits.Cash.Proof.normAtom ℝ q17 q5) q223
                                                                                       have q225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 25 25 q72) rfl
                                                                                       have q226 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q224 q225
                                                                                       have q227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 50 50 q72) rfl
                                                                                       have q228 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q226 q227
                                                                                       have q229 := RankCircuits.Cash.Proof.preB q5 _ _ _ 100 100 q72
                                                                                       have q230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q229 rfl
                                                                                       have q231 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q228 q230
                                                                                       have q232 := RankCircuits.Cash.Proof.preB q5 _ _ _ 200 200 q72
                                                                                       have q233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q232 rfl
                                                                                       have q234 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q231 q233
                                                                                       have q235 := RankCircuits.Cash.Proof.preL q5 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q17 q196)
                                                                                       have q236 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q235 rfl
                                                                                       have q237 := @RankCircuits.Cash.Proof.ajs ℝ q17 q211 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                       have q238 := Grains.Proof.invert q195 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q187) q203 q211 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                                         ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q211) q234 (@RankCircuits.Cash.Proof.normAtom ℝ q17 (q195⁻¹)) (Grains.Proof.pos
                                                                                         (⟨1, 0, 0⟩) _ q186 rfl) q236 q237
                                                                                       have q239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q72 rfl
                                                                                       have q240 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q210) (@Eq.refl Bool true)
                                                                                       have q241 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                                                         ⟨0, 1, 0⟩ q210)
                                                                                       have q242 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q239 q240 q241
                                                                                       have q243 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q214 (RankCircuits.Cash.Proof.heqMul _ _ _ q238 q242)
                                                                                         (@RankCircuits.Cash.Proof.both ℝ _ _ q211 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q210 _ _
                                                                                         (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
                                                                                       let q244 := RankCircuits.Cash.Proof.pre q5 300 RankCircuits.Cash.Proof.eps
                                                                                       have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q17 q244) rfl
                                                                                       have q246 := RankCircuits.Cash.Proof.preB q5 _ _ _ 400 300 (@RankCircuits.Cash.Proof.epsR ℝ q17 q167)
                                                                                       have q247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q246 rfl
                                                                                       have q248 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q244) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q191)
                                                                                       have q249 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q245 q247 q248
                                                                                       have q250 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q243 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q249
                                                                                       have q252 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q244) rfl
                                                                                       have q253 := RankCircuits.Cash.Proof.preB q5 _ _ _ 300 100 q72
                                                                                       have q254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q253 rfl
                                                                                       have q255 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q252 q254 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                       have q257 := Grains.Proof.step _ _ _ q13 (@Grains.Proof.head _ q5 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q12)) 0 100 _ 100 _ _ (Grains.Proof.nil q5) rfl
                                                                                       let q258 := RankCircuits.Cash.Proof.pre q5 100 RankCircuits.Cash.Proof.eps
                                                                                       have q259 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q10 q11)
                                                                                         (Grains.Proof.head _ _ _ _ q12) 0 0 _ 100000000 RankCircuits.Cash.Proof.eps q258 q257 rfl
                                                                                       have q260 := Grains.Proof.step _ _ _ q10 q11 0 0 _ 6400000000 RankCircuits.Cash.Proof.eps q258 q259 rfl
                                                                                       have q261 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                         (Scale.grain P.s))))) 0 0 _ 204800000000 RankCircuits.Cash.Proof.eps q258 q260 rfl
                                                                                       have q262 := Grains.Proof.step _ _ _ q8 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                         (Scale.grain P.s)))) 0 0 _ 6553600000000 RankCircuits.Cash.Proof.eps q258 q261 rfl
                                                                                       have q263 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q7 0 0 _ 6553600000000 RankCircuits.Cash.Proof.eps q258 q262 rfl
                                                                                       let q264 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q258
                                                                                       have q265 := Grains.Proof.repay 1000000 6553600000000 13 RankCircuits.Cash.Proof.eps q258 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                                         ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q264)
                                                                                         (Grains.Proof.b_one 1000000 rfl) q263 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                       have q266 := @RankCircuits.Cash.Proof.hpos ℝ q17 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                                                       have q267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q72 rfl
                                                                                       have q268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q17 q258) rfl
                                                                                       have q269 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                                                         ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q258)
                                                                                       have q270 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q267 q268 q269
                                                                                       have q271 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q265 q266 q270
                                                                                       have q272 := Grains.Proof.pre_pos _ 100 _ q14 Grains.Proof.eps_pos
                                                                                       have q273 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q272 rfl
                                                                                       have q274 := @RankCircuits.Cash.Proof.aj ℝ q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q264
                                                                                       have q275 := @RankCircuits.Cash.Proof.aLeaf ℝ q17 q258 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                         (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                         (⟨1, 0, 0⟩) rfl
                                                                                       have q276 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q275 q274
                                                                                       have q277 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q271 q273 q276
                                                                                       have q279 := fun (q1 : ¬q2 ≤ charge s a b + Shape.vol α / q4 + 1 / q6) =>
                                                                                         have q53 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q52 (@RankCircuits.Cash.Proof.negLE ℝ _ q2 _ q1) :);
                                                                                         have q71 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q53 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q70 :);
                                                                                         have q105 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q71 (RankCircuits.Cash.Proof.heqMul _ _ _ q100 q104)
                                                                                         (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q98 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q98 _ _
                                                                                         (@RankCircuits.Cash.Proof.cLeaf ℝ _ q66 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                                         have q121 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q105 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q16 rfl) q120 :);
                                                                                         have q150 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q121 (RankCircuits.Cash.Proof.heqMul _ _ _ q141 q149)
                                                                                         (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q118 _ _
                                                                                         (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                                         have q151 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q27 q150
                                                                                         (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q144 _ _ (@Eq.refl Bool true))
                                                                                         (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q159 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
                                                                                         (⟨1, 0, 0⟩) _ q16 rfl) q151 q158 :); have q185 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q159 q184
                                                                                         (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q179 q180 _ _ _
                                                                                         (@RankCircuits.Cash.Proof.cLeaf ℝ _ q58 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q59 _ _ (@Eq.refl Bool true)) q19)
                                                                                         (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q194 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q185 (Grains.Proof.pos
                                                                                         (⟨1, 0, 0⟩) _ q186 rfl) q193 :);
                                                                                         have q251 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q194 q250
                                                                                         (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q191 _ _
                                                                                         (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q256 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _
                                                                                         (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q251 q255 :); have q278 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q256 q277
                                                                                         (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q264 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                                                                         (@RankCircuits.Cash.Proof.cLeaf ℝ _ q258 _ _ (@Eq.refl Bool true)) q19) :); (RankCircuits.Cash.Proof.hfalse q278 :)
                                                                                       exact Classical.byContradiction q279))
  | split f m => exact s.priced_fork (B.split m)

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
