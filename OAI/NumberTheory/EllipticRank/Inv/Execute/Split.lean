-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Execute.Represents
public import OAI.NumberTheory.EllipticRank.Inv.Price.Risk

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

/-- Reference split instruction: input b, output kernel k and image i. -/
structure Op (P : Palette) where
  K : Shape P.g
  I : Shape P.g
  b : Bundle P.W (K.prod I)
  k : Bundle P.W K
  i : Bundle P.W I

variable {ι : Type} [Fintype ι]

namespace Op

abbrev shape (p : P.Op) := p.K.prod p.I
abbrev result (p : P.Op) := p.k.prod p.i

/-- Instruction for a reset (or identity): empty image. -/
@[implicit_reducible] def stub {K} (a b : Bundle P.W K) : P.Op :=
  ⟨_,_,a.stub,b,.nil _⟩

/-- Batch as one instruction. -/
@[implicit_reducible] def pi (p : ι → P.Op) : P.Op :=
  ⟨_,_,.fuse (fun j => (p j).b),.pi (fun j => (p j).k),.pi (fun j => (p j).i)⟩

variable (p : ι → P.Op)

theorem pi_vol : (pi p).shape.vol = ∑ j, (p j).shape.vol := by
  simp [shape,pi,Shape.vol_prod,Shape.vol_pi,finsum_eq_sum_of_fintype,Finset.sum_add_distrib]

theorem pi_input : (pi p).b.l.bag = ∑ j, (p j).b.l.bag :=
  SlotList.bag_pi _

theorem pi_result : (pi p).result.l.bag = ∑ j, (p j).result.l.bag := by
  simp only [result,pi,_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.port_seed, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_stub, _root_.OAI.NumberTheory.EllipticRank.Inv.Coupon.slots_saw, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Stamp.l_one, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.l_portfolio, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_copies, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_key, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_fuse, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_aux, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi,Finset.sum_add_distrib]

variable {μ : P.Mask}

/-- Effect on cargo. -/
def Action (μ : P.Mask) (q : P.Op) (a b : P.Cargo) : Prop :=
  μ.Represents q.b a ∧ μ.Represents q.result b

theorem action_stub {K} {a b : Bundle P.W K} {m n}
    (ha : μ.Represents a m) (hb : μ.Represents b n) : Action μ (stub a b) m n := by
  refine ⟨ha,?_⟩
  simp only [Mask.Represents,result,stub,_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.port_seed, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_stub, _root_.OAI.NumberTheory.EllipticRank.Inv.Coupon.slots_saw, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Stamp.l_one, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.l_portfolio, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_copies, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_key, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_fuse, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_aux, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi,add_zero]
  exact hb

theorem action_pi {a b : ι → P.Cargo} (h : ∀ j, Action μ (p j) (a j) (b j)) :
    Action μ (pi p) (∑ j, a j) (∑ j, b j) := by
  simp only [Action,Mask.Represents,map_sum]
  rw [pi_result,pi_input]
  exact ⟨Finset.sum_congr rfl (fun j _ => (h j).1),Finset.sum_congr rfl (fun j _ => (h j).2)⟩

end Op

namespace Seal
variable {s : Seal W B} {x y : State W}

/-- Net risk bound for one instruction: charge f plus slack.
Subtract twice projection price in a possibly different ready state. -/
def Priced (s : Seal W B) (p : P.Op) (f : ℝ) : Prop :=
  ∀ ⦃x z : State W⦄, s.Near x → Ready B.toCabinet s.mask z ((P.s.T : ℝ)^300) →
    x.w.risk p.b p.k p.i - 2 * z.w.q.proj p.b ≤
      f + p.shape.vol / (P.s.G : ℝ)^58 + 1 / (P.s.T : ℝ)^300

/-- Like `Priced`, for a fused instruction (both states Near; frame constraints). -/
def Covered (s : Seal W B) (p : P.Op) (f : ℝ) : Prop :=
  s.Frame p.b → s.Frame p.result →
  ∀ {x y}, s.Near x → s.Near y →
    x.w.risk p.b p.k p.i - 2 * y.w.q.proj p.b ≤
      f + p.shape.vol / (P.s.G : ℝ)^58 + 1 / (P.s.T : ℝ)^200

theorem Near.proj_lower (n : s.Near x) (p : ι → P.Op) (e : s.Frame (Op.pi p).b)
    (f : ι → ℝ)
    (price : ∀ j z, Ready B.toCabinet s.mask z ((P.s.T : ℝ)^300) →
      f j ≤ (z : State W).w.q.proj (p j).b) :
    ∑ j, f j ≤ x.w.q.proj (Op.pi p).b := by
  have same := Bundle.proj_fuse (P := Clock.dry) (fun j => (p j).b) 1
  exact le_trans (n.peel (fun j => (p j).b.proj 0 1) (e.rich n)
    (e.size.trans (by (set_option backward.isDefEq.respectTransparency false in
                       let q2 := Scale.T P.s
                       let q3 := q2 ^ 170
                       let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                       have q5 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                       let q6 : ℝ := Nat.cast q2
                       have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 1 q5) rfl
                       have q8 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q7
                       have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 2 2 q5) rfl
                       have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 4 1 q5) rfl
                       have q11 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q8 q9) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q6) q10
                       have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 5 5 q5) rfl
                       have q13 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q11 q12
                       have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 10 10 q5) rfl
                       have q15 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q13 q14
                       have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 20 20 q5) rfl
                       have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q15 q16
                       have q18 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 q2 40) q17
                       have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 21 21 q5) rfl
                       have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q6 20 _ _ _ q15 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q6) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                         (@RankCircuits.Cash.Proof.preB ℝ _ q6 _ _ _ 20 1 q5) rfl)) q19
                       have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 42 42 q5) rfl
                       have q22 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q20 q21
                       have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 84 1 q5) rfl
                       have q24 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q22 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q6) q23
                       have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 85 85 q5) rfl
                       have q26 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q24 q25
                       have q27 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 q2 170) q26
                       have q28 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q27 (@RankCircuits.Cash.Proof.normOne ℝ q4) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                       have q29 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       let q30 := RankCircuits.Cash.Proof.pre q6 170 RankCircuits.Cash.Proof.eps
                       have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q32 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                       have q33 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q29 q31 q32
                       have q34 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q3) RankCircuits.Cash.Proof.eps) _ _ q28 q33
                       have q35 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q18 q34 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                       have q37 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                       have q38 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q37
                       have q39 := Grains.Proof.lower _ _ _ q38 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                       have q40 := Grains.Proof.lower _ _ _ q39 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q41 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q42 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q43 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q40 q41) (Grains.Proof.head _ _ _ _ q42)
                       have q44 := Grains.Proof.step _ _ _ q43 (@Grains.Proof.head _ q6 1000000 _ (@Grains.Proof.tail _ _ 64 _ q42)) 40 170 _ 130 _ _ (Grains.Proof.nil q6) rfl
                       let q45 := RankCircuits.Cash.Proof.pre q6 40 RankCircuits.Cash.Proof.eps
                       have q46 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q40 q41) (Grains.Proof.head _ _ _ _ q42) 0 0 _ 130000000 q45 q30 q44 rfl
                       have q47 := Grains.Proof.step _ _ _ q40 q41 0 0 _ 8320000000 q45 q30 q46 rfl
                       have q48 := Grains.Proof.step _ _ _ q39 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 266240000000 q45 q30 q47 rfl
                       have q49 := Grains.Proof.step _ _ _ q38 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 8519680000000 q45 q30 q48 rfl
                       have q50 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 8519680000000 q45 q30 q49 rfl
                       let q51 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q30
                       have q52 := Grains.Proof.repay 1000000 8519680000000 13 q45 q30 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                         ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q45) q51) (Grains.Proof.b_one 1000000 rfl) q50 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q53 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                       have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q45) rfl
                       have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q30) rfl
                       let q56 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q45
                       have q57 := @RankCircuits.Cash.Proof.aj ℝ q4 q56 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q30)
                       have q58 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q54 q55 q57
                       have q59 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q52 q53 q58
                       have q60 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                       have q61 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q59 q60 (@RankCircuits.Cash.Proof.left0 ℝ _ q56 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q56 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                       have q62 := Grains.Proof.lower _ _ _ q43 (@Grains.Proof.head _ q6 1000000 _ (@Grains.Proof.tail _ _ 64 _ q42))
                       have q63 := Grains.Proof.pre_pos _ 170 _ q62 Grains.Proof.eps_pos
                       have q64 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q63 rfl
                       have q65 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q30 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                         (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                       have q66 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q56) q51
                       have q67 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q61 q64 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q65 q66)
                       have q69 := fun (q1 : (¬q2 ^ 40 ≤ q3 :)) => have q36 := (@RankCircuits.Cash.Proof.sendGap ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) q3 (q2 ^ 40 :) rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                         have q68 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q35 q36) q67 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q51 _ _ _
                         (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q56 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q45 _ _ rfl) q32) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q30 _ _ rfl) q32) :);
                         (RankCircuits.Cash.Proof.hfalse q68 :)
                       exact Classical.byContradiction q69))) f (fun j z b => price j z (s.tower.below b)))
    (x.sound.cold_same same.symm).le

set_option maxHeartbeats 4000000 in
/-- Fuse priced pieces. Risk subadditive; need lower bound on joint projection
price in second state. Peel there: enough to bound component prices separately
over a larger envelope, still ready. -/
theorem fusion (p : ι → P.Op) (f : ι → ℝ)
    (card : Fintype.card ι ≤ P.s.T^50)
    (price : ∀ j, s.Priced (p j) (f j)) :
    s.Covered (Op.pi p) (∑ j, f j) := by
  intro b r x y n m
  have has := ((b.rich n).prod (r.rich n)).has
    (by rw [SlotList.size_prod]; (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1
                                  let q2 := SlotList.size (Bundle.slots (Op.pi p).b)
                                  let q3 := SlotList.size (Bundle.slots (Op.result (Op.pi p)))
                                  let q4 : ℝ := Nat.cast (Scale.T P.s)
                                  have q5 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                  have q6 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q5
                                  have q7 := Grains.Proof.lower _ _ _ q6 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                  have q8 := Grains.Proof.lower _ _ _ q7 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                  have q9 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                  have q10 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                  have q11 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q8 q9) (Grains.Proof.head _ _ _ _ q10)
                                  have q12 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head _ q4 1000000 _ (@Grains.Proof.tail _ _ 64 _ q10))
                                  have q13 := Grains.Proof.pre_pos _ 40 _ q12 Grains.Proof.eps_pos
                                  let q14 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                  have q15 := @RankCircuits.Cash.Proof.epsL ℝ q14 RankCircuits.Cash.Proof.eps
                                  have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q15) rfl
                                  have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q4 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q4)) q16
                                  have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 2 q15) rfl
                                  have q19 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q17 q18
                                  have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 4 4 q15) rfl
                                  have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q19 q20
                                  have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 8 1 q15) rfl
                                  have q23 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q21 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q4) q22
                                  have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 9 9 q15) rfl
                                  have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
                                  have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 18 18 q15) rfl
                                  have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q25 q26
                                  have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 36 1 q15) rfl
                                  have q29 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q27 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q4) q28
                                  have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 37 37 q15) rfl
                                  have q31 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q29 q30
                                  have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 74 1 q15) rfl
                                  have q33 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q31 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q4) q32
                                  have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 75 75 q15) rfl
                                  have q35 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q33 q34
                                  have q36 := RankCircuits.Cash.Proof.preB q4 _ _ _ 150 150 q15
                                  have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                                  have q38 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q35 q37
                                  have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q14 (RankCircuits.Cash.Proof.pre q4 300 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q40 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q14 q2 q3) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                    (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                  let q41 : ℝ := Nat.cast q2
                                  let q42 := RankCircuits.Cash.Proof.pre q41 1 RankCircuits.Cash.Proof.eps
                                  let q43 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q42
                                  let q44 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 300 RankCircuits.Cash.Proof.eps)
                                  let q45 : ℝ := Nat.cast q3
                                  let q46 := RankCircuits.Cash.Proof.pre q45 1 RankCircuits.Cash.Proof.eps
                                  let q47 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q46
                                  have q48 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.node q44 q43) q47
                                  have q49 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q14 q43 q44) q48
                                  have q50 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q40 (RankCircuits.Cash.Proof.normNeg _ _ _ q38 q39) q49
                                  have q52 := @RankCircuits.Cash.Rules.castNatPow ℝ q14 (Scale.T P.s) 40
                                  have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 5 5 q15) rfl
                                  have q54 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q4 4 _ _ _ q19 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q4) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                    (@RankCircuits.Cash.Proof.preB ℝ _ q4 _ _ _ 4 1 q15) rfl)) q53
                                  have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 10 10 q15) rfl
                                  have q56 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q54 q55
                                  have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 20 20 q15) rfl
                                  have q58 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q56 q57
                                  have q59 := @RankCircuits.Cash.Proof.cLeaf ℝ q14 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  let q60 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q42
                                  have q61 := @RankCircuits.Cash.Proof.normNeg ℝ _ q41 q43 q60 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q41) q59
                                  let q62 := RankCircuits.Cash.Proof.pre q4 40 RankCircuits.Cash.Proof.eps
                                  let q63 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q62
                                  have q64 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q52 q58) q61 (@RankCircuits.Cash.Proof.aj ℝ q14 q63 q60)
                                  have q65 := @RankCircuits.Cash.Proof.sendCmp ℝ q14 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q2 (Scale.T P.s ^ 40 :) (Frame.size b)
                                  have q67 := @RankCircuits.Cash.Proof.sendCmp ℝ q14 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q3 (Scale.T P.s ^ 40 :) (Frame.size r)
                                  have q68 := @RankCircuits.Cash.Proof.cLeaf ℝ q14 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  let q69 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q46
                                  have q70 := @RankCircuits.Cash.Proof.normNeg ℝ _ q45 q47 q69 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q45) q68
                                  have q71 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q52 q58) q70 (@RankCircuits.Cash.Proof.aj ℝ q14 q63 q69)
                                  have q72 := @RankCircuits.Cash.Proof.aLeaf ℝ q14 q62 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                  let q73 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q62
                                  have q74 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q72 (@RankCircuits.Cash.Proof.aj ℝ q14 q73 q44)
                                  have q75 := @RankCircuits.Cash.Proof.azr ℝ q14 (RankCircuits.Cash.Proof.node q73 q44)
                                  have q76 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q74 q68 q75
                                  have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q14 q62) rfl
                                  have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 40 260 q15) rfl
                                  have q80 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q78 q79 (@RankCircuits.Cash.Proof.aj ℝ q14 q73 q44)
                                  have q82 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ q4 1000000 _ (@Grains.Proof.tail _ _ 64 _ q10)) 0 260 _ 260 _ _ (Grains.Proof.nil q4) rfl
                                  let q83 := RankCircuits.Cash.Proof.pre q4 260 RankCircuits.Cash.Proof.eps
                                  have q84 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q8 q9) (Grains.Proof.head _ _ _ _ q10) 0 0 _ 260000000 RankCircuits.Cash.Proof.eps q83 q82 rfl
                                  have q85 := Grains.Proof.step _ _ _ q8 q9 0 0 _ 16640000000 RankCircuits.Cash.Proof.eps q83 q84 rfl
                                  have q86 := Grains.Proof.step _ _ _ q7 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                    (Scale.grain P.s))))) 0 0 _ 532480000000 RankCircuits.Cash.Proof.eps q83 q85 rfl
                                  have q87 := Grains.Proof.step _ _ _ q6 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 17039360000000 RankCircuits.Cash.Proof.eps q83 q86 rfl
                                  have q88 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q5 0 0 _ 17039360000000 RankCircuits.Cash.Proof.eps q83 q87 rfl
                                  let q89 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q83
                                  have q90 := Grains.Proof.repay 1000000 17039360000000 13 RankCircuits.Cash.Proof.eps q83 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                    ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q89) (Grains.Proof.b_one 1000000 rfl) q88 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                  have q91 := @RankCircuits.Cash.Proof.hpos ℝ q14 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                  have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                    (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 2, 0⟩) q15 rfl
                                  have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                    (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q14 q83) rfl
                                  have q94 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                    ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q83)
                                  have q95 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q92 q93 q94
                                  have q96 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q90 q91 q95
                                  have q97 := Grains.Proof.pre_pos _ 260 _ q12 Grains.Proof.eps_pos
                                  have q98 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q97 rfl
                                  have q99 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q89
                                  have q100 := @RankCircuits.Cash.Proof.aLeaf ℝ q14 q83 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                    (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                  have q101 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q96 q98 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q100 q99)
                                  have q103 := fun (q1 : (¬Nat.cast (q2 + q3) ≤ q4 ^ 300 :)) => have q51 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q50 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                    have q66 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q51 (RankCircuits.Cash.Proof.certify _ _ _ _ q64 q65) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q47 _ _ _
                                    (@RankCircuits.Cash.Proof.both ℝ _ q44 q43 q63 q60 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q44 q63) q59 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q47)) :);
                                    have q77 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q66 (RankCircuits.Cash.Proof.certify _ _ _ _ q71 q67) q76 :);
                                    have q81 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q13 rfl) q77 q80 :);
                                    have q102 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q81 q101 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q89 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                    (@RankCircuits.Cash.Proof.cLeaf ℝ _ q83 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q102 :)
                                  exact Classical.byContradiction q103))
  have h : x.w.risk (Op.pi p).b (Op.pi p).k (Op.pi p).i ≤
      ∑ j, x.w.risk (p j).b (p j).k (p j).i :=
    x.sound.risk_pi (fun j => (p j).b) (fun j => (p j).k) (fun j => (p j).i) has

  have g := m.proj_lower p b (fun j =>
    (x.w.risk (p j).b (p j).k (p j).i - f j -
      (p j).shape.vol / (P.s.G : ℝ)^58 - 1 / (P.s.T : ℝ)^300) / 2)
    (fun j _ hz => by (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1
                       let q2 := risk x.w (p j).b (p j).k (p j).i
                       let q3 := Shape.vol (Op.shape (p j))
                       let q4 : ℝ := Nat.cast P.s.G
                       let q5 := q4 ^ 58
                       let q6 : ℝ := Nat.cast (Scale.T P.s)
                       let q7 := q6 ^ 300
                       have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       let q9 := Db.proj qi1.w.q (p j).b
                       let q10 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                       let q11 := RankCircuits.Cash.Proof.pre q5⁻¹ 1 RankCircuits.Cash.Proof.eps
                       have q12 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q11)
                       have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 (@Eq.refl Bool true)
                       have q14 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q3) (@RankCircuits.Cash.Proof.normAtom ℝ q10 (q5⁻¹)) q13
                       have q15 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q10 q3 q5) q14
                       have q16 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 (f j)) q15 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       let q17 := RankCircuits.Cash.Proof.pre q7⁻¹ 1 RankCircuits.Cash.Proof.eps
                       have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q17) (@Eq.refl Bool true)
                       have q19 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q10) (@RankCircuits.Cash.Proof.normAtom ℝ q10 (q7⁻¹)) q18
                       have q20 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q10 1 q7) q19
                       have q21 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q16 q20 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                       let q22 := RankCircuits.Cash.Proof.pre q9 1 RankCircuits.Cash.Proof.eps
                       have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q22) (@Eq.refl Bool true)
                       have q24 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q10 2) (@RankCircuits.Cash.Proof.normAtom ℝ q10 q9) q23
                       have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q22 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                       let q26 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                       let q27 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26
                       have q28 := @RankCircuits.Cash.Proof.ajs ℝ q10 q27 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q22)
                       have q29 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q24 q25) q28
                       have q30 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q22 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                       have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q32 := @RankCircuits.Cash.Proof.azl ℝ q10 RankCircuits.Cash.Proof.z
                       have q33 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q22) q27 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q22) (RankCircuits.Cash.Proof.leaf
                         ⟨0, 1, 0⟩ q26) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q30 q31 q32
                       have q34 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q21 (RankCircuits.Cash.Proof.normNeg _ _ _ q29 q33) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                         (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                       have q35 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q34 (@price j _ _ n hz)
                       have q36 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                       have q37 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q36
                       have q38 := Grains.Proof.lower _ _ _ q37 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                       have q39 := Grains.Proof.lower _ _ _ q38 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q40 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q41 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q42 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q39 q40) (Grains.Proof.head _ _ _ _ q41)
                       have q43 := Grains.Proof.lower _ _ _ q42 (@Grains.Proof.head _ q6 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q41))
                       have q44 := Grains.Proof.pre_pos _ 300 _ q43 Grains.Proof.eps_pos
                       have q45 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q22 RankCircuits.Cash.Proof.eps q22 300 (@RankCircuits.Cash.Proof.epsR ℝ q10 q22)
                       have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q45 (@Eq.refl Bool true)
                       let q47 := RankCircuits.Cash.Proof.pre (f j) 1 RankCircuits.Cash.Proof.eps
                       have q48 := RankCircuits.Cash.Proof.preR q6 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q10 q47)
                       have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                       let q50 := RankCircuits.Cash.Proof.pre q6 300 q22
                       let q51 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q50
                       let q52 := RankCircuits.Cash.Proof.pre q6 300 q47
                       let q53 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q52
                       have q54 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q46 q49 (@RankCircuits.Cash.Proof.aj ℝ q10 q51 q53)
                       have q55 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q17 RankCircuits.Cash.Proof.eps q17 300 (@RankCircuits.Cash.Proof.epsR ℝ q10 q17)
                       have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q55 (@Eq.refl Bool true)
                       let q57 := RankCircuits.Cash.Proof.pre q6 300 q17
                       let q58 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q57
                       let q59 := RankCircuits.Cash.Proof.node q51 q53
                       have q60 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q56 q54 (@RankCircuits.Cash.Proof.aj ℝ q10 q58 q59)
                       have q61 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q26 RankCircuits.Cash.Proof.eps q26 300 (@RankCircuits.Cash.Proof.epsR ℝ q10 q26)
                       have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q61 (@Eq.refl Bool true)
                       let q63 := RankCircuits.Cash.Proof.pre q3 1 q11
                       have q64 := RankCircuits.Cash.Proof.preR q6 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q10 q63)
                       have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 (@Eq.refl Bool true)
                       let q66 := RankCircuits.Cash.Proof.pre q6 300 q26
                       let q67 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q66
                       let q68 := RankCircuits.Cash.Proof.pre q6 300 q63
                       let q69 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q68
                       have q70 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q62 q65 (@RankCircuits.Cash.Proof.aj ℝ q10 q67 q69)
                       have q71 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q60 q70 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q72 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q35 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q44 rfl) q71
                       have q73 := @RankCircuits.Cash.Proof.epsL ℝ q10 RankCircuits.Cash.Proof.eps
                       have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 1 q73) rfl
                       have q75 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q6 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q6)) q74
                       have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 2 2 q73) rfl
                       have q77 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q75 q76
                       have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 4 4 q73) rfl
                       have q79 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q77 q78
                       have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 8 1 q73) rfl
                       have q81 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q79 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q6) q80
                       have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 9 9 q73) rfl
                       have q83 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q81 q82
                       have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 18 18 q73) rfl
                       have q85 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q83 q84
                       have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 36 1 q73) rfl
                       have q87 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q85 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q6) q86
                       have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 37 37 q73) rfl
                       have q89 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q87 q88
                       have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 74 1 q73) rfl
                       have q91 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q89 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q6) q90
                       have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 75 75 q73) rfl
                       have q93 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q91 q92
                       have q94 := RankCircuits.Cash.Proof.preB q6 _ _ _ 150 150 q73
                       have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 rfl
                       have q96 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q93 q95
                       have q97 := RankCircuits.Cash.Proof.preL q6 _ _ _ 300 (@RankCircuits.Cash.Proof.epsL ℝ q10 q17)
                       have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
                       have q99 := @RankCircuits.Cash.Proof.ajs ℝ q10 q58 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                       have q100 := Grains.Proof.invert q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 300 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17) q58
                         (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q58) q96 (@RankCircuits.Cash.Proof.normAtom ℝ q10 (q7⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q44 rfl) q98 q99
                       have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q73 rfl
                       have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q57) (@Eq.refl Bool true)
                       have q103 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q57)
                       have q104 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q101 q102 q103
                       have q105 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q59
                       have q106 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q107 := @RankCircuits.Cash.Proof.azr ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                       have q108 := @RankCircuits.Cash.Proof.right1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q57) q58 RankCircuits.Cash.Proof.z
                         (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q106 q107
                       have q109 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q108 q105
                       have q110 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q59) (RankCircuits.Cash.Proof.node q67 q69)
                       have q111 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q109 q110
                       have q112 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q72 (RankCircuits.Cash.Proof.heqMul _ _ _ q100 q104) q111
                       have q113 := Grains.Proof.pre_pos _ 58 _ (Grains.Proof.lower _ _ _ q39 q40) Grains.Proof.eps_pos
                       have q114 := @RankCircuits.Cash.Proof.epsL ℝ q10 (RankCircuits.Cash.Proof.pre q4 58 RankCircuits.Cash.Proof.eps)
                       have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q114 rfl
                       have q116 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q50 RankCircuits.Cash.Proof.eps q50 58 (@RankCircuits.Cash.Proof.epsR ℝ q10 q50)
                       have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q116 (@Eq.refl Bool true)
                       have q118 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q52 RankCircuits.Cash.Proof.eps q52 58 (@RankCircuits.Cash.Proof.epsR ℝ q10 q52)
                       have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q118 (@Eq.refl Bool true)
                       let q120 := RankCircuits.Cash.Proof.pre q4 58 q50
                       let q121 := RankCircuits.Cash.Proof.pre q4 58 q52
                       have q122 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q120) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q121)
                       have q123 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q117 q119 q122
                       have q124 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q115 q123 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                       have q125 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q66 RankCircuits.Cash.Proof.eps q66 58 (@RankCircuits.Cash.Proof.epsR ℝ q10 q66)
                       have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q125 (@Eq.refl Bool true)
                       have q127 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q68 RankCircuits.Cash.Proof.eps q68 58 (@RankCircuits.Cash.Proof.epsR ℝ q10 q68)
                       have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q127 (@Eq.refl Bool true)
                       let q129 := RankCircuits.Cash.Proof.pre q4 58 q66
                       let q130 := RankCircuits.Cash.Proof.pre q4 58 q68
                       have q131 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q129) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q130)
                       have q132 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q126 q128 q131
                       have q133 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q124 q132 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q134 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q112 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q113 rfl) q133
                       have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 1 q73) rfl
                       have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q73) rfl
                       have q137 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q4 _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q4)) q136
                       have q138 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q137 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q4) q135
                       have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 3 3 q73) rfl
                       have q140 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q138 q139
                       have q141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 6 1 q73) rfl
                       have q142 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q140 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q4) q141
                       have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 7 7 q73) rfl
                       have q144 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q142 q143
                       have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 14 14 q73) rfl
                       have q146 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q144 q145
                       have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 28 1 q73) rfl
                       have q148 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q146 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q4) q147
                       have q149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 29 29 q73) rfl
                       have q150 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q148 q149
                       have q151 := RankCircuits.Cash.Proof.preL q4 _ _ _ 58 (@RankCircuits.Cash.Proof.epsL ℝ q10 q11)
                       have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q151 rfl
                       have q153 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 58 q11)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                       have q154 := Grains.Proof.invert _ _ _ _ _ q150 (@RankCircuits.Cash.Proof.normAtom ℝ q10 (q5⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q113 rfl) q152 q153
                       have q155 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q11 RankCircuits.Cash.Proof.eps q11 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q11)
                       let q156 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                       have q157 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q11 q156 q63 300 q155
                       let q158 := RankCircuits.Cash.Proof.pre q6 300 q156
                       have q159 := @RankCircuits.Cash.Proof.preL ℝ _ q4 q11 q158 q68 58 q157
                       have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q159 rfl
                       have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q158) (@Eq.refl Bool true)
                       have q162 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q158) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q130)
                       have q163 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q161 q160 q162
                       have q164 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q134 (RankCircuits.Cash.Proof.heqMul _ _ _ q154 q163) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                         (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q130 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                       have q165 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q4 q50 _ _ 58 58 (@RankCircuits.Cash.Proof.preB ℝ _ q6 q22 _ q22 300 300
                         (@RankCircuits.Cash.Proof.epsR ℝ q10 q22))) rfl
                       have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q4 q52 _ _ 58 58 (@RankCircuits.Cash.Proof.preB ℝ _ q6 q47 _ q47 300 300
                         (@RankCircuits.Cash.Proof.epsR ℝ q10 q47))) rfl
                       let q167 := RankCircuits.Cash.Proof.pre q4 116 (RankCircuits.Cash.Proof.pre q6 600 q22)
                       let q168 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q167
                       let q169 := RankCircuits.Cash.Proof.pre q4 116 (RankCircuits.Cash.Proof.pre q6 600 q47)
                       let q170 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q169
                       have q171 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q165 q166 (@RankCircuits.Cash.Proof.ajs ℝ q10 q168 q170)
                       have q172 := @RankCircuits.Cash.Proof.epsL ℝ q10 (RankCircuits.Cash.Proof.pre q6 300 RankCircuits.Cash.Proof.eps)
                       have q173 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 58 58 q172) rfl
                       let q174 := RankCircuits.Cash.Proof.pre q4 116 (RankCircuits.Cash.Proof.pre q6 300 RankCircuits.Cash.Proof.eps)
                       have q175 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.node q170 q168) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q174)
                       have q176 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q171 q173 q175
                       have q177 := RankCircuits.Cash.Proof.preB q6 _ _ _ 300 300 (@RankCircuits.Cash.Proof.epsR ℝ q10 q156)
                       have q178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q4 _ _ _ 58 q177) (@Eq.refl Bool true)
                       have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q4 q66 _ _ 58 58 (@RankCircuits.Cash.Proof.preB ℝ _ q6 q26 _ q26 300 300
                         (@RankCircuits.Cash.Proof.epsR ℝ q10 q26))) rfl
                       let q180 := RankCircuits.Cash.Proof.pre q4 58 (RankCircuits.Cash.Proof.pre q6 600 q156)
                       let q181 := RankCircuits.Cash.Proof.pre q4 116 (RankCircuits.Cash.Proof.pre q6 600 q26)
                       have q182 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q180) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q181)
                       have q183 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q178 q179 q182
                       have q184 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q176 q183 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q185 := Grains.Proof.pre_pos _ 58 _ (Grains.Proof.lower _ _ _ q39 q40) q44
                       have q186 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q164 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q185 rfl) q184
                       have q187 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q188 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 (f j)) q187
                       let q189 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q47
                       have q190 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q2) q188 (@RankCircuits.Cash.Proof.ajs ℝ q10 q27 q189)
                       have q191 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       let q192 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q63
                       have q193 := @RankCircuits.Cash.Proof.normNeg ℝ _ (q3 / q5) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q63) q192 q15 q191
                       let q194 := RankCircuits.Cash.Proof.node q27 q192
                       have q195 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q10 q27 q192) (@RankCircuits.Cash.Proof.aj ℝ q10 q189 q194)
                       have q196 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q190 q193 q195
                       have q197 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       let q198 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17
                       have q199 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q7) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17) q198 q20 q197
                       have q200 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q198 q189) q194
                       have q201 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q10 q189 q198) q200
                       have q202 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q196 q199 q201
                       have q203 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q73 rfl
                       have q204 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q10 2) q203
                       have q205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q17) rfl
                       have q206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q47) rfl
                       let q207 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q17
                       let q208 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q47
                       have q209 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q205 q206 (@RankCircuits.Cash.Proof.aj ℝ q10 q207 q208)
                       have q210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q26) rfl
                       have q211 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q63) rfl
                       let q212 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q26
                       let q213 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q63
                       have q214 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q210 q211 (@RankCircuits.Cash.Proof.aj ℝ q10 q212 q213)
                       let q215 := RankCircuits.Cash.Proof.node q212 q213
                       have q216 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q207 q208) q215
                       have q217 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q209 q214 q216
                       have q218 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q202 q204 q217
                       have q219 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ _) q218
                       have q220 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       let q221 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q22
                       have q222 := @RankCircuits.Cash.Proof.normNeg ℝ _ q9 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q22) q221 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q9) q220
                       let q223 := RankCircuits.Cash.Proof.node q221 q208
                       have q224 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q10 q208 q221) (@RankCircuits.Cash.Proof.aj ℝ q10 q207 q223)
                       have q225 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q207 q223) q215
                       have q226 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q224 q225
                       have q227 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q219 q222 q226
                       have q229 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q55 rfl
                       have q230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q45 rfl
                       have q231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q48 rfl
                       let q232 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50
                       let q233 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q52
                       have q234 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q230 q231 (@RankCircuits.Cash.Proof.aj ℝ q10 q232 q233)
                       let q235 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q57
                       let q236 := RankCircuits.Cash.Proof.node q232 q233
                       have q237 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q229 q234 (@RankCircuits.Cash.Proof.aj ℝ q10 q235 q236)
                       have q238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q61 rfl
                       have q239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q64 rfl
                       let q240 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q66
                       let q241 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q68
                       have q242 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q238 q239 (@RankCircuits.Cash.Proof.aj ℝ q10 q240 q241)
                       let q243 := RankCircuits.Cash.Proof.node q240 q241
                       have q244 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q235 q236) q243
                       have q245 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q237 q242 q244
                       have q247 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q236
                       have q248 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q57 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                       have q249 := @RankCircuits.Cash.Proof.azr ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps)
                       have q250 := @RankCircuits.Cash.Proof.right1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q57) q235 RankCircuits.Cash.Proof.z
                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q248 q249
                       have q251 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q250 q247
                       have q252 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q236) q243
                       have q253 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q251 q252
                       have q254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q73 rfl
                       have q255 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q57) rfl
                       have q256 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q57)
                       have q257 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q254 q255 q256
                       have q259 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q114 rfl
                       have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q116 rfl
                       have q261 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q118 rfl
                       let q262 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q120
                       let q263 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q121
                       have q264 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q260 q261 (@RankCircuits.Cash.Proof.aj ℝ q10 q262 q263)
                       let q265 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre q4 58 RankCircuits.Cash.Proof.eps)
                       let q266 := RankCircuits.Cash.Proof.node q262 q263
                       have q267 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q259 q264 (@RankCircuits.Cash.Proof.ajs ℝ q10 q265 q266)
                       have q268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q125 rfl
                       have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q127 rfl
                       let q270 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q129
                       let q271 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q130
                       have q272 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q268 q269 (@RankCircuits.Cash.Proof.ajs ℝ q10 q270 q271)
                       let q273 := RankCircuits.Cash.Proof.node q266 q265
                       have q274 := @RankCircuits.Cash.Proof.aj ℝ q10 q273 (RankCircuits.Cash.Proof.node q271 q270)
                       have q275 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q267 q272 q274
                       have q277 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q158) rfl
                       have q278 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q159 rfl
                       let q279 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q158
                       have q280 := @RankCircuits.Cash.Proof.ajs ℝ q10 q279 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q130)
                       have q281 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q277 q278 q280
                       have q282 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q130 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                       let q283 := RankCircuits.Cash.Proof.node q279 q270
                       have q284 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q282 (@RankCircuits.Cash.Proof.ajs ℝ q10 q270 q279) (@RankCircuits.Cash.Proof.azl ℝ q10 q283)
                       have q285 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q284 (@RankCircuits.Cash.Proof.aj ℝ q10 q273 q283)
                       have q287 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q4 q50 _ _ 58 58 (@RankCircuits.Cash.Proof.preB ℝ _ q6 q22 _ q22 300 300
                         (@RankCircuits.Cash.Proof.epsR ℝ q10 q22))) rfl
                       have q288 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q4 q52 _ _ 58 58 (@RankCircuits.Cash.Proof.preB ℝ _ q6 q47 _ q47 300 300
                         (@RankCircuits.Cash.Proof.epsR ℝ q10 q47))) rfl
                       let q289 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q167
                       let q290 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q169
                       have q291 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q287 q288 (@RankCircuits.Cash.Proof.ajs ℝ q10 q289 q290)
                       have q292 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 58 58 q172) rfl
                       have q293 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.node q290 q289) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q174)
                       have q294 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q291 q292 q293
                       have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q4 _ _ _ 58 q177) rfl
                       have q296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q4 q66 _ _ 58 58 (@RankCircuits.Cash.Proof.preB ℝ _ q6 q26 _ q26 300 300
                         (@RankCircuits.Cash.Proof.epsR ℝ q10 q26))) rfl
                       have q297 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q180) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q181)
                       have q298 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q295 q296 q297
                       have q299 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q294 q298 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q301 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q174 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q302 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q169 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q303 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q167 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                       have q304 := @RankCircuits.Cash.Proof.both ℝ _ q170 q168 q290 q289 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q302 q303 q32
                       have q305 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q174) (RankCircuits.Cash.Proof.node q170 q168) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q174)
                         (RankCircuits.Cash.Proof.node q290 q289) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q301 q304 q32
                       have q306 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q181 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q307 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q180 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q308 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q181) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q180) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q181) (RankCircuits.Cash.Proof.leaf
                         ⟨0, 1, 0⟩ q180) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q306 q307 q32
                       have q309 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q305 q308 q32
                       have q311 := fun (q1 : ¬(q2 - f j - q3 / q5 - 1 / q7) / 2 ≤ q9) => have q228 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q227 (@RankCircuits.Cash.Proof.negLE ℝ _ _ q9 q1) :);
                         have q246 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q228 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q44 rfl) q245 :); have q258 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q246
                         (RankCircuits.Cash.Proof.heqMul _ _ _ q100 q257) q253 :); have q276 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q258 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q113 rfl) q275 :);
                         have q286 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q276 (RankCircuits.Cash.Proof.heqMul _ _ _ q154 q281) q285 :);
                         have q300 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q286 (Grains.Proof.pos (⟨2, 0, 0⟩) _ q185 rfl) q299 :);
                         have q310 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q186 q300 q309 :); (RankCircuits.Cash.Proof.hfalse q310 :)
                       exact Classical.byContradiction q311))
  simp only [div_eq_mul_inv] at g
  rw [← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    Finset.sum_sub_distrib,← Finset.sum_mul,← Op.pi_vol,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at g
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := risk x.w (Op.pi p).b (Op.pi p).k (Op.pi p).i
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := Db.proj y.w.q (Op.pi p).b
   let q5 := ∑ j, f j
   let q6 := Shape.vol (Op.shape (Op.pi p))
   let q7 : ℝ := Nat.cast P.s.G
   let q8 := q7 ^ 58
   let q9 : ℝ := Nat.cast (Scale.T P.s)
   let q10 := q9 ^ 200
   have q11 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q12 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q11
   have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q14 := Grains.Proof.lower _ _ _ q13 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q15 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q16 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q17 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q14 q15) (Grains.Proof.head _ _ _ _ q16)
   have q18 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head _ q9 1000000 _ (@Grains.Proof.tail q7 _ 64 _ q16))
   have q19 := Grains.Proof.pre_pos _ 50 _ q18 Grains.Proof.eps_pos
   let q20 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q21 := @RankCircuits.Cash.Proof.epsL ℝ q20 RankCircuits.Cash.Proof.eps
   have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q21) rfl
   have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q7 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q7)) q22
   have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 1 q21) rfl
   have q25 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q23 (@RankCircuits.Cash.Proof.normAtom ℝ q20 q7) q24
   have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 3 3 q21) rfl
   have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q25 q26
   have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 6 1 q21) rfl
   have q29 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q27 (@RankCircuits.Cash.Proof.normAtom ℝ q20 q7) q28
   have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 7 7 q21) rfl
   have q31 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q29 q30
   have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 14 14 q21) rfl
   have q33 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q31 q32
   have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 28 1 q21) rfl
   have q35 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q33 (@RankCircuits.Cash.Proof.normAtom ℝ q20 q7) q34
   have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 29 29 q21) rfl
   have q37 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q35 q36
   have q38 := RankCircuits.Cash.Proof.invOther _ _ _ _ q37 q37 (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
   let q39 := RankCircuits.Cash.Proof.pre q8⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q40 := RankCircuits.Cash.Proof.preL q6 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q20 q39)
   have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 (@Eq.refl Bool true)
   have q42 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q6) q38 q41
   let q43 := RankCircuits.Cash.Proof.pre q6 1 q39
   have q44 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q45 := ∑ j, risk x.w (p j).b (p j).k (p j).i
   let q46 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
   have q47 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q48 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q5) q47
   let q49 := RankCircuits.Cash.Proof.pre q45 1 RankCircuits.Cash.Proof.eps
   let q50 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q49
   let q51 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q46
   have q52 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q45) q48 (@RankCircuits.Cash.Proof.ajs ℝ q20 q50 q51)
   let q53 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43
   have q54 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.node q51 q50) q53
   have q55 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q52 (RankCircuits.Cash.Proof.normNeg _ _ _ q42 q44) q54
   let q56 : ℝ := Nat.cast (Fintype.card ι)
   have q57 := @RankCircuits.Cash.Proof.normAtom ℝ q20 ((q9 ^ 300)⁻¹ :)
   let q58 := RankCircuits.Cash.Proof.pre (q9 ^ 300)⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q20 q58) (@Eq.refl Bool true)
   have q60 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q20) q57 q59
   have q61 := RankCircuits.Cash.Proof.preL q56 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q20 q58)
   have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 (@Eq.refl Bool true)
   have q63 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q56) q60 q62
   let q64 := RankCircuits.Cash.Proof.pre q56 1 q58
   have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q66 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q55 (RankCircuits.Cash.Proof.normNeg _ _ _ q63 q65) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q53 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q51 q50 _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q50 _) (@RankCircuits.Cash.Proof.aj ℝ _ q51 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q53))
   have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q21 rfl
   have q68 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q20 2) q67
   have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q20 q46) (@Eq.refl Bool true)
   have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q20 q64) (@Eq.refl Bool true)
   have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q20 q49) (@Eq.refl Bool true)
   let q72 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q64
   let q73 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q49
   have q74 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q70 q71 (@RankCircuits.Cash.Proof.aj ℝ q20 q72 q73)
   let q75 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q46
   let q76 := RankCircuits.Cash.Proof.node q72 q73
   have q77 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q69 q74 (@RankCircuits.Cash.Proof.aj ℝ q20 q75 q76)
   have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q20 q43) (@Eq.refl Bool true)
   have q79 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.node q75 q76) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q43)
   have q80 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q77 q78 q79
   have q81 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q66 q68 q80
   have q82 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q43 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q83 := @RankCircuits.Cash.Proof.azl ℝ q20 RankCircuits.Cash.Proof.z
   have q84 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q46 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q85 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q64 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q86 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q49 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q87 := @RankCircuits.Cash.Proof.both ℝ _ q72 q73 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q64) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q49) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q85 q86 q83
   have q88 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q84 q87 q83
   have q89 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q88 q82 q83
   have q90 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q81 q89) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q91 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q90 g
   have q92 := Grains.Proof.pre_pos _ 300 _ q18 Grains.Proof.eps_pos
   have q93 := RankCircuits.Cash.Proof.preR q9 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q20 q46)
   have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q93 rfl
   have q95 := RankCircuits.Cash.Proof.preR q9 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q20 q64)
   have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q95 rfl
   have q97 := RankCircuits.Cash.Proof.preR q9 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q20 q49)
   have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q97 rfl
   let q99 := RankCircuits.Cash.Proof.pre q9 300 q64
   let q100 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q99
   let q101 := RankCircuits.Cash.Proof.pre q9 300 q49
   let q102 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q101
   have q103 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q96 q98 (@RankCircuits.Cash.Proof.ajs ℝ q20 q100 q102)
   let q104 := RankCircuits.Cash.Proof.pre q9 300 q46
   let q105 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q104
   let q106 := RankCircuits.Cash.Proof.node q102 q100
   have q107 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q94 q103 (@RankCircuits.Cash.Proof.aj ℝ q20 q105 q106)
   let q108 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
   have q109 := RankCircuits.Cash.Proof.preR q9 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q20 q108)
   have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q109 (@Eq.refl Bool true)
   let q111 := RankCircuits.Cash.Proof.pre q9 300 q108
   let q112 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q111
   let q113 := RankCircuits.Cash.Proof.node q105 q106
   have q114 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q110 q107 (@RankCircuits.Cash.Proof.aj ℝ q20 q112 q113)
   have q115 := RankCircuits.Cash.Proof.preR q9 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q20 q43)
   have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q115 rfl
   let q117 := RankCircuits.Cash.Proof.pre q9 300 q43
   let q118 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q117
   have q119 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.node q112 q113) q118
   have q120 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q114 q116 q119
   have q121 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q91 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q92 rfl) q120
   have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 2 2 q21) rfl
   have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 1 1 q21) rfl
   have q124 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q9 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q9)) q123
   have q125 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q124 q122
   have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 4 4 q21) rfl
   have q127 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q125 q126
   have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 8 1 q21) rfl
   have q129 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q127 (@RankCircuits.Cash.Proof.normAtom ℝ q20 q9) q128
   have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 9 9 q21) rfl
   have q131 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q129 q130
   have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 18 18 q21) rfl
   have q133 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q131 q132
   have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 36 1 q21) rfl
   have q135 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q133 (@RankCircuits.Cash.Proof.normAtom ℝ q20 q9) q134
   have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 37 37 q21) rfl
   have q137 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q135 q136
   have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 74 1 q21) rfl
   have q139 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q137 (@RankCircuits.Cash.Proof.normAtom ℝ q20 q9) q138
   have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 75 75 q21) rfl
   have q141 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q139 q140
   have q142 := RankCircuits.Cash.Proof.preB q9 _ _ _ 150 150 q21
   have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q142 rfl
   have q144 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q141 q143
   have q145 := RankCircuits.Cash.Proof.preL q9 _ _ _ 300 (@RankCircuits.Cash.Proof.epsL ℝ q20 q58)
   have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q145 rfl
   have q147 := @RankCircuits.Cash.Proof.ajs ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q9 300 q58)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q148 := Grains.Proof.invert _ _ _ _ _ q144 q57 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q92 rfl) q146 q147
   let q149 := RankCircuits.Cash.Proof.pre q56 1 RankCircuits.Cash.Proof.eps
   have q150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsL ℝ q20 q149) rfl
   have q151 := @RankCircuits.Cash.Proof.preR ℝ _ q56 q58 RankCircuits.Cash.Proof.eps q58 1 (@RankCircuits.Cash.Proof.epsR ℝ q20 q58)
   have q152 := @RankCircuits.Cash.Proof.preL ℝ _ q9 q58 q149 q64 300 q151
   have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q152 (@Eq.refl Bool true)
   have q154 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q150 q153 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q155 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q99 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q156 := @RankCircuits.Cash.Proof.left1 ℝ _ q102 q100 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q99) RankCircuits.Cash.Proof.z q102 q155 (@RankCircuits.Cash.Proof.azr ℝ q20 q102)
   have q157 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q156 (@RankCircuits.Cash.Proof.aj ℝ q20 q105 q102)
   let q158 := RankCircuits.Cash.Proof.node q105 q102
   have q159 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q157 (@RankCircuits.Cash.Proof.aj ℝ q20 q112 q158)
   let q160 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q149
   have q161 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.node q112 q158) (RankCircuits.Cash.Proof.node q160 q118)
   have q162 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q159 (@RankCircuits.Cash.Proof.ajs ℝ q20 q118 q160) q161
   have q163 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q121 (RankCircuits.Cash.Proof.heqMul _ _ _ q148 q154) q162
   have q164 := Grains.Proof.pre_pos _ 58 _ (Grains.Proof.lower _ _ _ q14 q15) Grains.Proof.eps_pos
   have q165 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q104 RankCircuits.Cash.Proof.eps q104 58 (@RankCircuits.Cash.Proof.epsR ℝ q20 q104)
   have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q165 (@Eq.refl Bool true)
   have q167 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q101 RankCircuits.Cash.Proof.eps q101 58 (@RankCircuits.Cash.Proof.epsR ℝ q20 q101)
   have q168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q167 (@Eq.refl Bool true)
   let q169 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ (RankCircuits.Cash.Proof.pre q7 58 q104)
   let q170 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre q7 58 q101)
   have q171 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q166 q168 (@RankCircuits.Cash.Proof.aj ℝ q20 q169 q170)
   have q172 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q111 RankCircuits.Cash.Proof.eps q111 58 (@RankCircuits.Cash.Proof.epsR ℝ q20 q111)
   have q173 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q172 (@Eq.refl Bool true)
   have q174 := @RankCircuits.Cash.Proof.ajs ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 58 q111)) (RankCircuits.Cash.Proof.node q169 q170)
   have q175 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q173 q171 q174
   have q176 := RankCircuits.Cash.Proof.preR q7 _ _ _ 58 (@RankCircuits.Cash.Proof.epsR ℝ q20 q149)
   have q177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q176 rfl
   have q178 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q117 RankCircuits.Cash.Proof.eps q117 58 (@RankCircuits.Cash.Proof.epsR ℝ q20 q117)
   have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q178 (@Eq.refl Bool true)
   let q180 := RankCircuits.Cash.Proof.pre q7 58 q117
   have q181 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ (RankCircuits.Cash.Proof.pre q7 58 q149)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q180)
   have q182 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q177 q179 q181
   have q183 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q175 q182 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q184 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q163 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q164 rfl) q183
   have q185 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q39 RankCircuits.Cash.Proof.eps q39 1 (@RankCircuits.Cash.Proof.epsR ℝ q20 q39)
   let q186 := RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps
   have q187 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q39 q186 q43 300 q185
   let q188 := RankCircuits.Cash.Proof.pre q9 300 q186
   have q189 := @RankCircuits.Cash.Proof.preL ℝ _ q7 q39 q188 q117 58 q187
   have q190 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q189 rfl
   have q191 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsL ℝ q20 q188) (@Eq.refl Bool true)
   have q192 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q188) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q180)
   have q193 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q191 q190 q192
   have q194 := RankCircuits.Cash.Proof.preL q7 _ _ _ 58 (@RankCircuits.Cash.Proof.epsL ℝ q20 q39)
   have q195 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q194 rfl
   have q196 := @RankCircuits.Cash.Proof.ajs ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 58 q39)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q197 := Grains.Proof.invert _ _ _ _ _ q37 (@RankCircuits.Cash.Proof.normAtom ℝ q20 (q8⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q164 rfl) q195 q196
   have q198 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q184 (RankCircuits.Cash.Proof.heqMul _ _ _ q197 q193) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q180 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q7 q104 _ _ 58 58 (@RankCircuits.Cash.Proof.preB ℝ _ q9 q46 _ q46 300 200
     (@RankCircuits.Cash.Proof.epsR ℝ q20 q46))) rfl
   have q200 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q7 q101 _ _ 58 58 (@RankCircuits.Cash.Proof.preB ℝ _ q9 q49 _ q49 300 200
     (@RankCircuits.Cash.Proof.epsR ℝ q20 q49))) rfl
   let q201 := RankCircuits.Cash.Proof.pre q7 116 (RankCircuits.Cash.Proof.pre q9 500 q46)
   let q202 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q201
   let q203 := RankCircuits.Cash.Proof.pre q9 500 q49
   let q204 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q7 116 q203)
   have q205 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q199 q200 (@RankCircuits.Cash.Proof.ajs ℝ q20 q202 q204)
   have q206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q7 q111 _ _ 58 58 (@RankCircuits.Cash.Proof.preB ℝ _ q9 q108 _ q108 300 200
     (@RankCircuits.Cash.Proof.epsR ℝ q20 q108))) rfl
   let q207 := RankCircuits.Cash.Proof.pre q7 116 (RankCircuits.Cash.Proof.pre q9 500 q108)
   let q208 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q207
   have q209 := @RankCircuits.Cash.Proof.ajs ℝ q20 (RankCircuits.Cash.Proof.node q204 q202) q208
   have q210 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q205 q206 q209
   have q211 := RankCircuits.Cash.Proof.preB q9 _ _ _ 300 200 (@RankCircuits.Cash.Proof.epsR ℝ q20 q186)
   have q212 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q7 _ _ _ 58 q211) (@Eq.refl Bool true)
   have q213 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q7 q149 _ _ 58 58 (@RankCircuits.Cash.Proof.preR ℝ _ q9 q149 _ q149 200
     (@RankCircuits.Cash.Proof.epsR ℝ q20 q149))) rfl
   let q214 := RankCircuits.Cash.Proof.pre q7 58 (RankCircuits.Cash.Proof.pre q9 500 q186)
   let q215 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q214
   let q216 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 116 (RankCircuits.Cash.Proof.pre q9 200 q149))
   have q217 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q212 q213 (@RankCircuits.Cash.Proof.ajs ℝ q20 q215 q216)
   have q218 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q210 q217 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q219 := Grains.Proof.pre_pos _ 200 _ q18 Grains.Proof.eps_pos
   have q220 := Grains.Proof.pre_pos _ 58 _ (Grains.Proof.lower _ _ _ q14 q15) q219
   have q221 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q198 (Grains.Proof.pos (⟨2, 0, 0⟩) _ q220 rfl) q218
   have q222 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q108 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q223 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q20 q108) (@Eq.refl Bool true)
   have q224 := @RankCircuits.Cash.Proof.normMul ℝ _ 2 q4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q108) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q108)
     (@RankCircuits.Cash.Proof.normNat ℝ q20 2) (@RankCircuits.Cash.Proof.normAtom ℝ q20 q4) q223
   let q225 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   let q226 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q225
   have q227 := @RankCircuits.Cash.Proof.ajs ℝ q20 q226 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q108)
   have q228 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q224 q222) q227
   let q229 := RankCircuits.Cash.Proof.pre q10⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q20 q229) (@Eq.refl Bool true)
   have q231 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q20) (@RankCircuits.Cash.Proof.normAtom ℝ q20 (q10⁻¹)) q230
   have q232 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q20 1 q10) q231
   have q233 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ q5 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q5) (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.div_rule ℝ _ q6 q8)
     (@RankCircuits.Cash.Proof.normMul ℝ _ q6 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q6) (@RankCircuits.Cash.Proof.normAtom ℝ q20 (q8⁻¹)) q41)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q232
     (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q234 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q229 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q235 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q229) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q43) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q229) q53 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q234 q44 q83
   have q236 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q47 q235 q83
   have q237 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q228 (RankCircuits.Cash.Proof.normNeg _ _ _ q233 q236) (@RankCircuits.Cash.Proof.right0 ℝ _ q51 _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ q226 q51 _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q226 q51) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q239 := RankCircuits.Cash.Proof.preR q9 _ _ _ 200 (@RankCircuits.Cash.Proof.epsR ℝ q20 q46)
   have q240 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q239 rfl
   have q241 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q225 RankCircuits.Cash.Proof.eps q225 200 (@RankCircuits.Cash.Proof.epsR ℝ q20 q225)
   have q242 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q241 (@Eq.refl Bool true)
   let q243 := RankCircuits.Cash.Proof.pre q9 200 q46
   let q244 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q243
   let q245 := RankCircuits.Cash.Proof.pre q9 200 q225
   let q246 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q245
   have q247 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q240 q242 (@RankCircuits.Cash.Proof.aj ℝ q20 q244 q246)
   have q248 := RankCircuits.Cash.Proof.preR q9 _ _ _ 200 (@RankCircuits.Cash.Proof.epsR ℝ q20 q108)
   have q249 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q248 rfl
   let q250 := RankCircuits.Cash.Proof.pre q9 200 q108
   have q251 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q250) (RankCircuits.Cash.Proof.node q244 q246)
   have q252 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q249 q247 q251
   have q253 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q229 RankCircuits.Cash.Proof.eps q229 200 (@RankCircuits.Cash.Proof.epsR ℝ q20 q229)
   have q254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q253 (@Eq.refl Bool true)
   have q255 := RankCircuits.Cash.Proof.preR q9 _ _ _ 200 (@RankCircuits.Cash.Proof.epsR ℝ q20 q43)
   have q256 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q255 rfl
   let q257 := RankCircuits.Cash.Proof.pre q9 200 q229
   let q258 := RankCircuits.Cash.Proof.pre q9 200 q43
   have q259 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q257) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q258)
   have q260 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q254 q256 q259
   have q261 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q252 q260 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q263 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 3 3 q21) rfl
   have q264 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 2 1 q21) rfl
   have q265 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q124 (@RankCircuits.Cash.Proof.normAtom ℝ q20 q9) q264
   have q266 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q265 q263
   have q267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 6 6 q21) rfl
   have q268 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q266 q267
   have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 12 12 q21) rfl
   have q270 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q268 q269
   have q271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 24 1 q21) rfl
   have q272 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q270 (@RankCircuits.Cash.Proof.normAtom ℝ q20 q9) q271
   have q273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 25 25 q21) rfl
   have q274 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q272 q273
   have q275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 50 50 q21) rfl
   have q276 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q274 q275
   have q277 := RankCircuits.Cash.Proof.preB q9 _ _ _ 100 100 q21
   have q278 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q277 rfl
   have q279 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q276 q278
   have q280 := RankCircuits.Cash.Proof.preL q9 _ _ _ 200 (@RankCircuits.Cash.Proof.epsL ℝ q20 q229)
   have q281 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q280 rfl
   let q282 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q257
   have q283 := @RankCircuits.Cash.Proof.ajs ℝ q20 q282 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q284 := Grains.Proof.invert _ _ _ _ _ q279 (@RankCircuits.Cash.Proof.normAtom ℝ q20 (q10⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q219 rfl) q281 q283
   have q285 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q21 rfl
   have q286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q20 q257) (@Eq.refl Bool true)
   have q287 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q282
   have q288 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q282 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q282 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q282) q285 q286 q287
   have q290 := @RankCircuits.Cash.Proof.epsL ℝ q20 (RankCircuits.Cash.Proof.pre q7 58 RankCircuits.Cash.Proof.eps)
   have q291 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q290 rfl
   have q292 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q250 RankCircuits.Cash.Proof.eps q250 58 (@RankCircuits.Cash.Proof.epsR ℝ q20 q250)
   have q293 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q292 (@Eq.refl Bool true)
   let q294 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q7 58 RankCircuits.Cash.Proof.eps)
   let q295 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre q7 58 q250)
   have q296 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q291 q293 (@RankCircuits.Cash.Proof.ajs ℝ q20 q294 q295)
   have q297 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q243 RankCircuits.Cash.Proof.eps q243 58 (@RankCircuits.Cash.Proof.epsR ℝ q20 q243)
   have q298 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q297 (@Eq.refl Bool true)
   have q299 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q245 RankCircuits.Cash.Proof.eps q245 58 (@RankCircuits.Cash.Proof.epsR ℝ q20 q245)
   have q300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q299 (@Eq.refl Bool true)
   let q301 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q7 58 q243)
   let q302 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 58 q245)
   have q303 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q298 q300 (@RankCircuits.Cash.Proof.aj ℝ q20 q301 q302)
   have q304 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q296 q303 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q305 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q258 RankCircuits.Cash.Proof.eps q258 58 (@RankCircuits.Cash.Proof.epsR ℝ q20 q258)
   have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q305 (@Eq.refl Bool true)
   let q307 := RankCircuits.Cash.Proof.pre q7 58 q258
   have q308 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q301 q302) (RankCircuits.Cash.Proof.node q295 q294)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q307)
   have q309 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q304 q306 q308
   let q311 := RankCircuits.Cash.Proof.pre q9 200 q186
   have q312 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q20 q311) (@Eq.refl Bool true)
   have q313 := RankCircuits.Cash.Proof.preL q7 _ _ _ 58 (RankCircuits.Cash.Proof.preR q9 _ _ _ 200 q185)
   have q314 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q313 rfl
   have q315 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q311) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q307)
   have q316 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q312 q314 q315
   have q318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q7 q243 _ _ 58 58 (@RankCircuits.Cash.Proof.preB ℝ _ q9 q46 _ q46 200 300
     (@RankCircuits.Cash.Proof.epsR ℝ q20 q46))) rfl
   have q319 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q7 q245 _ _ 58 58 (@RankCircuits.Cash.Proof.preB ℝ _ q9 q225 _ q225 200 300
     (@RankCircuits.Cash.Proof.epsR ℝ q20 q225))) rfl
   let q320 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q201
   let q321 := RankCircuits.Cash.Proof.pre q9 500 q225
   let q322 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 116 q321)
   have q323 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q318 q319 (@RankCircuits.Cash.Proof.ajs ℝ q20 q320 q322)
   have q324 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ q7 q250 _ _ 58 58 (@RankCircuits.Cash.Proof.preB ℝ _ q9 q108 _ q108 200 300
     (@RankCircuits.Cash.Proof.epsR ℝ q20 q108))) rfl
   have q325 := @RankCircuits.Cash.Proof.epsL ℝ q20 (RankCircuits.Cash.Proof.pre q9 300 RankCircuits.Cash.Proof.eps)
   have q326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 58 58 q325) rfl
   let q327 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q207
   let q328 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q7 116 (RankCircuits.Cash.Proof.pre q9 300 RankCircuits.Cash.Proof.eps))
   have q329 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q324 q326 (@RankCircuits.Cash.Proof.aj ℝ q20 q327 q328)
   have q330 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q323 q329 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q331 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q7 q311 _ _ 58 (@RankCircuits.Cash.Proof.preB ℝ _ q9 q186 _ q186 200 300
     (@RankCircuits.Cash.Proof.epsR ℝ q20 q186))) rfl
   let q332 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q214
   have q333 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q327 q328) (RankCircuits.Cash.Proof.node q322 q320)) q332
   have q334 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q330 q331 q333
   have q335 := Grains.Proof.pre_pos _ 58 _ (Grains.Proof.lower _ _ _ q14 q15) q92
   have q337 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q214 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q338 := @RankCircuits.Cash.Proof.left1 ℝ _ q216 q215 q332 RankCircuits.Cash.Proof.z q216 q337 (@RankCircuits.Cash.Proof.azr ℝ q20 q216)
   have q339 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q207 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q340 := @RankCircuits.Cash.Proof.right0 ℝ _ q327 q328 q208 RankCircuits.Cash.Proof.z q328 q339 (@RankCircuits.Cash.Proof.azl ℝ q20 q328)
   have q341 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q201 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q342 := RankCircuits.Cash.Proof.node q322 q204
   have q343 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q20 q204 q322) q341 (@RankCircuits.Cash.Proof.azr ℝ q20 q342)
   have q344 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q340 q343 (@RankCircuits.Cash.Proof.aj ℝ q20 q328 q342)
   have q345 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.node q328 q342) q216
   have q346 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q344 q338 q345
   have q348 := @RankCircuits.Cash.Proof.preB ℝ _ q9 RankCircuits.Cash.Proof.eps q225 q225 200 300 (@RankCircuits.Cash.Proof.epsL ℝ q20 q225)
   let q349 := RankCircuits.Cash.Proof.pre q9 300 q225
   have q350 := @RankCircuits.Cash.Proof.preL ℝ _ q7 (RankCircuits.Cash.Proof.pre q9 200 RankCircuits.Cash.Proof.eps) q349 q321 116 q348
   have q351 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q350 (@Eq.refl Bool true)
   have q352 := @RankCircuits.Cash.Proof.preB ℝ _ q9 RankCircuits.Cash.Proof.eps q49 q49 200 300 (@RankCircuits.Cash.Proof.epsL ℝ q20 q49)
   have q353 := @RankCircuits.Cash.Proof.preL ℝ _ q7 (RankCircuits.Cash.Proof.pre q9 200 RankCircuits.Cash.Proof.eps) q101 q203 116 q352
   have q354 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q353 (@Eq.refl Bool true)
   have q355 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q351 q354 (@RankCircuits.Cash.Proof.aj ℝ q20 q322 q204)
   have q356 := RankCircuits.Cash.Proof.preB q9 _ _ _ 200 100 q21
   have q357 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q7 _ _ _ 116 q356) rfl
   have q358 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q357 q355 (@RankCircuits.Cash.Proof.aj ℝ q20 q328 q342)
   have q359 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q7 _ q149 _ 116 (@RankCircuits.Cash.Proof.preL ℝ _ q9 _ q149 q149 200
     (@RankCircuits.Cash.Proof.epsL ℝ q20 q149))) rfl
   have q360 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q358 q359 q345
   have q362 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q225 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q363 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q225
   have q364 := @RankCircuits.Cash.Proof.normNeg ℝ _ q2 q226 q363 (@RankCircuits.Cash.Proof.normAtom ℝ q20 q2) q362
   have q365 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q45) q364 (@RankCircuits.Cash.Proof.aj ℝ q20 q50 q363)
   have q366 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q365 h
   have q367 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
   have q368 := RankCircuits.Cash.Proof.preR q9 _ _ _ 300 (@RankCircuits.Cash.Proof.epsR ℝ q20 q225)
   have q369 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q368 rfl
   let q370 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q101
   let q371 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q349
   have q372 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q367 q369 (@RankCircuits.Cash.Proof.ajs ℝ q20 q370 q371)
   have q373 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q366 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q92 rfl) q372
   have q374 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q349 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q375 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q101 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q376 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q349) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q101) q371 q370 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q374 q375 q83
   let q377 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q9 100 RankCircuits.Cash.Proof.eps)
   have q378 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q376 (@RankCircuits.Cash.Proof.azr ℝ q20 q377)
   have q379 := @RankCircuits.Cash.Proof.aj ℝ q20 q377 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q149)
   have q380 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q378 q379
   have q382 := @RankCircuits.Cash.Proof.sendCmp ℝ q20 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Fintype.card ι) (Scale.T P.s ^ 50 :) card
   have q383 := @RankCircuits.Cash.Rules.castNatPow ℝ q20 (Scale.T P.s) 50
   have q384 := @RankCircuits.Cash.Proof.cLeaf ℝ q20 q149 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q385 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q20 q56) q384
   let q386 := RankCircuits.Cash.Proof.pre q9 50 RankCircuits.Cash.Proof.eps
   let q387 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q386
   have q388 := @RankCircuits.Cash.Proof.aj ℝ q20 q387 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q149)
   have q389 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q383 q274) q385 q388
   have q390 := RankCircuits.Cash.Proof.certify _ _ _ _ q389 q382
   have q392 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q20 q386) rfl
   have q393 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 50 50 q21) rfl
   have q394 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q392 q393 (@RankCircuits.Cash.Proof.ajs ℝ q20 q387 q377)
   have q396 := Grains.Proof.step _ _ _ q17 (@Grains.Proof.head _ q9 1000000 _ (@Grains.Proof.tail q7 _ 64 _ q16)) 0 50 _ 50 _ _ (Grains.Proof.nil q9) rfl
   have q397 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q14 q15) (Grains.Proof.head _ _ _ _ q16) 0 0 _ 50000000 RankCircuits.Cash.Proof.eps q386 q396 rfl
   have q398 := Grains.Proof.step _ _ _ q14 q15 0 0 _ 3200000000 RankCircuits.Cash.Proof.eps q386 q397 rfl
   have q399 := Grains.Proof.step _ _ _ q13 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 102400000000 RankCircuits.Cash.Proof.eps q386 q398 rfl
   have q400 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 3276800000000 RankCircuits.Cash.Proof.eps q386 q399 rfl
   have q401 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q11 0 0 _ 3276800000000 RankCircuits.Cash.Proof.eps q386 q400 rfl
   have q402 := Grains.Proof.repay 1000000 3276800000000 13 RankCircuits.Cash.Proof.eps q386 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q387) (Grains.Proof.b_one 1000000 rfl) q401 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q387)
   have q403 := @RankCircuits.Cash.Proof.hpos ℝ q20 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q404 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) q21 rfl
   have q405 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q20 q386) rfl
   have q406 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q386)
   have q407 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q404 q405 q406
   have q408 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q402 q403 q407
   have q409 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q19 rfl
   have q410 := @RankCircuits.Cash.Proof.aj ℝ q20 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q387
   have q411 := @RankCircuits.Cash.Proof.aLeaf ℝ q20 q386 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q412 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q411 q410
   have q413 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q408 q409 q412
   have q415 := fun (q1 : ¬q2 - 2 * q4 ≤ q5 + q6 / q8 + 1 / q10) => have q238 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q237 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q262 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q238 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q219 rfl) q261 :); have q289 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q262
     (RankCircuits.Cash.Proof.heqMul _ _ _ q284 q288) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q282 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q282 _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q257 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q310 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q289 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q164 rfl) q309 :); have q317 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q310
     (RankCircuits.Cash.Proof.heqMul _ _ _ q197 q316) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q307 _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q336 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q317 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q335 rfl) q334 :);
     have q347 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q221 q336 q346 :); have q361 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (@Grains.Proof.pos _ _
     (@Grains.Proof.pre_pos q7 116 _ (Grains.Proof.lower _ _ _ q14 q15) (@Grains.Proof.pre_pos q9 200 _ q18 Grains.Proof.eps_pos)) rfl) q347 q360 :);
     have q381 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q361 q373 q380 :); have q391 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q381 q390
     (@RankCircuits.Cash.Proof.both ℝ _ q377 _ q387 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q377 q387) q384 (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q395 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q19 rfl) q391 q394 :); have q414 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q395 q413 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q387 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _
     (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q386 _ _ (@Eq.refl Bool true)) q83) :); (RankCircuits.Cash.Proof.hfalse q414 :)
   exact Classical.byContradiction q415)

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
