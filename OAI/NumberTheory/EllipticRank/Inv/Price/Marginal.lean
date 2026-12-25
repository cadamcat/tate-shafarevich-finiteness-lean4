-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Price.Blank

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
open OAI.NumberTheory.RankCircuits.Flow

open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet}

namespace Sound

variable (hw : Sound E w)

include hw

/-- Marginal cost bound even with warm-up.
Pay to toggle B off or on by stitching with a depth-a step there. -/
theorem marginal (v) (A B : Block P.W.Sym (P.K.ports v))
    (h : w.Has (A.slots.prod B.slots))
    {a : ℝ} (ha : 0 ≤ a) (hc : B.Clamp a) :
    |w.q.cost v (A.prod B) - w.q.cost v A| ≤
      a * (B.slots.total wrate + B.slots.total werr) := by
  let t : Tape B.c Clock.dry := .step _ a
  let z : Tape B.c (P.K.ports v) := .step _ 0
  let x := A.tape
  let y := B.tape
  have j := hw.core (A.c.prod B.c) h
  have lo : y.scene.Stitch t.scene z.scene :=
    (Tape.step_stitch _ (-a) a 0 (neg_add_cancel a).ge).up (Tape.clamp_lower hc) le_rfl
  have up : z.scene.Stitch t.scene y.scene :=
    (Tape.step_stitch _ 0 a a (zero_add a).ge).down (Tape.clamp_upper hc)
  have q : w.q.fare none t ≤ a * (B.slots.total wrate + B.slots.total werr) := by
    have s := hw.step_upper B.c h.right a
    rw [abs_of_nonneg ha, ← mul_add] at s
    exact s
  have b := j.merge (v := v) (Tape.prod_stitch (Tape.stitch_zero x) lo)
  have c := j.merge (v := v) (Tape.prod_stitch (Tape.stitch_zero x) up)

  rw [show z = 0 from rfl, hw.zero_right v x h, hw.zero_left none t h] at b c
  change |w.q.fare v (x.prod y) - w.q.fare v x| ≤ _
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := Db.fare w.q v (Tape.prod x y)
   let qq3 := qq2 - Db.fare w.q v x
   let qq4 := |qq3|
   let qq5 := SlotList.total (Block.slots B) wrate
   let qq6 := SlotList.total (Block.slots B) werr
   let qq8 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let qq9 := |qq3|
   have qq10 := @RankCircuits.Cash.Proof.normAtom ℝ qq8 (Db.fare w.q v (Block.tape A))
   let qq11 := RankCircuits.Cash.Proof.pre (Db.fare w.q v (Block.tape A)) 1 RankCircuits.Cash.Proof.eps
   have qq12 := @RankCircuits.Cash.Proof.cLeaf ℝ qq8 qq11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq13 := RankCircuits.Cash.Proof.pre qq2 1 RankCircuits.Cash.Proof.eps
   let qq14 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq13
   let qq15 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq11
   have qq16 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq8 qq2) (RankCircuits.Cash.Proof.normNeg _ _ _ qq10 qq12) (@RankCircuits.Cash.Proof.aj ℝ qq8 qq14 qq15)
   let qq17 := RankCircuits.Cash.Proof.pre qq4 1 RankCircuits.Cash.Proof.eps
   have qq18 := @RankCircuits.Cash.Proof.cLeaf ℝ qq8 qq17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq19 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq8 qq4) qq18
   let qq20 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq17
   let qq21 := RankCircuits.Cash.Proof.node qq20 qq15
   have qq22 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq8 qq15 qq20) (@RankCircuits.Cash.Proof.aj ℝ qq8 qq14 qq21)
   have qq23 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq16 qq19 qq22
   have qq25 := fun (qq7 : qq9 = qq3) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq23 qq7
   have qq27 := @RankCircuits.Cash.Proof.cLeaf ℝ qq8 qq13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq28 := @RankCircuits.Cash.Proof.cLeaf ℝ qq8 qq11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq29 := @RankCircuits.Cash.Proof.azl ℝ qq8 RankCircuits.Cash.Proof.z
   let qq30 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq13
   let qq31 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq11
   have qq32 := @RankCircuits.Cash.Proof.both ℝ _ qq14 qq15 qq30 qq31 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq27 qq28 qq29
   have qq33 := @RankCircuits.Cash.Proof.aj ℝ qq8 qq30 (RankCircuits.Cash.Proof.node qq20 qq31)
   have qq34 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq8 qq31 qq20) qq33
   have qq35 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ qq16 qq32) qq19 qq34
   have qq37 := fun (qq26 : qq9 = -qq3) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq35 qq26
   have qq38 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ qq8 qq3)
   have qq40 := @RankCircuits.Cash.Proof.epsL ℝ qq8 (RankCircuits.Cash.Proof.pre qq6 1 RankCircuits.Cash.Proof.eps)
   have qq41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL a _ _ _ 1 qq40) (@Eq.refl Bool true)
   have qq42 := @RankCircuits.Cash.Proof.epsL ℝ qq8 (RankCircuits.Cash.Proof.pre qq5 1 RankCircuits.Cash.Proof.eps)
   have qq43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL a _ _ _ 1 qq42) (@Eq.refl Bool true)
   let qq44 := RankCircuits.Cash.Proof.pre a 1 (RankCircuits.Cash.Proof.pre qq6 1 RankCircuits.Cash.Proof.eps)
   let qq45 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq44
   let qq46 := RankCircuits.Cash.Proof.pre a 1 (RankCircuits.Cash.Proof.pre qq5 1 RankCircuits.Cash.Proof.eps)
   let qq47 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq46
   have qq48 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq41 qq43 (@RankCircuits.Cash.Proof.ajs ℝ qq8 qq45 qq47)
   have qq49 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq8 a) (@RankCircuits.Cash.Proof.normAdd ℝ _ qq5 qq6 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ qq5)
     (@RankCircuits.Cash.Proof.normAtom ℝ _ qq6) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) qq48
   have qq50 := @RankCircuits.Cash.Proof.cLeaf ℝ qq8 qq46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq51 := @RankCircuits.Cash.Proof.cLeaf ℝ qq8 qq44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq52 := @RankCircuits.Cash.Proof.both ℝ _ qq47 qq45 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq46) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq44) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq50 qq51 qq29
   have qq53 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq8 qq4) (RankCircuits.Cash.Proof.normNeg _ _ _ qq49 qq52) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have qq55 := @RankCircuits.Cash.Proof.normAtom ℝ qq8 (Db.fare w.q none (Tape.step B.c a))
   let qq56 := RankCircuits.Cash.Proof.pre (Db.fare w.q none (Tape.step B.c a)) 1 RankCircuits.Cash.Proof.eps
   have qq57 := @RankCircuits.Cash.Proof.cLeaf ℝ qq8 qq56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq58 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq56
   have qq59 := @RankCircuits.Cash.Proof.aj ℝ qq8 qq47 (RankCircuits.Cash.Proof.node qq45 qq58)
   have qq60 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq8 qq45 qq58) qq59
   have qq61 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq49 (RankCircuits.Cash.Proof.normNeg _ _ _ qq55 qq57) qq60
   have qq62 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq61 q
   have qq63 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ qq2 _ qq30 _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ qq31 _ _ qq10 qq55
     (@RankCircuits.Cash.Proof.ajs ℝ _ qq31 _)) (@RankCircuits.Cash.Proof.normNeg ℝ _ qq2 qq14 qq30 (@RankCircuits.Cash.Proof.normAtom ℝ qq8 qq2) qq27) (@RankCircuits.Cash.Proof.ajs ℝ _ _ qq30)) c
   have qq64 := @RankCircuits.Cash.Proof.cLeaf ℝ qq8 qq56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq65 := @RankCircuits.Cash.Proof.left1 ℝ _ qq45 qq58 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq56) RankCircuits.Cash.Proof.z qq45 qq64 (@RankCircuits.Cash.Proof.azr ℝ qq8 qq45)
   have qq66 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq65 (@RankCircuits.Cash.Proof.aj ℝ qq8 qq45 qq31)
   let qq67 := RankCircuits.Cash.Proof.node qq45 qq31
   have qq68 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq66 (@RankCircuits.Cash.Proof.aj ℝ qq8 qq47 qq67)
   have qq69 := @RankCircuits.Cash.Proof.aj ℝ qq8 qq30 (RankCircuits.Cash.Proof.node qq47 qq67)
   have qq70 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq68 qq69
   have qq71 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq62 qq63 qq70
   have qq72 := @RankCircuits.Cash.Proof.cLeaf ℝ qq8 qq46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq73 := @RankCircuits.Cash.Proof.cLeaf ℝ qq8 qq44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq74 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq17
   let qq75 := RankCircuits.Cash.Proof.node qq74 qq31
   have qq76 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq73 (@RankCircuits.Cash.Proof.aj ℝ qq8 qq74 qq31) (@RankCircuits.Cash.Proof.azl ℝ qq8 qq75)
   have qq77 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq72 qq76 (@RankCircuits.Cash.Proof.azl ℝ qq8 qq75)
   have qq78 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq77 (@RankCircuits.Cash.Proof.aj ℝ qq8 qq30 qq75)
   have qq80 := @RankCircuits.Cash.Proof.cLeaf ℝ qq8 qq17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq81 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq80 qq28 qq29
   have qq82 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq27 qq81 qq29
   have qq86 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ qq15 _ (@RankCircuits.Cash.Proof.normAdd ℝ _ qq2 _ qq14 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq8 qq2) qq55
     (@RankCircuits.Cash.Proof.aj ℝ _ qq14 _)) (RankCircuits.Cash.Proof.normNeg _ _ _ qq10 qq12) (@RankCircuits.Cash.Proof.left1 ℝ _ qq14 _ qq15 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ qq15) (@RankCircuits.Cash.Proof.aj ℝ _ qq14 _))) b
   have qq87 := @RankCircuits.Cash.Proof.right0 ℝ _ qq45 qq58 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq44) RankCircuits.Cash.Proof.z qq58 qq73 (@RankCircuits.Cash.Proof.azl ℝ qq8 qq58)
   have qq88 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq87 (@RankCircuits.Cash.Proof.aj ℝ qq8 qq58 qq74)
   have qq89 := @RankCircuits.Cash.Proof.azl ℝ qq8 (RankCircuits.Cash.Proof.node qq58 qq74)
   have qq90 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq72 qq88 qq89
   have qq94 := fun (qq1 : ¬qq4 ≤ a * (qq5 + qq6)) => have qq54 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq53 (@RankCircuits.Cash.Proof.negLE ℝ _ qq4 _ qq1) :);
     have qq79 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq54 qq71 qq78 :); have qq84 := (fun (qq39 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node qq14 qq21)) =>
     have qq83 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq39 qq79 qq82 :); (RankCircuits.Cash.Proof.hfalse qq83 :) :); have qq85 := (Or.resolve_left (Or.imp qq25 qq37 (And.right (And.right qq38))) qq84 :);
     have qq91 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq54 qq62 qq90 :); have qq92 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq86 qq91 (@RankCircuits.Cash.Proof.left1 ℝ _ qq14 _ _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ _ qq15 qq58 qq74 _ _ _ qq57 (@RankCircuits.Cash.Proof.ajs ℝ _ qq15 qq74) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ qq14 _)) :);
     have qq93 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq85 qq92 (@RankCircuits.Cash.Proof.both ℝ _ qq30 _ qq14 _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq13 _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.both ℝ _ qq20 qq31 qq74 qq15 _ _ _ qq80 qq12 qq29) qq29) :); (RankCircuits.Cash.Proof.hfalse qq93 :)
   exact Classical.byContradiction qq94)

theorem bound (v) (B : Block P.W.Sym (P.K.ports v)) (h : w.Has B.slots)
    {a : ℝ} (ha : 0 ≤ a) (hc : B.Clamp a) :
    |w.q.cost v B| ≤ a * (B.slots.total wrate + B.slots.total werr) := by
  have t := hw.marginal v .nil B
    (h.of_bag (by simp only [_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.port_seed, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Stamp.l_one, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.l_portfolio, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_copies, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_key, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_fuse, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_aux, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi,zero_add])) ha hc
  rwa [(Block.nil_prod _).cost hw.invariant,hw.cost_nil,sub_zero] at t

end Sound

end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet

namespace OAI.NumberTheory.EllipticRank.Gems.Block

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {P : OAI.NumberTheory.RankCircuits.Flow.Ports}
variable {a b : ℝ} {A B : Block α P}

theorem Clamp.mono (h : A.Clamp a) (l : a ≤ b) : A.Clamp b :=
  ⟨fun i => (h.1 i).trans l, fun r m => (h.2 r m).trans l⟩

theorem Clamp.map (h : A.Clamp a) (ρ : Rename α β) : (A.map ρ).Clamp a := h

end OAI.NumberTheory.EllipticRank.Gems.Block
