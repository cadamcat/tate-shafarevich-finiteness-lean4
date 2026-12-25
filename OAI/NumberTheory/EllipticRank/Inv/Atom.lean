-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Probe
public import OAI.NumberTheory.EllipticRank.Inv.API.Clamp

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

abbrev Question (P : Palette) (v : Option P.K.V) :=
  Block P.C.tokens.Sym (P.K.ports v)

open scoped Classical

/-- Probe of interest for reset discrepancy or split rebate. Nil for cash. -/
def Trade.atom (v : Option P.K.V) : P.Trade → P.Question v
  | .reset x y .. => x.diff y
  | .split f .. => f.input.proj 0 P.s.B
  | .cash .. => .nil

@[implicit_reducible] def Joint.part (j : P.Joint) (i : j.list.I) (v : Option P.K.V) :
    P.Question v :=
  if h : j.v = v then h ▸ j.list.slot i else .nil

namespace Cabinet

theorem small_nil (C : P.Cabinet) : C.Small (.nil _) :=
  ⟨by rw [SlotList.size_nil]; exact Nat.zero_le _,C.fits_nil⟩

theorem probe_nil (C : P.Cabinet) {Q : Ports} : C.Probe (.nil (P := Q)) :=
  ⟨C.small_nil,Block.clamp_nil⟩

end Cabinet

namespace Book

/-- Selected probes: individual components of joint requests and trade probes.
Target stabilization on these (cold) and use them for smoothing (hot).
Note that no need to stabilize coupon asks. -/
def atoms (B : P.Book) (v) : Finset (P.Question v) :=
  B.trades.image (Trade.atom v) ∪
    B.joints.biUnion (fun j => Finset.univ.image (fun i => j.part i v))

variable (B : P.Book)

theorem atoms_card (v) : (B.atoms v).card ≤ P.s.M^3 := by
  refine (Finset.card_union_le ..).trans ((Nat.add_le_add
    (Finset.card_image_le.trans B.nt)
    (Finset.card_biUnion_le_card_mul B.joints _ P.s.M (fun j _ =>
      Finset.card_image_le.trans (by rw [Finset.card_univ]; exact j.size)))).trans ?_)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := P.s.M
   let q3 := Finset.card B.joints
   let q4 := q2 ^ 2 + q3 * q2
   let q5 := q2 ^ 3
   let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q7 := @RankCircuits.Cash.Rules.castNatAdd ℝ q6 (q2 ^ 2 :) (q3 * q2)
   have q8 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
   let q9 : ℝ := Nat.cast q2
   have q10 := @RankCircuits.Cash.Proof.preB _ q6 q9 _ _ _ 1 1 q8
   have q11 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
   have q12 := @RankCircuits.Cash.Proof.normPowOne _ q6 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q9)
   have q13 := @RankCircuits.Cash.Proof.powDouble _ q6 _ _ _ _ q12 q11
   have q14 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q6 q2 2) q13
   have q15 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Nat.cast q3)
   let q16 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q3) (nat_lit 1) RankCircuits.Cash.Proof.eps
   have q17 := @RankCircuits.Cash.Proof.preR _ q6 q9 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q16)
   have q18 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
   have q19 := @RankCircuits.Cash.Proof.normMul _ q6 _ _ _ _ _ q15 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q9) q18
   have q20 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ q6 q3 q2) q19
   let q21 := RankCircuits.Cash.Proof.pre q9 (nat_lit 2) RankCircuits.Cash.Proof.eps
   let q22 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q21
   let q23 := RankCircuits.Cash.Proof.pre q9 (nat_lit 1) q16
   let q24 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q23
   have q25 := @RankCircuits.Cash.Proof.normAdd _ q6 _ _ _ _ _ q14 q20 (@RankCircuits.Cash.Proof.aj ℝ q6 q22 q24)
   have q26 := @RankCircuits.Cash.Proof.preB _ q6 q9 _ _ _ 2 1 q8
   have q27 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
   have q28 := @RankCircuits.Cash.Proof.powSucc _ q6 _ _ _ _ _ q13 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q9) q27
   have q29 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q6 q2 3) q28
   let q30 := RankCircuits.Cash.Proof.pre q9 (nat_lit 3) RankCircuits.Cash.Proof.eps
   let q31 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q30
   have q32 := @RankCircuits.Cash.Proof.ajs ℝ q6 q31 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q33 := @RankCircuits.Cash.Proof.normAdd _ q6 _ RankCircuits.Cash.Proof.eps _ _ _ q29 (@RankCircuits.Cash.Proof.normOne ℝ q6) q32
   have q34 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q36 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
   have q37 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q34 q35 q36
   have q38 := @RankCircuits.Cash.Proof.normNeg _ q6 (RankCircuits.Cash.Proof.node (Nat.cast q5) RankCircuits.Cash.Proof.eps) _ _ q33 q37
   have q39 := @RankCircuits.Cash.Proof.ajs ℝ q6 q22 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   let q40 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q30
   have q41 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q22) (RankCircuits.Cash.Proof.node q24 q40)
   have q42 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q39 (@RankCircuits.Cash.Proof.aj ℝ q6 q24 q40) q41
   have q43 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (Eq.trans q7 q25) q38 q42
   have q46 := @RankCircuits.Cash.Proof.sendCmp ℝ q6 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q3 q2 (@nj P B)
   have q47 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q48 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ q15 q47
   have q49 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q9 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
   have q50 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q9) q48 q49
   have q51 := @RankCircuits.Cash.Proof.certify _ q6 _ _ _ _ q50 q46
   have q52 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q53 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q52
   have q54 := Grains.Proof.lower _ _ _ q53 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q55 := Grains.Proof.lower _ _ _ q54 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q56 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q57 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q58 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q55 q56) (Grains.Proof.head _ _ _ _ q57)
   have q59 := Grains.Proof.pre_pos _ 1 _ q58 Grains.Proof.eps_pos
   have q60 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q17 rfl
   have q61 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q23) q22
   have q62 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q60 q11 q61
   have q63 := @RankCircuits.Cash.Proof.hmul _ q6 _ _ _ _ _ q51 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q59 rfl) q62
   have q64 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q21 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q65 := RankCircuits.Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q21
   have q66 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q65
   have q67 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ q64 q66
   have q68 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q69 := @RankCircuits.Cash.Proof.left0 ℝ q6 q24 q40 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q23) RankCircuits.Cash.Proof.z q40 q68 (@RankCircuits.Cash.Proof.azl ℝ q6 q40)
   have q70 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q65) q40
   have q71 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q67 q69 q70
   have q73 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q55 q56) (Grains.Proof.head _ _ _ _ q57) 2 3 _ 1 _ _ (Grains.Proof.nil q9) rfl
   have q74 := Grains.Proof.step _ _ _ q55 q56 0 0 _ 64 q21 q30 q73 rfl
   have q75 := Grains.Proof.step _ _ _ q54 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2048 q21 q30 q74 rfl
   have q76 := Grains.Proof.step _ _ _ q53 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65536 q21 q30 q75 rfl
   have q77 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q52 0 0 _ 65536 q21 q30 q76 rfl
   let q78 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000, d := nat_lit 0 } q21
   have q79 := Grains.Proof.repay 1000000 65536 13 q21 q30 (RankCircuits.Cash.Proof.node q78 q31) (Grains.Proof.b_one 1000000 rfl) q77 (@Eq.refl Bool true) (@RankCircuits.Cash.Proof.aj ℝ q6 q78 q31)
   have q80 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q81 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q21) rfl
   have q82 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q30) rfl
   let q83 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } q21
   let q84 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 499999999999999999999999999999999999999999999999999999999999999999999999999999 } q30
   have q85 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q81 q82 (@RankCircuits.Cash.Proof.aj ℝ q6 q83 q84)
   have q86 := @RankCircuits.Cash.Proof.hmul _ q6 _ _ _ _ _ q79 q80 q85
   have q87 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q88 := @RankCircuits.Cash.Proof.ajs ℝ q6 q83 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   let q89 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q83
   have q90 := @RankCircuits.Cash.Proof.left0 _ q6 _ _ _ _ _ q88 (@RankCircuits.Cash.Proof.aj ℝ q6 q89 q84)
   have q91 := @RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q86 q87 q90
   have q92 := Grains.Proof.pre_pos _ 3 _ q58 Grains.Proof.eps_pos
   have q93 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q92 rfl
   have q94 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q30 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q95 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ q94 (@RankCircuits.Cash.Proof.aj ℝ q6 q89 q31)
   have q96 := @RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q91 q93 q95
   have q97 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q98 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q21 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q99 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q97 q98 q36
   have q100 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q101 := @RankCircuits.Cash.Proof.both ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q65) q40 q89 q31 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q99 q100 q36
   have q103 := fun (q1 : ¬q4 ≤ q5) => have q44 := (@RankCircuits.Cash.Proof.sendGap ℝ q6 ℕ (RankCircuits.Cash.embeddingNat ℝ) q5 q4 rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
     have q45 := (@RankCircuits.Cash.Proof.certify ℝ q6 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.node (Nat.cast q5) RankCircuits.Cash.Proof.eps) (Nat.cast q4) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node
     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q22) (RankCircuits.Cash.Proof.node q24 q40)) q43 q44 :); have q72 := (@RankCircuits.Cash.Proof.hadd _ q6 _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q45 q63 q71 :);
     have q102 := (@RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q72 q96 q101 :); (@RankCircuits.Cash.Proof.hfalse _ q6 q102 :)
   exact Classical.byContradiction q103)

theorem trade_atom {t} (h : t ∈ B.trades) (v) : t.atom v ∈ B.atoms v :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)

theorem joint_atom {j} (h : j ∈ B.joints) (i) : j.list.slot i ∈ B.atoms j.v := by
  have e : j.list.slot i = j.part i j.v := by simp [Joint.part]
  rw [e]
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨j,h,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩)

theorem small_reset {α : Shape P.g} {x y : Bundle P.C.tokens α} {hx hy}
    (h : Trade.reset x y hx hy ∈ B.trades) :
    B.Small (x.slots.prod y.slots) := by
  have xfit : B.Fits x.slots := Cabinet.fits_of_lot (B.input h)
  have yfit : B.Fits y.slots := Cabinet.fits_of_lot (B.output h)
  refine ⟨?_,xfit.prod yfit⟩
  simp only [_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := SlotList.size x.l
   let q3 := SlotList.size y.l
   let q4 := P.s.M
   let q5 := q4 ^ 5
   let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q7 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
   let q8 : ℝ := Nat.cast q4
   have q9 := @RankCircuits.Cash.Proof.preB _ q6 q8 _ _ _ 1 1 q7
   have q10 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
   have q11 := @RankCircuits.Cash.Proof.normPowOne _ q6 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q8)
   have q12 := @RankCircuits.Cash.Proof.powDouble _ q6 _ _ _ _ q11 q10
   have q13 := @RankCircuits.Cash.Proof.preB _ q6 q8 _ _ _ 2 2 q7
   have q14 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
   have q15 := @RankCircuits.Cash.Proof.powDouble _ q6 _ _ _ _ q12 q14
   have q16 := @RankCircuits.Cash.Proof.preB _ q6 q8 _ _ _ 4 1 q7
   have q17 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
   have q18 := @RankCircuits.Cash.Proof.powSucc _ q6 _ _ _ _ _ q15 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q8) q17
   have q19 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q6 q4 5) q18
   let q20 := RankCircuits.Cash.Proof.pre q8 (nat_lit 5) RankCircuits.Cash.Proof.eps
   let q21 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q20
   have q22 := @RankCircuits.Cash.Proof.ajs ℝ q6 q21 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q23 := @RankCircuits.Cash.Proof.normAdd _ q6 _ RankCircuits.Cash.Proof.eps _ _ _ q19 (@RankCircuits.Cash.Proof.normOne ℝ q6) q22
   have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q26 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
   have q27 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q24 q25 q26
   have q28 := @RankCircuits.Cash.Proof.normNeg _ q6 (RankCircuits.Cash.Proof.node (Nat.cast q5) RankCircuits.Cash.Proof.eps) _ _ q23 q27
   have q29 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Nat.cast q2)
   have q30 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Nat.cast q3)
   let q31 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q2) (nat_lit 1) RankCircuits.Cash.Proof.eps
   let q32 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q31
   let q33 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q3) (nat_lit 1) RankCircuits.Cash.Proof.eps
   let q34 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q33
   have q35 := @RankCircuits.Cash.Proof.normAdd _ q6 _ _ _ _ _ q29 q30 (@RankCircuits.Cash.Proof.aj ℝ q6 q32 q34)
   have q36 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q6 q2 q3) q35
   have q37 := @RankCircuits.Cash.Proof.ajs ℝ q6 q32 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   let q38 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q20
   have q39 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q32) (RankCircuits.Cash.Proof.node q34 q38)
   have q40 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q37 (@RankCircuits.Cash.Proof.aj ℝ q6 q34 q38) q39
   have q41 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ q36 q28 q40
   have q44 := @RankCircuits.Cash.Proof.sendCmp ℝ q6 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q2 q4 (And.left hx)
   have q45 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q46 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ q29 q45
   let q47 := RankCircuits.Cash.Proof.pre q8 (nat_lit 1) RankCircuits.Cash.Proof.eps
   let q48 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q47
   have q49 := @RankCircuits.Cash.Proof.ajs ℝ q6 q48 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q31)
   have q50 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q8) q46 q49
   have q51 := @RankCircuits.Cash.Proof.certify _ q6 _ _ _ _ q50 q44
   have q52 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q53 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ q45 q52
   let q54 := RankCircuits.Cash.Proof.node q38 q48
   have q55 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q38 q48) (@RankCircuits.Cash.Proof.aj ℝ q6 q34 q54)
   have q56 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q34 q54)
   have q57 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q53 q55 q56
   have q59 := @RankCircuits.Cash.Proof.sendCmp ℝ q6 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q3 q4 (And.left hy)
   have q60 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q61 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ q30 q60
   have q62 := @RankCircuits.Cash.Proof.ajs ℝ q6 q48 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q33)
   have q63 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q8) q61 q62
   have q64 := @RankCircuits.Cash.Proof.certify _ q6 _ _ _ _ q63 q59
   have q65 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q47 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q66 := RankCircuits.Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q47
   have q67 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ q65 (@RankCircuits.Cash.Proof.aj ℝ q6 q38 q66)
   let q68 := RankCircuits.Cash.Proof.node q38 q66
   have q69 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q60 q67 (@RankCircuits.Cash.Proof.azl ℝ q6 q68)
   have q70 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q68
   have q71 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ q69 q70
   have q73 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q74 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q73
   have q75 := Grains.Proof.lower _ _ _ q74 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q76 := Grains.Proof.lower _ _ _ q75 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q77 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q78 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q79 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q76 q77) (Grains.Proof.head _ _ _ _ q78) 1 5 _ 4 _ _ (Grains.Proof.nil q8) rfl
   have q80 := Grains.Proof.step _ _ _ q76 q77 0 0 _ 256 q47 q20 q79 rfl
   have q81 := Grains.Proof.step _ _ _ q75 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 8192 q47 q20 q80 rfl
   have q82 := Grains.Proof.step _ _ _ q74 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 262144 q47 q20 q81 rfl
   have q83 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 262144 q47 q20 q82 rfl
   let q84 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000, d := nat_lit 0 } q47
   have q85 := Grains.Proof.repay 1000000 262144 13 q47 q20 (RankCircuits.Cash.Proof.node q21 q84) (Grains.Proof.b_one 1000000 rfl) q83 (@Eq.refl Bool true) (@RankCircuits.Cash.Proof.ajs ℝ q6 q84 q21)
   have q86 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q87 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q20) rfl
   have q88 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q47) rfl
   let q89 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 499999999999999999999999999999999999999999999999999999999999999999999999999999 } q20
   let q90 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } q47
   have q91 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q87 q88 (@RankCircuits.Cash.Proof.aj ℝ q6 q89 q90)
   have q92 := @RankCircuits.Cash.Proof.hmul _ q6 _ _ _ _ _ q85 q86 q91
   have q93 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q94 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.node q89 q90) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q95 := @RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q92 q93 q94
   have q96 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q76 q77) (Grains.Proof.head _ _ _ _ q78)
   have q97 := Grains.Proof.pre_pos _ 5 _ q96 Grains.Proof.eps_pos
   have q98 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q97 rfl
   have q99 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q20 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q100 := @RankCircuits.Cash.Proof.left0 _ q6 _ _ _ _ _ q99 (@RankCircuits.Cash.Proof.aj ℝ q6 q21 q90)
   have q101 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q21 q90)
   have q102 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ q100 q101
   have q103 := @RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q95 q98 q102
   have q104 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q105 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q106 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q47 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q107 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q105 q106 q26
   have q108 := @RankCircuits.Cash.Proof.both ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q68 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     (RankCircuits.Cash.Proof.node q21 q90) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q104 q107 q26
   have q110 := fun (q1 : ¬q2 + q3 ≤ q5) => have q42 := (@RankCircuits.Cash.Proof.sendGap ℝ q6 ℕ (RankCircuits.Cash.embeddingNat ℝ) q5 (q2 + q3) rfl (@RankCircuits.Cash.Proof.negLE ℕ _ _ q5 q1) :);
     have q43 := (@RankCircuits.Cash.Proof.certify _ q6 _ _ _ _ q41 q42 :); have q58 := (@RankCircuits.Cash.Proof.hadd _ q6 _ _ _ _ _ q43 q51 q57 :);
     have q72 := (@RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q58 q64 q71 :);
     have q109 := (@RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q72 q103 q108 :); (@RankCircuits.Cash.Proof.hfalse _ q6 q109 :)
   exact Classical.byContradiction q110)

theorem trade_probe {t} (h : t ∈ B.trades) (v) : B.Probe (t.atom v) := by
  cases t with
  | reset x y _ _ =>
    rw [Trade.atom]
    refine ⟨?_,Bundle.clamp_diff x y (by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                          have q3 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast P.s.M)
                                          let q4 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast P.s.M) 1 RankCircuits.Cash.Proof.eps
                                          have q5 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q6 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                          have q7 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q3 q5) q6
                                          have q9 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                          have q10 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q9
                                          have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                          have q12 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                          have q13 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                          have q14 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                          have q15 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.head _ _ _ _ q14) 0 1 _ 1 _ _ (Grains.Proof.nil (Nat.cast P.s.M)) rfl
                                          have q16 := Grains.Proof.step _ _ _ q12 q13 0 0 _ 64 RankCircuits.Cash.Proof.eps q4 q15 rfl
                                          have q17 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                            (Scale.grain P.s))))) 0 0 _ 2048 RankCircuits.Cash.Proof.eps q4 q16 rfl
                                          have q18 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65536 RankCircuits.Cash.Proof.eps q4 q17 rfl
                                          have q19 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 65536 RankCircuits.Cash.Proof.eps q4 q18 rfl
                                          have q20 := Grains.Proof.repay 1000000 65536 13 RankCircuits.Cash.Proof.eps q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                            ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4))
                                            (Grains.Proof.b_one 1000000 rfl) q19 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q21 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                          have q22 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                          have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                            (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q22 rfl
                                          have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                            (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q4) rfl
                                          have q25 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                            ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q4)
                                          have q26 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q23 q24 q25
                                          have q27 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q20 q21 q26
                                          have q28 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.head _ _ _ _ q14)
                                          have q29 := Grains.Proof.pre_pos _ 1 _ q28 Grains.Proof.eps_pos
                                          have q30 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q29 rfl
                                          have q31 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                            (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                          have q32 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                          have q33 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q27 q30 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q31 q32)
                                          have q35 := fun (q1 : @Not (@LE.le ℝ _ 1 (Nat.cast P.s.M))) => have q8 := (@RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ q7 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                            have q34 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q8 q33 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                            (@RankCircuits.Cash.Proof.cLeaf ℝ _ q4 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q34 :)
                                          exact Classical.byContradiction q35))⟩
    rw [Bundle.slots_diff]
    exact B.small_reset h
  | split f _ _ =>
    exact ⟨(B.split h).small,Bundle.clamp_proj _ _ _ (by (set_option backward.isDefEq.respectTransparency false in
                                                          let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                          have q4 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre |0| 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q5 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (|0|)) q4
                                                          have q6 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre |0| 1 RankCircuits.Cash.Proof.eps))
                                                          have q7 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q5 q6
                                                          have q9 := fun (q2 : @Eq ℝ (|0|) 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q7 q2
                                                          have q12 := fun (q10 : @Eq ℝ (|0|) (-0)) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _
                                                            (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) (@RankCircuits.Cash.Proof.azl ℝ _ _)) q5 q6) q10
                                                          have q13 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q3 0)
                                                          have q15 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                          have q16 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q15
                                                          have q17 := Grains.Proof.lower _ _ _ q16 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                          have q18 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                          have q19 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                          have q20 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                          have q21 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q18 q19) (Grains.Proof.head _ _ _ _ q20)
                                                          have q22 := Grains.Proof.pre_pos _ 1 _ q21 Grains.Proof.eps_pos
                                                          have q23 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast P.s.M)
                                                          have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast P.s.M) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q25 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre |0| 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                                            ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast P.s.M) 1 RankCircuits.Cash.Proof.eps))
                                                          have q26 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (|0|)) (RankCircuits.Cash.Proof.normNeg _ _ _ q23 q24) q25
                                                          have q28 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre |0| 1 RankCircuits.Cash.Proof.eps)
                                                          have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q28 rfl
                                                          have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                                          have q33 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast P.s.M) 1 RankCircuits.Cash.Proof.eps)
                                                          have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q33 rfl
                                                          have q36 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                                          have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q41 := fun (q1 : @Not (@LE.le ℝ _ (|0|) (Nat.cast P.s.M))) => have q27 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q26
                                                            (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q39 := (fun (q14 : @RankCircuits.Cash.Proof.Holds ℝ _ RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                                            (RankCircuits.Cash.Proof.pre |0| 1 RankCircuits.Cash.Proof.eps))) => have q31 := (RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q14 q30) q29 :);
                                                            have q32 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q27 q31 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q4 (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                                                            have q35 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q22 rfl) q32 q34 :);
                                                            have q38 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q35 q36 q37 :); (RankCircuits.Cash.Proof.hfalse q38 :) :); (Or.elim (Or.imp q9 q12 (And.right (And.right q13))) q39 q39 :)
                                                          exact Classical.byContradiction q41)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                     let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                                     have q3 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast P.s.M)
                                                                                                     let q4 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast P.s.M) 1 RankCircuits.Cash.Proof.eps
                                                                                                     have q5 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                     have q6 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                       (RankCircuits.Cash.Proof.pre P.s.B 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                                                                                     have q7 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 P.s.B)
                                                                                                       (RankCircuits.Cash.Proof.normNeg _ _ _ q3 q5) q6
                                                                                                     have q9 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast P.s.l)
                                                                                                     have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre P.s.B 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                                                                                                       (⟨0, 1, 0⟩) rfl
                                                                                                     have q11 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 P.s.B) q10
                                                                                                     let q12 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast P.s.l) 1 RankCircuits.Cash.Proof.eps
                                                                                                     have q13 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                                       (RankCircuits.Cash.Proof.pre P.s.B 1 RankCircuits.Cash.Proof.eps))
                                                                                                     have q14 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q9 q11 q13
                                                                                                     have q15 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q14 (Scale.B_le P.s)
                                                                                                     have q17 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                                                     have q18 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q17
                                                                                                     have q19 := Grains.Proof.lower _ _ _ q18 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                                       (Scale.grain P.s))))
                                                                                                     have q20 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _
                                                                                                       (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                                                     have q21 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _
                                                                                                       (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                                                     have q22 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _
                                                                                                       (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                                                     have q23 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q20 q21) (Grains.Proof.head _ _ _ _ q22) 0 1 _ 1 _ _ (Grains.Proof.nil
                                                                                                       (Nat.cast P.s.M)) rfl
                                                                                                     have q24 := Grains.Proof.step _ _ _ q20 q21 0 0 _ 64 RankCircuits.Cash.Proof.eps q4 q23 rfl
                                                                                                     have q25 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _
                                                                                                       (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2048 RankCircuits.Cash.Proof.eps q4 q24 rfl
                                                                                                     have q26 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                                       (Scale.grain P.s)))) 1 0 _ 65535 RankCircuits.Cash.Proof.eps q4 q25 rfl
                                                                                                     have q27 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _
                                                                                                       (@Scale.grain _))) 0 0 _ 65535 q12 q4 q26 rfl
                                                                                                     have q28 := Grains.Proof.repay 1000000 65535 13 q12 q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                                                       ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q12) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4))
                                                                                                       (Grains.Proof.b_one 1000000 rfl) q27 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                                     have q29 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                                                                     have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                                                       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩)
                                                                                                       (@RankCircuits.Cash.Proof.epsR ℝ q2 q12) rfl
                                                                                                     have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩)
                                                                                                       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                                       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q4) rfl
                                                                                                     have q32 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12) (RankCircuits.Cash.Proof.leaf
                                                                                                       ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q4)
                                                                                                     have q33 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q30 q31 q32
                                                                                                     have q34 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q28 q29 q33
                                                                                                     have q35 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q20 q21) (Grains.Proof.head _ _ _ _ q22)
                                                                                                     have q36 := Grains.Proof.pre_pos _ 1 _ q35 Grains.Proof.eps_pos
                                                                                                     have q37 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q36 rfl
                                                                                                     have q38 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                                       (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                                       (⟨1, 0, 0⟩) rfl
                                                                                                     have q39 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                                                                     have q40 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q34 q37 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q38 q39)
                                                                                                     have q42 := fun (q1 : ¬P.s.B ≤ Nat.cast P.s.M) =>
                                                                                                       have q8 := (@RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ q7 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                                                                       have q16 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q8 q15 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                                                                       (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q10 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                                                       have q41 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q16 q40
                                                                                                       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q12 _ _ rfl)
                                                                                                       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q4 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q41 :)
                                                                                                     exact Classical.byContradiction q42))⟩
  | «cash» => exact Cabinet.probe_nil _

theorem atom {v} {A} (a : A ∈ B.atoms v) : B.Probe A := by
  rcases Finset.mem_union.mp a with a|a
  · obtain ⟨_,h,rfl⟩ := Finset.mem_image.mp a
    exact B.trade_probe h _
  · obtain ⟨j,h,m⟩ := Finset.mem_biUnion.mp a
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp m
    unfold Joint.part
    split
    · subst v
      exact B.probe h i
    · exact Cabinet.probe_nil _

variable {ι : Type} [Fintype ι]

theorem pi_fits {v} {A : ι → P.Question v} (a : ∀ i, A i ∈ B.atoms v) :
    B.Fits (Block.pi A).slots :=
  Cabinet.fits_pi fun i => (B.atom (a i)).fits

theorem pi_size {v} {A : ι → P.Question v} (a : ∀ i, A i ∈ B.atoms v) :
    (Block.pi A).slots.size ≤ Fintype.card ι * P.s.M^5 := by
  rw [Block.slots_pi,SlotList.size_pi]
  exact (Finset.sum_le_card_nsmul _ _ _ (fun i _ => (B.atom (a i)).size)).trans (by simp)

end Book

end OAI.NumberTheory.EllipticRank.Inv.Palette
