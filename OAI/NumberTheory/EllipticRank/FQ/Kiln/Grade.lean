-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Reset

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

open Inv.Palette.Trade

namespace Batch
variable {x : Batch (prod a b)}

def rebate (x : Batch (prod a b)) : Oracle.Read :=
  Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C) (Shape.prod (delta% (delta% ρ.1).2) (delta% ρ.2)))
    (fun ρ => Oracle.World → ℝ) (fun ρ w => Db.rebate ((delta% (delta% (delta% (delta% ρ.1).1).1).2).reader.table w) (delta% (delta% (delta% (delta% ρ.1).1).1).2).s.B (delta% ρ.2)) (Transfer.Prog.push
    ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C) (Shape.prod (delta% (delta% ρ.1).2) (delta% ρ.2))) (batches
    (prod a b)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g)
    (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (delta% b.1)) x) Oracle.Read (by
      (set_option backward.isDefEq.respectTransparency false in
       have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q31 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
         (q6 : Rep q4.stage a.val q5) => have q29 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q7.run i))).g) (q9 : Rep q7.stage b.val q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame)
         (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _
         (fun i => q5 (q7.run i)) q10 (@Rep.reidx _ _ _ a.val q5 q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes z) _ b.val _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
         (Input.pairShape._proof_1 z a.val b.val) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ ((prod a b).val) _ (fun i => Shape.prod (q5 (q7.run i)) (q8 i)) q10 q13 :);
         have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q14 :); have q27 := (fun (q16 : Reidx q7.stage) (q17 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q7.run
         (q16.run i)))).C) (Shape.prod (q5 (q7.run (q16.run i))) (q8 (q16.run i)))) (q18 : Rep q16.stage x q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q16.run i))))
         (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q7.run (q16.run i))) q19
         (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q7) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes z) _ b.val _ (fun i => q8 (q16.run i)) q20 (Rep.reidx q9 q16) :);
         have q22 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) (batches (prod a b)) _ x _ q17 q21 q18 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std q16.stage Type Oracle.World) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q23 (@Transfer.tr_std q16.stage Type ℝ) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.fits _ (fun ρ =>
         Oracle.World → ℝ) (fun ρ w => Db.rebate (ρ.1.1.1.2.reader.table w) ρ.1.1.1.2.s.B ρ.2) _ Oracle.Read _ q22 q25 :); (Transfer.doneBase q16.stage _ q26 :) :); (Transfer.discharge _ _ (batches (prod a b)) _ _ q15 q27 :) :);
         (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q29 :) :);
         (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q31 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q33 :)
       exact Transfer.doneClose _ _ q35))

def bothWallet (x : Batch (prod a b)) : Oracle.Read :=
  x.low.batch.wallet + x.high.batch.wallet

def payoutRead (x : Batch (prod a b)) :=
  (1 - z.d) • x.bothWallet + x.rebate

open Pick

private theorem split_sell {F : Frame} {a b : Shape F.g} {x : Bundle F.C.tokens (a.prod b)}
    (w : Oracle.World) {g : F.toPalette.GoodFork (fork F x)} {earn : Bool}
    (h : Honest (F.reader.table w) (F.reader.fee w) (.split _ g earn)) :
    let cost := (k F x).batch.l.total (F.reader.fee w) + (i F x).batch.l.total (F.reader.fee w)
    (if earn then (1-F.s.disc)*cost + (F.reader.table w).rebate F.s.B x else cost) ≤
      x.l.total (F.reader.fee w) + F.s.slack (a.prod b).vol := by
  simp only [Honest,input,output] at h
  have v : Inv.Palette.Trade.vol (.split _ g earn) = (a.prod b).vol := by
    change (fork F x).src.total _ = _
    rw [total]; exact x.vol.symm
  simp only [total,v] at h
  simp only [_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi] at h
  dsimp only
  rw [Coin.total,Coin.total,Pick.rebate _ _ (F.reader.blanket w).toInvariant]
  cases earn
  · simpa [payout,payoff] using! h
  · exact h

theorem on_both (h : x.Ready) :
    On z fun w => x.bothWallet w ≤ x.wallet w + slack (prod a b) := by
  unfold On
  (suffices q0 : ∀ (capture : Frame) (capture_1 capture_2 : Shape capture.g) {x : Bundle (Catalog.tokens capture.C) (Shape.prod capture_1 capture_2)}, Inv.Palette.GoodFork capture.toPalette
     (fork capture x) → ∃ t, Requested capture.book t ∧ ∀ (w : Oracle.World), Inv.Palette.Holds capture.extra (capture.reader.table w) (capture.reader.fee w) t → ((fun w => SlotList.total (Coin.batch (k capture x)).l
     (capture.reader.fee w)) + fun w => SlotList.total (Coin.batch (i capture x)).l (capture.reader.fee w)) w ≤ (fun w => SlotList.total x.l (capture.reader.fee w)) w + ((Nat.cast capture.s.M)⁻¹ + Shape.vol
     (Shape.prod capture_1 capture_2) / Nat.cast capture.s.G) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := Input.shapes z
      let q15 : (Input.Reg z) := prod a b
      let q21 := batches q15
      let q44 := fixed ℝ
      have q46 := @instAddElArrFixed._proof_1 Oracle.Worlds ℝ Real.instAdd (wallet (Stamp.batch (low x))) (wallet (Stamp.batch (high x)))
      let q57 := NSA.Arr Oracle.Worlds q44
      let q82 := Input.sz z q15
      have q83 := @instAddHy._proof_1 ℝ Real.instAdd ((Input.M z)⁻¹) (q82 / Input.Gbig z)
      have q88 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q82 (Input.Gbig z)
      have q115 := fun (q1 : ShelfModel.Stage) => have q113 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q111 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
        (q6 : Rep q4.stage a.val q5) => have q109 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q8.run i))).g) (q10 : Rep q8.stage b.val q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5
        (q8.run i)) q11 (@Rep.reidx _ q7 _ a.val q5 q6 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
        (Input.pairShape._proof_1 z a.val b.val) _ q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q15.val _ (fun i => Shape.prod (q5 (q8.run i)) (q9 i)) q11 q14 :); have q17 := (Transfer.Prog.rep_readType _
        (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q16 :); have q108 := (fun (q18 : Reidx q8.stage) (q19 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q8.run (q18.run i)))).C) (Shape.prod (q5 (q8.run (q18.run i)))
        (q9 (q18.run i)))) (q20 : Rep q18.stage x q19) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q4) q8) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q18.run i))) q22 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q18) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q18.run i)) q23 (Rep.reidx q10 q18) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C)
        (Shape.prod ρ.1.2 ρ.2)) q21 _ x _ q19 q24 q20 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => Inv.Palette.GoodFork ρ.1.1.1.2.toPalette (fork ρ.1.1.1.2 ρ.2)) _ _ q25 :); have q106 := (fun (q27 : Reidx q18.stage)
        (q28 : ∀ (i : ShelfModel.Sample), Inv.Palette.GoodFork (q2 (q4.run (q8.run (q18.run (q27.run i))))).toPalette (fork (q2 (q4.run (q8.run (q18.run (q27.run i))))) (q19 (q27.run i)))) => have q101 := (fun (q29 : Obj.El
        (Input.Tickets z)) (q30 : Reidx q27.stage) (q31 : (i : ShelfModel.Sample) → Inv.Palette.Ticket (q2 (q4.run (q8.run (q18.run (q27.run (q30.run i)))))).toPalette) (q32 : Rep q30.stage q29 q31) =>
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q18.run (q27.run (q30.run i)))))) (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q18) q27) q30) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Inv.Palette.Ticket ρ.2.toPalette) (Input.Tickets z) _ q29 _ q31 q33 q32 :); have q35 := (Transfer.Prog.tr_readProp _
        (fun ρ => Requested ρ.1.2.book ρ.2) _ _ q34 :); have q48 := (Rep.reidx (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q18) q27) q30 :); have q98 := (fun (q36 : Obj.El Oracle.Worlds)
        (q37 : Reidx q30.stage) (q38 : ShelfModel.Sample → Oracle.World) (q39 : Rep q37.stage q36 q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q18.run (q27.run
        (q30.run (q37.run i))))))) (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q18) q27) q30) q37) :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ q36 _ q38 q40 q39 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Inv.Palette.Ticket ρ.1.2.toPalette) (Input.Tickets z) _ q29 _ (fun i => q31
        (q37.run i)) q41 (@Rep.reidx _ _ _ q29 q31 q32 q37) :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => Inv.Palette.Holds ρ.1.1.2.extra (ρ.1.1.2.reader.table ρ.1.2) (ρ.1.1.2.reader.fee ρ.1.2) ρ.2) _ _ q42 :);
        have q45 := (@ieval._proof_1 Oracle.Worlds q44 (bothWallet x) q36 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World)
        (@Transfer.Prog.models_empty q37.stage) (@Transfer.tr_std q37.stage Type Oracle.World) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q18.run (q27.run (q30.run
        (q37.run i)))))) q40 (Rep.reidx q48 q37) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q18.run (q27.run (q30.run (q37.run i))))) q49 (@Rep.reidx _ q7 _ b.val _
        (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val _ (Rep.reidx q10 q18) q27) q30) q37) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q21 _ x _ (fun i => q19
        (q27.run (q30.run (q37.run i)))) q50 (@Rep.reidx _ q21 _ x _ (@Rep.reidx _ q21 _ x _ (@Rep.reidx _ q21 _ x q19 q20 q27) q30) q37) :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@low._proof_1 z a b x) _ q51 :);
        have q53 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (stamps a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) (low x) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))⟩, q5 (q8.run (q18.run (q27.run (q30.run
        (q37.run i)))))⟩) (fun i => k (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i))))) q49 q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stamp.batch._proof_1 z a
        (low x)) _ q53 :); have q55 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
        Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) (Stamp.batch (low x)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))⟩, q5 (q8.run
        (q18.run (q27.run (q30.run (q37.run i)))))⟩) (fun i => Coin.batch (k (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i)))))) q49 q54 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _
        (@wallet._proof_1 z a (Stamp.batch (low x))) _ q55 :); have q58 := (@Transfer.Prog.models_push q37.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) q57 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (wallet (Stamp.batch (low x))) (fun i => ⟨PUnit.unit, Oracle.World⟩) (fun i w => SlotList.total (Coin.batch (k (q2 (q4.run (q8.run (q18.run (q27.run (q30.run
        (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i)))))).l ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).reader.fee w)) q47 q56 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _
        (fun i => q9 (q18.run (q27.run (q30.run (q37.run i))))) q40 (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val _ (Rep.reidx q10 q18) q27) q30) q37) :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _
        (@high._proof_1 z a b x) _ q51 :); have q61 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (stamps b) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
        Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) b.val) (high x) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))⟩, q9 (q18.run (q27.run
        (q30.run (q37.run i))))⟩) (fun i => Pick.i (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i))))) q59 q60 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stamp.batch._proof_1 z b
        (high x)) _ q61 :); have q63 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches b) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
        Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) b.val) (Stamp.batch (high x)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))⟩, q9 (q18.run
        (q27.run (q30.run (q37.run i))))⟩) (fun i => Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i)))))) q59 q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _
        (@wallet._proof_1 z b (Stamp.batch (high x))) _ q63 :); have q65 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.2 → ℝ) q57 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        ρ.2 → ℝ) q57 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (wallet (Stamp.batch (low x)))) (wallet (Stamp.batch (high x))) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, fun w =>
        SlotList.total (Coin.batch (k (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i)))))).l ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).reader.fee w)⟩) (fun i w =>
        SlotList.total (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i)))))).l ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run
        (q37.run i))))))).reader.fee w)) q58 q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q44 _ (fun i => ℝ) q47 (@Transfer.tr_std q37.stage Type ℝ) :);
        have q67 := (@Transfer.Prog.models_push q37.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q57 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q44) (bothWallet x) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i => (fun w => SlotList.total (Coin.batch (k (q2 (q4.run
        (q8.run (q18.run (q27.run (q30.run (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i)))))).l ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).reader.fee w)) + fun w => SlotList.total (Coin.batch (Pick.i (q2
        (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i)))))).l ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).reader.fee w)) q66
        (Transfer.Prog.rep_read _ _ _ _ _ q46 _ q65) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q36 _ q38 q67 q39 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q44 _ (ieval
        (bothWallet x) q36) _ (fun i => ((fun w => SlotList.total (Coin.batch (k (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i)))))).l ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run
        (q37.run i))))))).reader.fee w)) + fun w => SlotList.total (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i)))))).l ((q2 (q4.run (q8.run (q18.run (q27.run
        (q30.run (q37.run i))))))).reader.fee w)) (q38 i)) (@Transfer.Prog.models_empty q37.stage) (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q68) :); have q70 := (@instAddHy._proof_1 ℝ Real.instAdd (ieval (wallet x) q36) (slack q15) :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q18.run (q27.run (q30.run (q37.run i)))))) q40 (Rep.reidx q48 q37) :); have q72 := (Rep.reidx (@Rep.reidx _ q7 _ b.val _
        (@Rep.reidx _ q7 _ b.val _ (Rep.reidx q10 q18) q27) q30) q37 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q18.run (q27.run (q30.run (q37.run i))))) q71 q72 :);
        have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q15.val _ (fun i => Shape.prod (q5 (q8.run (q18.run (q27.run
        (q30.run (q37.run i)))))) (q9 (q18.run (q27.run (q30.run (q37.run i)))))) q40 q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q21 _ x _ (fun i => q19 (q27.run (q30.run
        (q37.run i)))) q75 (@Rep.reidx _ q21 _ x _ (@Rep.reidx _ q21 _ x _ (@Rep.reidx _ q21 _ x q19 q20 q27) q30) q37) :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (@wallet._proof_1 z q15 x) _ q76 :);
        have q78 := (@Transfer.Prog.models_push q37.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q57 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q44) (wallet x) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => SlotList.total (q19 (q27.run (q30.run (q37.run i)))).l
        ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).reader.fee w)) q66 q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q36 _ q38 q78 q39 :);
        have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds q44 (wallet x) q36) _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q44 _ (ieval (wallet x) q36) _ (fun i => SlotList.total (q19 (q27.run
        (q30.run (q37.run i)))).l ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).reader.fee (q38 i))) (@Transfer.Prog.models_empty q37.stage) q80 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _
        (Input.M._proof_1 z) _ q40 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q44 _ (Input.M z) _ (fun i => Nat.cast (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).s.M)
        (@Transfer.Prog.models_empty q37.stage) q84 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (Input.M z)) _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q44 _ ((Input.M z)⁻¹) _
        (fun i => (Nat.cast (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).s.M)⁻¹) (@Transfer.Prog.models_empty q37.stage) q86 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z q15.val) _
        (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _ q40 q74) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q44 _ q82 _ (fun i => Shape.vol (Shape.prod (q5 (q8.run (q18.run (q27.run (q30.run (q37.run i)))))) (q9 (q18.run
        (q27.run (q30.run (q37.run i))))))) (@Transfer.Prog.models_empty q37.stage) q89 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.Gbig._proof_1 z) _ q40 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q44 _
        (Input.Gbig z) _ (fun i => Nat.cast (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).s.G) q90 q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q44 _ (q82 / Input.Gbig z) _ (fun i => Shape.vol (Shape.prod
        (q5 (q8.run (q18.run (q27.run (q30.run (q37.run i)))))) (q9 (q18.run (q27.run (q30.run (q37.run i)))))) / Nat.cast (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).s.G) q87
        (Transfer.Prog.rep_read _ _ _ _ _ q88 _ q92) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q44 _ (slack q15) _ (fun i => (Nat.cast (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).s.M)⁻¹ + Shape.vol
        (Shape.prod (q5 (q8.run (q18.run (q27.run (q30.run (q37.run i)))))) (q9 (q18.run (q27.run (q30.run (q37.run i)))))) / Nat.cast (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).s.G) q81
        (Transfer.Prog.rep_read _ _ _ _ _ q83 _ q93) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q44 _ (ieval (wallet x) q36 + slack q15) _ (fun i => SlotList.total (q19 (q27.run (q30.run (q37.run i)))).l ((q2 (q4.run (q8.run
        (q18.run (q27.run (q30.run (q37.run i))))))).reader.fee (q38 i)) + ((Nat.cast (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).s.M)⁻¹ + Shape.vol (Shape.prod (q5 (q8.run (q18.run (q27.run (q30.run (q37.run i))))))
        (q9 (q18.run (q27.run (q30.run (q37.run i)))))) / Nat.cast (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).s.G)) q69 (Transfer.Prog.rep_read _ _ _ _ _ q70 _ q94) :); have q96 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q95 :); (Transfer.tr_arrow (Input.Done z q29 q36) _ _ _ q43 q96 :) :); have q99 := (Transfer.tr_all _ _ (fun w => Input.Done z q29 w → ieval (bothWallet x) w ≤ ieval (wallet x) w + slack q15) (fun i w =>
        Inv.Palette.Holds (q2 (q4.run (q8.run (q18.run (q27.run (q30.run i)))))).extra ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run i)))))).reader.table w) ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run i)))))).reader.fee w)
        (q31 i) → ((fun w => SlotList.total (Coin.batch (k (q2 (q4.run (q8.run (q18.run (q27.run (q30.run i)))))) (q19 (q27.run (q30.run i))))).l ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run i)))))).reader.fee w)) + fun w =>
        SlotList.total (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q27.run (q30.run i)))))) (q19 (q27.run (q30.run i))))).l ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run i)))))).reader.fee w)) w ≤ SlotList.total (q19 (q27.run
        (q30.run i))).l ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run i)))))).reader.fee w) + ((Nat.cast (q2 (q4.run (q8.run (q18.run (q27.run (q30.run i)))))).s.M)⁻¹ + Shape.vol (Shape.prod (q5 (q8.run (q18.run (q27.run (q30.run i)))))
        (q9 (q18.run (q27.run (q30.run i))))) / Nat.cast (q2 (q4.run (q8.run (q18.run (q27.run (q30.run i)))))).s.G)) (@Transfer.tr_std q30.stage Type Oracle.World) q98 :); (Transfer.tr_and (Input.Needs z q29) _ _ _ q35 q99 :) :);
        have q102 := (@Transfer.tr_ex q27.stage (Input.Tickets z) (fun i => Inv.Palette.Ticket (q2 (q4.run (q8.run (q18.run (q27.run i))))).toPalette) (fun t => Input.Needs z t ∧ ∀ (w : Obj.El Oracle.Worlds), Input.Done z t w → ieval
        (bothWallet x) w ≤ ieval (wallet x) w + slack q15) (fun i t => Requested (q2 (q4.run (q8.run (q18.run (q27.run i))))).book t ∧ ∀ (w : Oracle.World), Inv.Palette.Holds (q2 (q4.run (q8.run (q18.run (q27.run i))))).extra ((q2 (q4.run
        (q8.run (q18.run (q27.run i))))).reader.table w) ((q2 (q4.run (q8.run (q18.run (q27.run i))))).reader.fee w) t → ((fun w => SlotList.total (Coin.batch (k (q2 (q4.run (q8.run (q18.run (q27.run i))))) (q19 (q27.run i)))).l ((q2
        (q4.run (q8.run (q18.run (q27.run i))))).reader.fee w)) + fun w => SlotList.total (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q27.run i))))) (q19 (q27.run i)))).l ((q2 (q4.run (q8.run (q18.run
        (q27.run i))))).reader.fee w)) w ≤ SlotList.total (q19 (q27.run i)).l ((q2 (q4.run (q8.run (q18.run (q27.run i))))).reader.fee w) + ((Nat.cast (q2 (q4.run (q8.run (q18.run (q27.run i))))).s.M)⁻¹ + Shape.vol (Shape.prod (q5 (q8.run
        (q18.run (q27.run i)))) (q9 (q18.run (q27.run i)))) / Nat.cast (q2 (q4.run (q8.run (q18.run (q27.run i))))).s.G)) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q18) q27))) q101 :); have q104 := (fun (q103 : ShelfModel.Sample) => q0 _ _ _ (q28 q103) :); (Transfer.doneBase q27.stage _
        (Transfer.finish _ _ q102 q104) :) :); (Transfer.dischargeProof _ _ _ (Ready.goodPick h) _ q26 q106 :) :); (Transfer.discharge _ _ q21 _ _ q17 q108 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q109 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q111 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q113 :)
      exact Transfer.doneClose _ _ q115); clear x on_both h; intro capture capture capture x g)
  exact ⟨.trade (.split _ g false),trivial,fun _ => split_sell _ (g:=g) (earn:=false)⟩

theorem on_rebate (h : x.Ready) :
    On z fun w => x.payoutRead w ≤ x.wallet w + slack (prod a b) := by
  unfold On
  (suffices q0 : ∀ (capture : Frame) (capture_1 capture_2 : Shape capture.g) {x : Bundle (Catalog.tokens capture.C) (Shape.prod capture_1 capture_2)}, Inv.Palette.GoodFork capture.toPalette
     (fork capture x) → ∃ t, Requested capture.book t ∧ ∀ (w : Oracle.World), Inv.Palette.Holds capture.extra (capture.reader.table w) (capture.reader.fee w) t → ((1 - Inv.Scale.disc capture.s) • ((fun w => SlotList.total (Coin.batch
     (k capture x)).l (capture.reader.fee w)) + fun w => SlotList.total (Coin.batch (i capture x)).l (capture.reader.fee w)) + fun w => Db.rebate (capture.reader.table w) capture.s.B x) w ≤ (fun w => SlotList.total x.l
     (capture.reader.fee w)) w + ((Nat.cast capture.s.M)⁻¹ + Shape.vol (Shape.prod capture_1 capture_2) / Nat.cast capture.s.G) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := Input.shapes z
      let q15 : (Input.Reg z) := prod a b
      let q21 := batches q15
      let q44 := fixed ℝ
      let q46 := 1 - Input.d z
      have q47 := @instAddElArrFixed._proof_1 Oracle.Worlds ℝ Real.instAdd (q46 • bothWallet x) (rebate x)
      have q49 := @instSMulHyElArrFixed._proof_1 Oracle.Worlds ℝ ℝ instSMulOfMul q46 (bothWallet x)
      have q55 := @instAddElArrFixed._proof_1 Oracle.Worlds ℝ Real.instAdd (wallet (Stamp.batch (low x))) (wallet (Stamp.batch (high x)))
      let q65 := NSA.Arr Oracle.Worlds q44
      have q110 := fun (q76 : ShelfModel.Stage) => have q108 := (fun (q77 : ShelfModel.Sample → Frame) (q78 : Rep q76 z.f q77) => have q106 := (fun (q79 : Reidx q76) (q80 : (i : ShelfModel.Sample) → Shape (q77 (q79.run i)).g)
        (q81 : Rep q79.stage a.val q80) => have q104 := (fun (q82 : Reidx q79.stage) (q83 : (i : ShelfModel.Sample) → Shape (q77 (q79.run (q82.run i))).g) (q84 : Rep q82.stage b.val q83) => have q85 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) (fixed Frame) _ z.f _ (fun i => q77 (q79.run (q82.run i))) (@Transfer.Prog.models_empty q82.stage) (Rep.reidx (Rep.reidx q78 q79) q82) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i =>
        q80 (q82.run i)) q85 (@Rep.reidx _ q7 _ a.val q80 q81 q82) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ q83 q86 q84 :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _
        (Input.pairShape._proof_1 z a.val b.val) _ q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q15.val _ (fun i => Shape.prod (q80 (q82.run i)) (q83 i)) q85 q88 :); have q90 := (Transfer.Prog.rep_readType _
        (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q89 :); have q103 := (fun (q91 : Reidx q82.stage) (q92 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q77 (q79.run (q82.run (q91.run i)))).C) (Shape.prod (q80 (q82.run
        (q91.run i))) (q83 (q91.run i)))) (q93 : Rep q91.stage x q92) => have q94 := (Rep.reidx (Rep.reidx (Rep.reidx q78 q79) q82) q91 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q77
        (q79.run (q82.run (q91.run i)))) (@Transfer.Prog.models_empty q91.stage) q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q80 (q82.run (q91.run i))) q95 (@Rep.reidx _ q7 _ a.val _
        (@Rep.reidx _ q7 _ a.val q80 q81 q82) q91) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q83 (q91.run i)) q96 (Rep.reidx q84 q91) :); have q98 := (Transfer.Prog.models_push _ (fun ρ =>
        Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q21 _ x _ q92 q97 q93 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World)
        (@Transfer.Prog.models_empty q91.stage) (@Transfer.tr_std q91.stage Type Oracle.World) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q44 _ (fun i => ℝ) q99
        (@Transfer.tr_std q91.stage Type ℝ) :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q100 :); have q102 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w => Db.rebate
        (ρ.1.1.1.2.reader.table w) ρ.1.1.1.2.s.B ρ.2) _ Oracle.Read _ q98 q101 :); (Transfer.doneBase q91.stage _ q102 :) :); (Transfer.discharge _ _ q21 _ _ q90 q103 :) :); (Transfer.discharge _ _ q7 _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q76 _ _ z.f q77 q78 q79))) q104 :) :); (Transfer.discharge _ _ q7 _ _
        (@Transfer.Prog.rep_readType q76 _ _ _ _ (@Transfer.Prog.models_push q76 (PUnit.{1}) _ _ _ z.f _ q77 (@Transfer.Prog.models_empty q76) q78)) q106 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76 (Type 2) Frame) q108 :)
      let q129 := Input.sz z q15
      have q130 := @instAddHy._proof_1 ℝ Real.instAdd ((Input.M z)⁻¹) (q129 / Input.Gbig z)
      have q135 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q129 (Input.Gbig z)
      have q162 := fun (q1 : ShelfModel.Stage) => have q160 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q158 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
        (q6 : Rep q4.stage a.val q5) => have q156 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q8.run i))).g) (q10 : Rep q8.stage b.val q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5
        (q8.run i)) q11 (@Rep.reidx _ q7 _ a.val q5 q6 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
        (Input.pairShape._proof_1 z a.val b.val) _ q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q15.val _ (fun i => Shape.prod (q5 (q8.run i)) (q9 i)) q11 q14 :); have q17 := (Transfer.Prog.rep_readType _
        (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q16 :); have q155 := (fun (q18 : Reidx q8.stage) (q19 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q8.run (q18.run i)))).C) (Shape.prod (q5 (q8.run (q18.run i)))
        (q9 (q18.run i)))) (q20 : Rep q18.stage x q19) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q4) q8) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q18.run i))) q22 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q18) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q18.run i)) q23 (Rep.reidx q10 q18) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C)
        (Shape.prod ρ.1.2 ρ.2)) q21 _ x _ q19 q24 q20 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => Inv.Palette.GoodFork ρ.1.1.1.2.toPalette (fork ρ.1.1.1.2 ρ.2)) _ _ q25 :); have q153 := (fun (q27 : Reidx q18.stage)
        (q28 : ∀ (i : ShelfModel.Sample), Inv.Palette.GoodFork (q2 (q4.run (q8.run (q18.run (q27.run i))))).toPalette (fork (q2 (q4.run (q8.run (q18.run (q27.run i))))) (q19 (q27.run i)))) => have q148 := (fun (q29 : Obj.El
        (Input.Tickets z)) (q30 : Reidx q27.stage) (q31 : (i : ShelfModel.Sample) → Inv.Palette.Ticket (q2 (q4.run (q8.run (q18.run (q27.run (q30.run i)))))).toPalette) (q32 : Rep q30.stage q29 q31) =>
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q18.run (q27.run (q30.run i)))))) (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q18) q27) q30) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Inv.Palette.Ticket ρ.2.toPalette) (Input.Tickets z) _ q29 _ q31 q33 q32 :); have q35 := (Transfer.Prog.tr_readProp _
        (fun ρ => Requested ρ.1.2.book ρ.2) _ _ q34 :); have q56 := (Rep.reidx (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q18) q27) q30 :); have q145 := (fun (q36 : Obj.El Oracle.Worlds)
        (q37 : Reidx q30.stage) (q38 : ShelfModel.Sample → Oracle.World) (q39 : Rep q37.stage q36 q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q18.run (q27.run
        (q30.run (q37.run i))))))) (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q18) q27) q30) q37) :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ q36 _ q38 q40 q39 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Inv.Palette.Ticket ρ.1.2.toPalette) (Input.Tickets z) _ q29 _ (fun i => q31
        (q37.run i)) q41 (@Rep.reidx _ _ _ q29 q31 q32 q37) :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => Inv.Palette.Holds ρ.1.1.2.extra (ρ.1.1.2.reader.table ρ.1.2) (ρ.1.1.2.reader.fee ρ.1.2) ρ.2) _ _ q42 :);
        have q45 := (@ieval._proof_1 Oracle.Worlds q44 (payoutRead x) q36 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World)
        (@Transfer.Prog.models_empty q37.stage) (@Transfer.tr_std q37.stage Type Oracle.World) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q44 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q37.stage)
        (@Transfer.tr_std q37.stage ℝ 1) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.d._proof_1 z) _ q40 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q44 _ (Input.d z) _ (fun i => Inv.Scale.disc (q2 (q4.run (q8.run
        (q18.run (q27.run (q30.run (q37.run i))))))).s) q50 q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub 1 (Input.d z)) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q44 _ q46 _
        (fun i => 1 - Inv.Scale.disc (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).s) q48 q53 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q18.run (q27.run
        (q30.run (q37.run i)))))) q40 (Rep.reidx q56 q37) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q18.run (q27.run (q30.run (q37.run i))))) q57 (@Rep.reidx _ q7 _ b.val _
        (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val _ (Rep.reidx q10 q18) q27) q30) q37) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q21 _ x _ (fun i => q19
        (q27.run (q30.run (q37.run i)))) q58 (@Rep.reidx _ q21 _ x _ (@Rep.reidx _ q21 _ x _ (@Rep.reidx _ q21 _ x q19 q20 q27) q30) q37) :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@low._proof_1 z a b x) _ q59 :);
        have q61 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (stamps a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) (low x) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))⟩, q5 (q8.run (q18.run (q27.run (q30.run
        (q37.run i)))))⟩) (fun i => k (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i))))) q57 q60 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stamp.batch._proof_1 z a
        (low x)) _ q61 :); have q63 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
        Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) (Stamp.batch (low x)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))⟩, q5 (q8.run
        (q18.run (q27.run (q30.run (q37.run i)))))⟩) (fun i => Coin.batch (k (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i)))))) q57 q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _
        (@wallet._proof_1 z a (Stamp.batch (low x))) _ q63 :); have q66 := (@Transfer.Prog.models_push q37.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) q65 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (wallet (Stamp.batch (low x))) (fun i => ⟨PUnit.unit, Oracle.World⟩) (fun i w => SlotList.total (Coin.batch (k (q2 (q4.run (q8.run (q18.run (q27.run (q30.run
        (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i)))))).l ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).reader.fee w)) q48 q64 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _
        (fun i => q9 (q18.run (q27.run (q30.run (q37.run i))))) q40 (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val _ (Rep.reidx q10 q18) q27) q30) q37) :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _
        (@high._proof_1 z a b x) _ q59 :); have q69 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (stamps b) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
        Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) b.val) (high x) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))⟩, q9 (q18.run (q27.run
        (q30.run (q37.run i))))⟩) (fun i => Pick.i (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i))))) q67 q68 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stamp.batch._proof_1 z b
        (high x)) _ q69 :); have q71 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches b) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
        Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) b.val) (Stamp.batch (high x)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))⟩, q9 (q18.run
        (q27.run (q30.run (q37.run i))))⟩) (fun i => Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i)))))) q67 q70 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _
        (@wallet._proof_1 z b (Stamp.batch (high x))) _ q71 :); have q73 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.2 → ℝ) q65 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        ρ.2 → ℝ) q65 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (wallet (Stamp.batch (low x)))) (wallet (Stamp.batch (high x))) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, fun w =>
        SlotList.total (Coin.batch (k (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i)))))).l ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).reader.fee w)⟩) (fun i w =>
        SlotList.total (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i)))))).l ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run
        (q37.run i))))))).reader.fee w)) q66 q72 :); have q74 := (@Transfer.Prog.models_push q37.stage ((_ : (_ : PUnit.{1}) × Type) × ℝ) (fun ρ => ρ.1.2 → ℝ) q65 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℝ) q44
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q46) (bothWallet x) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, 1 - Inv.Scale.disc (q2 (q4.run (q8.run (q18.run (q27.run (q30.run
        (q37.run i))))))).s⟩) (fun i => (fun w => SlotList.total (Coin.batch (k (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i)))))).l ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run
        (q37.run i))))))).reader.fee w)) + fun w => SlotList.total (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i)))))).l ((q2 (q4.run (q8.run (q18.run (q27.run
        (q30.run (q37.run i))))))).reader.fee w)) q54 (Transfer.Prog.rep_read _ _ _ _ _ q55 _ q73) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) q65 _ (q46 • bothWallet x) _ (fun i => (1 - Inv.Scale.disc (q2 (q4.run
        (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).s) • ((fun w => SlotList.total (Coin.batch (k (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i)))))).l ((q2 (q4.run (q8.run
        (q18.run (q27.run (q30.run (q37.run i))))))).reader.fee w)) + fun w => SlotList.total (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i)))))).l ((q2 (q4.run
        (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).reader.fee w))) q48 (Transfer.Prog.rep_read _ _ _ _ _ q49 _ q74) :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q110) _ q59 :);
        have q112 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.2 → ℝ) q65 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) q65 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (q46 • bothWallet x)) (rebate x) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, (1 - Inv.Scale.disc (q2 (q4.run (q8.run (q18.run (q27.run (q30.run
        (q37.run i))))))).s) • ((fun w => SlotList.total (Coin.batch (k (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i)))))).l ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run
        (q37.run i))))))).reader.fee w)) + fun w => SlotList.total (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i)))))).l ((q2 (q4.run (q8.run (q18.run (q27.run
        (q30.run (q37.run i))))))).reader.fee w))⟩) (fun i w => Db.rebate ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).reader.table w) (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).s.B (q19 (q27.run
        (q30.run (q37.run i))))) q75 q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q44 _ (fun i => ℝ) q48 (@Transfer.tr_std q37.stage Type ℝ) :);
        have q114 := (@Transfer.Prog.models_push q37.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q65 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q44) (payoutRead x) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i => (1 - Inv.Scale.disc (q2 (q4.run (q8.run (q18.run
        (q27.run (q30.run (q37.run i))))))).s) • ((fun w => SlotList.total (Coin.batch (k (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i)))))).l ((q2 (q4.run (q8.run (q18.run (q27.run
        (q30.run (q37.run i))))))).reader.fee w)) + fun w => SlotList.total (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i)))))).l ((q2 (q4.run (q8.run (q18.run
        (q27.run (q30.run (q37.run i))))))).reader.fee w)) + fun w => Db.rebate ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).reader.table w) (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).s.B (q19
        (q27.run (q30.run (q37.run i))))) q113 (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q112) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q36 _ q38 q114 q39 :); have q116 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q44 _ (ieval (payoutRead x) q36) _ (fun i => ((1 - Inv.Scale.disc (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).s) • ((fun w => SlotList.total (Coin.batch (k (q2 (q4.run (q8.run (q18.run (q27.run
        (q30.run (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i)))))).l ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).reader.fee w)) + fun w => SlotList.total (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run
        (q27.run (q30.run (q37.run i))))))) (q19 (q27.run (q30.run (q37.run i)))))).l ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).reader.fee w)) + fun w => Db.rebate ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run
        (q37.run i))))))).reader.table w) (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).s.B (q19 (q27.run (q30.run (q37.run i))))) (q38 i)) (@Transfer.Prog.models_empty q37.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q115) :); have q117 := (@instAddHy._proof_1 ℝ Real.instAdd (ieval (wallet x) q36) (slack q15) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5
        (q8.run (q18.run (q27.run (q30.run (q37.run i)))))) q40 (Rep.reidx q56 q37) :); have q119 := (Rep.reidx (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val _ (Rep.reidx q10 q18) q27) q30) q37 :);
        have q120 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q18.run (q27.run (q30.run (q37.run i))))) q118 q119 :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _
        (Input.pairShape._proof_1 z a.val b.val) _ q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q15.val _ (fun i => Shape.prod (q5 (q8.run (q18.run (q27.run (q30.run (q37.run i)))))) (q9 (q18.run (q27.run
        (q30.run (q37.run i)))))) q40 q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q21 _ x _ (fun i => q19 (q27.run (q30.run (q37.run i)))) q122 (@Rep.reidx _ q21 _ x _
        (@Rep.reidx _ q21 _ x _ (@Rep.reidx _ q21 _ x q19 q20 q27) q30) q37) :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (@wallet._proof_1 z q15 x) _ q123 :); have q125 := (@Transfer.Prog.models_push q37.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q65 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q44) (wallet x) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => SlotList.total (q19 (q27.run (q30.run (q37.run i)))).l ((q2 (q4.run (q8.run (q18.run (q27.run
        (q30.run (q37.run i))))))).reader.fee w)) q113 q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q36 _ q38 q125 q39 :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 Oracle.Worlds q44 (wallet x) q36) _ q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q44 _ (ieval (wallet x) q36) _ (fun i => SlotList.total (q19 (q27.run (q30.run (q37.run i)))).l ((q2 (q4.run
        (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).reader.fee (q38 i))) (@Transfer.Prog.models_empty q37.stage) q127 :); have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.M._proof_1 z) _ q40 :);
        have q132 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q44 _ (Input.M z) _ (fun i => Nat.cast (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).s.M) (@Transfer.Prog.models_empty q37.stage) q131 :);
        have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (Input.M z)) _ q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q44 _ ((Input.M z)⁻¹) _ (fun i => (Nat.cast (q2 (q4.run (q8.run
        (q18.run (q27.run (q30.run (q37.run i))))))).s.M)⁻¹) (@Transfer.Prog.models_empty q37.stage) q133 :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z q15.val) _
        (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _ q40 q121) :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q44 _ q129 _ (fun i => Shape.vol (Shape.prod (q5 (q8.run (q18.run (q27.run (q30.run (q37.run i)))))) (q9 (q18.run
        (q27.run (q30.run (q37.run i))))))) (@Transfer.Prog.models_empty q37.stage) q136 :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.Gbig._proof_1 z) _ q40 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q44 _
        (Input.Gbig z) _ (fun i => Nat.cast (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).s.G) q137 q138 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q44 _ (q129 / Input.Gbig z) _ (fun i => Shape.vol
        (Shape.prod (q5 (q8.run (q18.run (q27.run (q30.run (q37.run i)))))) (q9 (q18.run (q27.run (q30.run (q37.run i)))))) / Nat.cast (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).s.G) q134
        (Transfer.Prog.rep_read _ _ _ _ _ q135 _ q139) :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q44 _ (slack q15) _ (fun i => (Nat.cast (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).s.M)⁻¹ + Shape.vol
        (Shape.prod (q5 (q8.run (q18.run (q27.run (q30.run (q37.run i)))))) (q9 (q18.run (q27.run (q30.run (q37.run i)))))) / Nat.cast (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).s.G) q128
        (Transfer.Prog.rep_read _ _ _ _ _ q130 _ q140) :); have q142 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q44 _ (ieval (wallet x) q36 + slack q15) _ (fun i => SlotList.total (q19 (q27.run (q30.run (q37.run i)))).l ((q2 (q4.run
        (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).reader.fee (q38 i)) + ((Nat.cast (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).s.M)⁻¹ + Shape.vol (Shape.prod (q5 (q8.run (q18.run (q27.run (q30.run
        (q37.run i)))))) (q9 (q18.run (q27.run (q30.run (q37.run i)))))) / Nat.cast (q2 (q4.run (q8.run (q18.run (q27.run (q30.run (q37.run i))))))).s.G)) q116 (Transfer.Prog.rep_read _ _ _ _ _ q117 _ q141) :);
        have q143 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q142 :); (Transfer.tr_arrow (Input.Done z q29 q36) _ _ _ q43 q143 :) :); have q146 := (@Transfer.tr_all q30.stage Oracle.Worlds (fun i => Oracle.World) (fun w =>
        Input.Done z q29 w → ieval (payoutRead x) w ≤ ieval (wallet x) w + slack q15) (fun i w => Inv.Palette.Holds (q2 (q4.run (q8.run (q18.run (q27.run (q30.run i)))))).extra ((q2 (q4.run (q8.run (q18.run (q27.run
        (q30.run i)))))).reader.table w) ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run i)))))).reader.fee w) (q31 i) → ((1 - Inv.Scale.disc (q2 (q4.run (q8.run (q18.run (q27.run (q30.run i)))))).s) • ((fun w => SlotList.total (Coin.batch
        (k (q2 (q4.run (q8.run (q18.run (q27.run (q30.run i)))))) (q19 (q27.run (q30.run i))))).l ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run i)))))).reader.fee w)) + fun w => SlotList.total (Coin.batch (Pick.i (q2 (q4.run (q8.run
        (q18.run (q27.run (q30.run i)))))) (q19 (q27.run (q30.run i))))).l ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run i)))))).reader.fee w)) + fun w => Db.rebate ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run i)))))).reader.table w)
        (q2 (q4.run (q8.run (q18.run (q27.run (q30.run i)))))).s.B (q19 (q27.run (q30.run i)))) w ≤ SlotList.total (q19 (q27.run (q30.run i))).l ((q2 (q4.run (q8.run (q18.run (q27.run (q30.run i)))))).reader.fee w) + ((Nat.cast (q2 (q4.run
        (q8.run (q18.run (q27.run (q30.run i)))))).s.M)⁻¹ + Shape.vol (Shape.prod (q5 (q8.run (q18.run (q27.run (q30.run i))))) (q9 (q18.run (q27.run (q30.run i))))) / Nat.cast (q2 (q4.run (q8.run (q18.run (q27.run (q30.run i)))))).s.G))
        (@Transfer.tr_std q30.stage Type Oracle.World) q145 :); (Transfer.tr_and (Input.Needs z q29) _ _ _ q35 q146 :) :); have q149 := (@Transfer.tr_ex q27.stage (Input.Tickets z) (fun i => Inv.Palette.Ticket (q2 (q4.run (q8.run (q18.run
        (q27.run i))))).toPalette) (fun t => Input.Needs z t ∧ ∀ (w : Obj.El Oracle.Worlds), Input.Done z t w → ieval (payoutRead x) w ≤ ieval (wallet x) w + slack q15) (fun i t => Requested (q2 (q4.run (q8.run (q18.run
        (q27.run i))))).book t ∧ ∀ (w : Oracle.World), Inv.Palette.Holds (q2 (q4.run (q8.run (q18.run (q27.run i))))).extra ((q2 (q4.run (q8.run (q18.run (q27.run i))))).reader.table w) ((q2 (q4.run (q8.run (q18.run
        (q27.run i))))).reader.fee w) t → ((1 - Inv.Scale.disc (q2 (q4.run (q8.run (q18.run (q27.run i))))).s) • ((fun w => SlotList.total (Coin.batch (k (q2 (q4.run (q8.run (q18.run (q27.run i))))) (q19 (q27.run i)))).l ((q2 (q4.run
        (q8.run (q18.run (q27.run i))))).reader.fee w)) + fun w => SlotList.total (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q27.run i))))) (q19 (q27.run i)))).l ((q2 (q4.run (q8.run (q18.run (q27.run i))))).reader.fee w)) + fun w =>
        Db.rebate ((q2 (q4.run (q8.run (q18.run (q27.run i))))).reader.table w) (q2 (q4.run (q8.run (q18.run (q27.run i))))).s.B (q19 (q27.run i))) w ≤ SlotList.total (q19 (q27.run i)).l ((q2 (q4.run (q8.run (q18.run
        (q27.run i))))).reader.fee w) + ((Nat.cast (q2 (q4.run (q8.run (q18.run (q27.run i))))).s.M)⁻¹ + Shape.vol (Shape.prod (q5 (q8.run (q18.run (q27.run i)))) (q9 (q18.run (q27.run i)))) / Nat.cast (q2 (q4.run (q8.run (q18.run
        (q27.run i))))).s.G)) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q8) q18) q27))) q148 :); have q151 := (fun (q150 : ShelfModel.Sample) => q0 _ _ _ (q28 q150) :); (Transfer.doneBase q27.stage _ (Transfer.finish _ _ q149 q151) :) :); (Transfer.dischargeProof _ _ _
        (Ready.goodPick h) _ q26 q153 :) :); (Transfer.discharge _ _ q21 _ _ q17 q155 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q156 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
        (@Transfer.Prog.models_empty q1) q3)) q158 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q160 :)
      exact Transfer.doneClose _ _ q162); clear x on_rebate h; intro capture capture capture x g)
  exact ⟨.trade (.split _ g true),trivial,fun _ => split_sell _ (g:=g) (earn:=true)⟩

variable {y : Batch a}

theorem chart_reads (h : y.Ready) (f : z.sig.Arr a b) :
    Reads z Oracle.master (y.chart f).bothWallet
      (ht ((y.zone h).ker f) + ht ((y.zone h).image f)) := by
  rw [← zone_sortK, ← zone_sortI]
  exact (ht_reads ..).add (ht_reads ..)

/-- Height pays for kernel and image. -/
theorem chart_grade (h : y.Ready) (f : z.sig.Arr a b) :
    ht ((y.zone h).ker f) + ht ((y.zone h).image f) ≤ ht (y.zone h) := by
  have on := on_both (h.chart f)
  rw [wallet_chart] at on
  exact reads_slack (chart_reads ..) (ht_reads y h) on _ (fun _ u => u)

/-- Also pay rebate if charging `1+disc` times height. -/
theorem chart_bonus (h : y.Ready) (f : z.sig.Arr a b) {r}
    (hr : Reads z Oracle.master (y.chart f).rebate r) :
    ht ((y.zone h).ker f) + ht ((y.zone h).image f) + r ≤ (1+disc z) * ht (y.zone h) := by
  have on := on_rebate (h.chart f)
  rw [wallet_chart] at on
  have pay := reads_slack (((chart_reads h f).mul (show z.G.Mod (1-z.d) by (set_option backward.isDefEq.respectTransparency false in
                                                                            let q2 := 1 - Input.d z
                                                                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                            let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                            let q6 := Tropic.Step.one q5
                                                                            have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                                            let q9 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h =>
                                                                                                              Input.l z) fun h => (Input.l z)⁻¹)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Input.J z) fun h => Input.d z) (Tropic.fork q5 6
                                                                              (fun h => Tropic.Op.sub q5 (Input.d z) (Input.l z)⁻¹) fun h => Tropic.Op.sub q5 (Input.J z) (Input.l z))) }
                                                                            have q10 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q9 0 q6 13 rfl rfl)
                                                                            have q11 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v z.G) _ q10) 2
                                                                            have q12 := Tropic.spot_intro q5 q9 3 ((Input.l z)⁻¹) 13 rfl rfl
                                                                            let q15 := Tropic.Step.two q5
                                                                            have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 q2 _ (Tropic.spot_intro q5 q9 1 q2 13 rfl rfl) _ _
                                                                              (@Tropic.spot_intro q5 q9 5 _ 13 rfl rfl) q6 _ (Tropic.spot_intro q5 q9 0 q6 13 rfl rfl) (@Tropic.Op.subRow q5 q6 _))) _ (@Tropic.Lin.rzNeg q5 q9 _
                                                                              (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 6 _ 13 rfl rfl) _ _ q12 _ _ (@Tropic.spot_intro q5 q9 5 _ 13 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                                                                            have q22 := Tropic.spot_intro q5 q9 6 (Tropic.Op.sub q5 (Input.d z) (Input.l z)⁻¹) 13 rfl rfl
                                                                            have q23 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Input.d z) (Input.l z)⁻¹)) (Tropic.Op.eqSub q5 (Input.d z) ((Input.l z)⁻¹)) (Input.d_eq z)
                                                                            have q27 := Tropic.Step.inv_good q5 (Input.l z) ((Input.l z)⁻¹) rfl false false
                                                                            have q32 := Tropic.Mag.strong _ _ (Scale.v z.G) _ _ _ (Tropic.spot_intro q5 q9 0 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q9 4 (Input.J z) 13 rfl rfl) (@Iff.mp _ _
                                                                              (@Iff.refl _) (@And.left _ _ (@Input.j_size z))) q8
                                                                            have q36 := Tropic.spot_intro q5 q9 7 (Tropic.Op.sub q5 (Input.J z) (Input.l z)) 13 rfl rfl
                                                                            have q37 := And.left (@And.right _ _ (@And.right _ _ (@Input.j_size z)))
                                                                            have q38 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Input.J z) (Input.l z))) (Tropic.Op.leSub q5 (Input.J z) (Input.l z)) q37
                                                                            have q39 := Tropic.Lin.ofGood _ _ _ (Input.J z) _ _ _ q36 q38
                                                                            have q44 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                            have q45 := @Iff.mp _ (¬Tropic.Cmp q5 q15 (Input.J z) q6) (Iff.refl (¬Grow 2 (Input.J z) 1)) (@And.left _ _ (@Input.j_size z))
                                                                            have q46 := fun (q42 : Tropic.Good q5 true true (Input.J z)) => have q43 := (Tropic.Step.sign_zero q5 (Input.J z) (@And.left _ _ (@And.right _ _
                                                                              (@Input.j_size z))) q42 :); (Tropic.Step.cmp_z _ _ _ _ q45 q43 :)
                                                                            have q48 := fun (q34 : ¬Tropic.Promo q5 true (Input.J z) (Input.l z)) => have q35 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q9 2
                                                                              (Input.l z) 13 rfl rfl) q34 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q35 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 13 7))) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q9 _ _ _ (@Tropic.Lin.radd q5 q9 _ _
                                                                              (@Tropic.spot_intro q5 q9 7 _ 13 rfl rfl) _ _ (Tropic.spot_intro q5 q9 2 (Input.l z) 13 rfl rfl) _ _ (Tropic.spot_intro q5 q9 4 (Input.J z) 13 rfl rfl)
                                                                              (@Tropic.Op.subRow q5 _ _))) _ q40 :); (Tropic.Lin.finish q5 q9 true (Input.J z) true (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro q5 q9 4
                                                                                                                        (Input.J z) 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7))
                                                                                                                        (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus
                                                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))) q41 0
                                                                                                                        (@Tropic.checked q5 q9 _ 13 rfl rfl) q46 :)
                                                                            have q49 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48)
                                                                            have q50 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q5 q9 4 (Input.J z) 13 rfl rfl) _ _ (Tropic.spot_intro q5 q9 2 (Input.l z) 13 rfl rfl) q49
                                                                              (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Mag.twoMark q5 (Scale.v z.G))
                                                                            have q53 := Tropic.checked q5 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 0)) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
                                                                              (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                              (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))))) 13 rfl rfl
                                                                            have q55 := fun (q1 : ¬Scale.Mod z.G q2) => have q19 := (fun (q17 : Tropic.Cmp q5 q15 q2 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 q9 _ _ q6 _
                                                                              (Tropic.spot_intro q5 q9 0 q6 13 rfl rfl) q2 _ (Tropic.spot_intro q5 q9 1 q2 13 rfl rfl) q1 q8 _ (@Tropic.Mag.weak q5 q9 _ q15 q2 _
                                                                              (Tropic.spot_intro q5 q9 1 q2 13 rfl rfl) q6 _ (Tropic.spot_intro q5 q9 0 q6 13 rfl rfl) q17 (@Tropic.Step.cmp_z q5 _ q2 q6 q1) (@Tropic.Mag.twoMark q5 _))
                                                                              (@Tropic.checked q5 q9 _ 13 rfl rfl)) :); have q20 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q9 0 q6 13 rfl rfl) q19 :);
                                                                              have q21 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q20 :); have q26 := (fun
                                                                              (q14 : ¬Tropic.Cmp q5 q15 q2 (Input.l z)⁻¹) => have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 3))
                                                                              (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q14) (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q22 q23) :);
                                                                              (Tropic.Lin.finish q5 q9 false q2 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q5 q9 1 q2 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3)))
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3))
                                                                              (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q24) 0 (@Tropic.checked q5 q9 _ 13 rfl rfl) (Tropic.Step.cmp_z q5
                                                                              (Scale.v z.G) q2 q6 q1) :) :); have q29 := (fun (q13 : Tropic.Good q5 false false (Input.l z)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26)
                                                                              (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q6 q1) (Iff.mpr q27 q13) :); have q30 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q9 2
                                                                              (Input.l z) 13 rfl rfl) _ _ q12 rfl q29 :); have q31 := (Tropic.Mag.ofUnit _ _ (Scale.v z.G) _ (Tropic.Mag.negUnit _ _ _ q30) :);
                                                                              have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q9 1 q2 13 rfl rfl) _ _ q12 (Classical.byContradiction q26) (Tropic.Step.cmp_z q5
                                                                              (Scale.v z.G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v z.G)) :); have q51 := (Tropic.Mag.plus _ _ _ _ q32 _ (Tropic.Mag.plus _ _ _ _ q33 _ q50) :);
                                                                              have q52 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q11 _ q31) _ q51 :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                              (Tropic.spot_intro q5 q9 0 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q9 1 q2 13 rfl rfl) q1 q8 _ q52 q53 :); (Tropic.Mag.finish _ _ q54 :)
                                                                            exact Classical.byContradiction q55))).add hr)
    (ht_reads y h) on _ (fun _ u => u)
  rw [show z.G.res (1-z.d) = 1-disc z from by
    unfold disc; rw [Scale.res_sub z.G.mod_one (by (set_option backward.isDefEq.respectTransparency false in
                                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                    let q5 := Tropic.Step.one q4
                                                    have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                    let q8 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Input.d z) fun h => Input.l z)) (Tropic.fork q4 4
                                                      (Tropic.fork q4 3 (fun h => (Input.l z)⁻¹) fun h => Input.J z) (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 (Input.d z) (Input.l z)⁻¹) fun h => Tropic.Op.sub q4 (Input.J z)
                                                      (Input.l z))) }
                                                    have q9 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q8 0 q5 13 rfl rfl)
                                                    have q10 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v z.G) _ q9) 2
                                                    have q11 := Tropic.spot_intro q4 q8 3 ((Input.l z)⁻¹) 13 rfl rfl
                                                    let q14 := Tropic.Step.two q4
                                                    have q15 := Tropic.Lin.ofZero _ _ false (Input.d z) _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 5 _ 13 rfl rfl) _ _ q11 _ _
                                                      (Tropic.spot_intro q4 q8 1 (Input.d z) 13 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                                    have q16 := Tropic.spot_intro q4 q8 5 (Tropic.Op.sub q4 (Input.d z) (Input.l z)⁻¹) 13 rfl rfl
                                                    have q17 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Input.d z) (Input.l z)⁻¹)) (Tropic.Op.eqSub q4 (Input.d z) ((Input.l z)⁻¹)) (Input.d_eq z)
                                                    have q18 := Tropic.Lin.ofGood _ _ _ (Input.d z) _ _ _ q16 q17
                                                    have q23 := Tropic.Step.inv_good q4 (Input.l z) ((Input.l z)⁻¹) rfl false false
                                                    have q28 := Tropic.Mag.strong _ _ (Scale.v z.G) _ _ _ (Tropic.spot_intro q4 q8 0 q5 13 rfl rfl) _ _ (Tropic.spot_intro q4 q8 4 (Input.J z) 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                      (@And.left _ _ (@Input.j_size z))) q7
                                                    have q32 := Tropic.spot_intro q4 q8 6 (Tropic.Op.sub q4 (Input.J z) (Input.l z)) 13 rfl rfl
                                                    have q33 := And.left (@And.right _ _ (@And.right _ _ (@Input.j_size z)))
                                                    have q34 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Input.J z) (Input.l z))) (Tropic.Op.leSub q4 (Input.J z) (Input.l z)) q33
                                                    have q35 := Tropic.Lin.ofGood _ _ _ (Input.J z) _ _ _ q32 q34
                                                    have q40 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                    have q41 := @Iff.mp _ (¬Tropic.Cmp q4 q14 (Input.J z) q5) (Iff.refl (¬Grow 2 (Input.J z) 1)) (@And.left _ _ (@Input.j_size z))
                                                    have q42 := fun (q38 : Tropic.Good q4 true true (Input.J z)) => have q39 := (Tropic.Step.sign_zero q4 (Input.J z) (@And.left _ _ (@And.right _ _ (@Input.j_size z))) q38 :);
                                                      (Tropic.Step.cmp_z _ _ _ _ q41 q39 :)
                                                    have q44 := fun (q30 : ¬Tropic.Promo q4 true (Input.J z) (Input.l z)) => have q31 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q8 2 (Input.l z) 13 rfl rfl) q30 :);
                                                      have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q35 :);
                                                      have q37 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q8 _ _ _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 6 _ 13 rfl rfl) _ _ (Tropic.spot_intro q4 q8 2
                                                      (Input.l z) 13 rfl rfl) _ _ (Tropic.spot_intro q4 q8 4 (Input.J z) 13 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ q36 :);
                                                      (Tropic.Lin.finish q4 q8 true (Input.J z) true (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro q4 q8 4 (Input.J z) 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) q37 0 (@Tropic.checked q4 q8 _ 13 rfl rfl) q42 :)
                                                    have q45 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q44)
                                                    have q46 := Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q4 q8 4 (Input.J z) 13 rfl rfl) _ _ (Tropic.spot_intro q4 q8 2 (Input.l z) 13 rfl rfl) q45 (Tropic.Step.cmp_z _ _ _ _ q41)
                                                      (Tropic.Mag.twoMark q4 (Scale.v z.G))
                                                    have q49 := Tropic.checked q4 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 0)) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3)))))
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                      (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 13 4)))))))) 13 rfl rfl
                                                    have q51 := fun (q1 : ¬Scale.Mod z.G (Input.d z)) => have q20 := (Tropic.Step.cmp_z q4 (Scale.v z.G) (Input.d z) q5 q1 :); have q22 := (fun (q13 : ¬Tropic.Cmp q4 q14 (Input.d z)
                                                      (Input.l z)⁻¹) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q13) (Tropic.Pack.spot (Nat.pow 13 5)) q18 :);
                                                      (Tropic.Lin.finish q4 q8 false (Input.d z) false (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q4 q8 1 (Input.d z) 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q19) 0 (@Tropic.checked q4 q8 _ 13 rfl rfl) q20 :) :); have q25 := (fun
                                                      (q12 : Tropic.Good q4 false false (Input.l z)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) q20 (Iff.mpr q23 q12) :); have q26 := (Tropic.Mag.ofInv _ _ _ _
                                                      (Tropic.spot_intro q4 q8 2 (Input.l z) 13 rfl rfl) _ _ q11 rfl q25 :); have q27 := (Tropic.Mag.ofUnit _ _ (Scale.v z.G) _ (Tropic.Mag.negUnit _ _ _ q26) :);
                                                      have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q8 1 (Input.d z) 13 rfl rfl) _ _ q11 (Classical.byContradiction q22) q20 (Tropic.Mag.twoMark q4 (Scale.v z.G)) :);
                                                      have q47 := (Tropic.Mag.plus _ _ _ _ q28 _ (Tropic.Mag.plus _ _ _ _ q29 _ q46) :); have q48 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q10 _ q27) _ q47 :);
                                                      have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q8 0 q5 13 rfl rfl) _ _ (Tropic.spot_intro q4 q8 1 (Input.d z) 13 rfl rfl) q1 q7 _ q48 q49 :);
                                                      (Tropic.Mag.finish _ _ q50 :)
                                                    exact Classical.byContradiction q51)),Scale.res_one]] at pay
  linarith [mul_le_mul_of_nonneg_left (chart_grade h f) disc_nonneg]

end Batch

theorem ht_weight : HX.IsWeight (@ht z) where
  isLegal := legal_ht
  nonneg U := Batch.amount_nn _ (emblem_ready U)
  grade U f := by obtain ⟨x,h,rfl⟩ := rep U; exact Batch.chart_grade h f
  prod_le _ _ := (ht_prod ..).le
