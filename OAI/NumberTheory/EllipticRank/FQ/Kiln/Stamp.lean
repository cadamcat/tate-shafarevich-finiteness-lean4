-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Edge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

abbrev Coin (F : Frame) (a : Shape F.g) :=
  Σ t : F.C.Tok, t.shape.Iso a

namespace Coin

variable {F : Frame} {a : Shape F.g}

abbrev batch (s : Coin F a) : Bundle F.C.tokens a :=
  (Bundle.single F.C.tokens s.1).turn s.2

@[simp] theorem total (s : Coin F a) (g : F.C.Tok → ℝ) :
    s.batch.l.total g = g s.1 :=
  Fintype.sum_unique (fun _ : Unit => g s.1)

@[simp] theorem depth (s : Coin F a) :
    dmax F s.batch.l = s.1.depth := by
  apply eq_of_forall_ge_iff; intro d
  rw [dmax_le]
  exact ⟨fun h => h.2 (),fun h => ⟨(Nat.cast_nonneg _).trans h,fun _ => h⟩⟩

variable (F) (a) (h : a.vol ≤ F.s.M)

def pad : Coin F a :=
  ⟨.seed (F.zero a h).choose, (F.zero a h).choose_spec.1.some⟩

@[simp] theorem depth_pad : (pad F a h).1.depth = 0 := rfl

theorem fits_pad : (pad F a h).1.Fits F.s.M := F.vol_le _

theorem rate_pad (w) :
    |(F.reader.table w).rkey (pad F a h).1| ≤ (F.s.M : ℝ)⁻¹ := by
  have p := (F.reader.blanket w).fresh (.key (F.zero a h).choose)
  rw [(F.zero a h).choose_spec.2.1,sub_zero] at p
  exact p

theorem fee_pad (w) :
    F.reader.fee w (pad F a h).1 = 0 :=
  le_antisymm ((F.reader.cap w).offer (F.zero a h).choose |>.trans_eq
    (F.zero a h).choose_spec.2.2) ((F.reader.cap w).nn _)

end Coin

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

def stamps (a : z.sig.Wire) : Obj.{0} :=
  Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Coin (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1))

/-- One token with wiring isomorphism. -/
abbrev Stamp (a : z.sig.Wire) : Type := stamps a

namespace Stamp
variable (s : Stamp a)

def batch : Batch a := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Coin (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C)
  (delta% (delta% ρ.1).2)) (fun ρ => Coin.batch (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Coin (delta% (delta% ρ.1).2) (delta% ρ.2)) (stamps a) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) s) (batches a) (by
                           (set_option backward.isDefEq.respectTransparency false in
                            have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q19 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
                              (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                              have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ q8 :); have q18 := (fun
                              (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Coin (q2 (q4.run (q10.run i))) (q5 (q10.run i))) (q12 : Rep q10.stage s q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                              (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
                              (Input.shapes z) _ a.val _ (fun i => q5 (q10.run i)) q13 (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Coin ρ.1.2 ρ.2) (stamps a) _ s _ q11 q14 q12 :);
                              have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q14 :); have q17 := (@Transfer.Prog.fits q10.stage
                              ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Coin ρ.1.2 ρ.2) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ => Coin.batch ρ.2) (Transfer.Prog.push
                              ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (stamps a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                              Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) s) (batches a) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, q5 (q10.run i)⟩, q11 i⟩) q15 q16 :); (Transfer.doneBase q10.stage _ q17 :) :);
                              (Transfer.discharge _ _ (stamps a) _ _ q9 q18 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                              (@Transfer.Prog.models_empty q1) q3)) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q21 :)
                            exact Transfer.doneClose _ _ q23))
def depth := s.batch.depth
def Fits := s.batch.Fits
abbrev Ready := s.batch.Ready

@[simp] theorem count : s.batch.count = 1 := by
  (suffices q0 : ∀ (capture : Frame), ∀ (x5 : Shape capture.g), ∀ (x6 : Coin capture x5), @Eq ℝ (Nat.cast (SlotList.size (Coin.batch x6).l)) 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q35 := fun (q13 : ShelfModel.Stage) => have q33 := (fun (q14 : ShelfModel.Sample → Frame) (q15 : Rep q13 z.f q14) => have q31 := (fun (q16 : Reidx q13) (q17 : (i : ShelfModel.Sample) → Shape (q14 (q16.run i)).g)
        (q18 : Rep q16.stage a.val q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q14 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q15 q16) :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q17 q19 q18 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ q20 :); have q30 := (fun (q22 : Reidx q16.stage)
        (q23 : (i : ShelfModel.Sample) → Coin (q14 (q16.run (q22.run i))) (q17 (q22.run i))) (q24 : Rep q22.stage s q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q14 (q16.run (q22.run i)))
        (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q15 q16) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q17 (q22.run i)) q25
        (@Rep.reidx _ _ _ a.val q17 q18 q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Coin ρ.1.2 ρ.2) (stamps a) _ s _ q23 q26 q24 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q26 :); have q29 := (@Transfer.Prog.fits q22.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Coin ρ.1.2 ρ.2) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ => Coin.batch ρ.2)
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (stamps a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) s) (batches a) (fun i => ⟨⟨⟨PUnit.unit, q14 (q16.run (q22.run i))⟩, q17 (q22.run i)⟩, q23 i⟩) q27 q28 :); (Transfer.doneBase q22.stage _ q29 :) :); (Transfer.discharge _ _
        (stamps a) _ _ q21 q30 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q13 _ _ _ _ (@Transfer.Prog.models_push q13 (PUnit.{1}) _ _ _ z.f _ q14 (@Transfer.Prog.models_empty q13) q15)) q31 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 (Type 2) Frame) q33 :)
      have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q48 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
        (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ q8 :); have q47 := (fun (q10 : Reidx q4.stage)
        (q11 : (i : ShelfModel.Sample) → Coin (q2 (q4.run (q10.run i))) (q5 (q10.run i))) (q12 : Rep q10.stage s q11) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i)))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run i)) q36
        (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Coin ρ.1.2 ρ.2) (stamps a) _ s _ q11 q37 q12 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ q38 :);
        have q40 := (@Transfer.Prog.models_push q10.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g)
        (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) (batch s) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, q5 (q10.run i)⟩) (fun i => Coin.batch (q11 i)) q37 q39 :);
        have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@Batch.count._proof_1 z a (batch s)) _ q40 :); have q42 := (Transfer.tr_eq _ _ (Batch.count (batch s)) _ _ _ q41 (@Transfer.tr_std q10.stage ℝ 1) :); have q45 := (fun
        (q43 : ShelfModel.Sample) => q0 (q2 (q4.run (q10.run q43))) (q5 (q10.run q43)) (q11 q43) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q42 q45) :) :); (Transfer.discharge _ _ (stamps a) _ _ q9 q47 :) :);
        (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q48 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q50 :)
      exact Transfer.doneClose _ _ q52); clear s count; intro capture capture s); simp only [Coin.batch,_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi]; norm_num

theorem depth_nn : 0 ≤ s.depth := s.batch.depth_nn

theorem ready (f : s.Fits) (d : s.depth ≼ z.A) : s.Ready :=
  s.batch.ready (by rw [count]; (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                 let q4 := Tropic.Step.one q3
                                 let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                                 have q7 := fun (q1 : ¬Scale.Mod z.G 1) => have q6 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 (Tropic.Step.cmp_z q3
                                   (Scale.v z.G) q4 q4 q1) _ (Tropic.Mag.zero q3 q5 (Scale.v z.G)) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q6 :)
                                 exact Classical.byContradiction q7)) d f

set_option maxHeartbeats 4000000 in
/-- Depth-zero presentation of bottom. -/
def pad (a : z.sig.Wire) : Stamp a :=
  Transfer.Prog.read { ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g // Shape.vol (delta% ρ.2) ≤ Nat.cast (delta% (delta% ρ.1).2).s.M } (fun
    (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g // Shape.vol (delta% ρ.2) ≤ Nat.cast (delta% (delta% ρ.1).2).s.M }) => Coin (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (fun
    (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g // Shape.vol (delta% ρ.2) ≤ Nat.cast (delta% (delta% ρ.1).2).s.M }) => Coin.pad (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
         Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M) hpb0))) : ∀ (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g // Shape.vol (delta% ρ.2) ≤ Nat.cast (delta% (delta% ρ.1).2).s.M }), Shape.vol (delta% (delta% ρ.1).2) ≤ Nat.cast (delta% (delta% (delta% ρ.1).1).2).s.M) ρ)) (Transfer.Prog.assumeProof ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) => Shape.vol (delta% ρ.2) ≤ Nat.cast (delta% (delta% ρ.1).2).s.M) (Input.sz z a ≤ Input.M z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun (ρ : (_ : PUnit.{1}) × Frame) => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
       let q4 := Input.Gbig z
       let q5 := Tropic.Step.one q3
       have q6 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v z.G) q4 q5) (@Iff.refl _) (And.left (@And.right _ _ (@Input.g_size z)))
       have q9 := fun (q7 : Tropic.Good q3 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
       have q11 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => Input.sz z a)) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Input.sz z a) (Input.M z))
         (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) 3 (Tropic.Op.sub q3 (Input.sz z a) (Input.M z)) 11 rfl rfl
       have q12 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => Input.sz z a)) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Input.sz z a) (Input.M z))
         (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) 4 (Input.M z) 11 rfl rfl
       have q13 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => Input.sz z a)) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Input.sz z a) (Input.M z))
         (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) 2 (Input.sz z a) 11 rfl rfl
       have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (Tropic.Op.subRow q3 (Input.sz z a) (Input.M z))
       have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 5 _ 11 rfl rfl) _ _ q12 _ _ (@Tropic.spot_intro q3 _ 1 q4 11 rfl rfl) (Tropic.Op.subRow q3 q4 (Input.M z))
       have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
       have q22 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 q4 (Input.M z))) (Tropic.Op.leSub q3 q4 (Input.M z)) (And.right (@And.right _ _ (@Input.g_size z)))
       have q23 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => Input.sz z a)) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Input.sz z a) (Input.M z))
         (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) 5 (Tropic.Op.sub q3 q4 (Input.M z)) 11 rfl rfl
       have q27 := fun (q25 : Tropic.Good q3 true true q4) => have q26 := (Tropic.Step.sign_zero q3 q4 (@And.left _ _ (@Input.g_size z)) q25 :); (Tropic.Step.cmp_z _ _ _ _ q6 q26 :)
       have q31 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => Input.sz z a)) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Input.sz z a) (Input.M z))
         (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) 0 q5 11 rfl rfl
       have q34 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => Input.sz z a)) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Input.sz z a) (Input.M z))
         (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) 1 q4 11 rfl rfl
       have q35 := Tropic.checked q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => Input.sz z a)) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Input.sz z a) (Input.M z))
         (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
       have q37 := fun (q1 : ¬Input.sz z a ≤ Input.M z) => have q20 := (fun (q18 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (Input.sz z a) (Input.M z))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _)
         (@Tropic.Step.sign_cover q3 _ q18)) :); have q21 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q11 (Classical.byContradiction q20) :); have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 3)) q21 (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q23 q22) :); have q29 := (fun (q10 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q4 (Input.sz z a)) => have q17 := (Tropic.Lin.plus q3
         ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => Input.sz z a)) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Input.sz z a) (Input.M z)) (Tropic.fork q3 4 (fun h =>
         Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) true q4 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))
         (Tropic.Lin.ofZero _ _ true q4 _ q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q10) :); (Tropic.Lin.finish q3
         ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => Input.sz z a)) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Input.sz z a) (Input.M z)) (Tropic.fork q3 4 (fun h =>
         Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q3 _ 1 q4 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
         (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q24) 0 (@Tropic.checked q3 _ _ 11 rfl rfl) q27 :) :); have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q6) :);
         have q32 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q31 (And.right (Input.sz_mod z a)) q30 (Tropic.Mag.rootMark q3 (Scale.v z.G)) :); have q33 := (Tropic.Mag.plus _ _ _ _ q32 _ (@Tropic.Mag.weak q3 _ _ _ q4 _
         (@Tropic.spot_intro q3 _ 1 q4 11 rfl rfl) _ _ q13 (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q6) (@Tropic.Mag.twoMark q3 _)) :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q34 q6 q9 _ q33 q35 :);
         (Tropic.Mag.finish _ _ q36 :)
       exact Classical.byContradiction q37))) (stamps a) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q9 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
       let q10 := Input.Gbig z
       let q11 := Tropic.Step.one q9
       have q12 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v z.G) q10 q11) (@Iff.refl _) (And.left (@And.right _ _ (@Input.g_size z)))
       have q15 := fun (q13 : Tropic.Good q9 false false q11) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q13)
       have q17 := Tropic.spot_intro q9 ({ base := 11, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => q10) fun h => Input.sz z a)) (Tropic.fork q9 3 (fun h => Tropic.Op.sub q9 (Input.sz z a)
         (Input.M z)) (Tropic.fork q9 4 (fun h => Input.M z) fun h => Tropic.Op.sub q9 q10 (Input.M z))) }) 3 (Tropic.Op.sub q9 (Input.sz z a) (Input.M z)) 11 rfl rfl
       have q18 := Tropic.spot_intro q9 ({ base := 11, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => q10) fun h => Input.sz z a)) (Tropic.fork q9 3 (fun h => Tropic.Op.sub q9 (Input.sz z a)
         (Input.M z)) (Tropic.fork q9 4 (fun h => Input.M z) fun h => Tropic.Op.sub q9 q10 (Input.M z))) }) 4 (Input.M z) 11 rfl rfl
       have q19 := Tropic.spot_intro q9 ({ base := 11, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => q10) fun h => Input.sz z a)) (Tropic.fork q9 3 (fun h => Tropic.Op.sub q9 (Input.sz z a)
         (Input.M z)) (Tropic.fork q9 4 (fun h => Input.M z) fun h => Tropic.Op.sub q9 q10 (Input.M z))) }) 2 (Input.sz z a) 11 rfl rfl
       have q20 := Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ q19 (Tropic.Op.subRow q9 (Input.sz z a) (Input.M z))
       have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q9 _ 5 _ 11 rfl rfl) _ _ q18 _ _ (@Tropic.spot_intro q9 _ 1 q10 11 rfl rfl) (Tropic.Op.subRow q9 q10 (Input.M z))
       have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ q21
       have q28 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q10 (Input.M z))) (Tropic.Op.leSub q9 q10 (Input.M z)) (And.right (@And.right _ _ (@Input.g_size z)))
       have q29 := Tropic.spot_intro q9 ({ base := 11, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => q10) fun h => Input.sz z a)) (Tropic.fork q9 3 (fun h => Tropic.Op.sub q9 (Input.sz z a)
         (Input.M z)) (Tropic.fork q9 4 (fun h => Input.M z) fun h => Tropic.Op.sub q9 q10 (Input.M z))) }) 5 (Tropic.Op.sub q9 q10 (Input.M z)) 11 rfl rfl
       have q33 := fun (q31 : Tropic.Good q9 true true q10) => have q32 := (Tropic.Step.sign_zero q9 q10 (@And.left _ _ (@Input.g_size z)) q31 :); (Tropic.Step.cmp_z _ _ _ _ q12 q32 :)
       have q37 := Tropic.spot_intro q9 ({ base := 11, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => q10) fun h => Input.sz z a)) (Tropic.fork q9 3 (fun h => Tropic.Op.sub q9 (Input.sz z a)
         (Input.M z)) (Tropic.fork q9 4 (fun h => Input.M z) fun h => Tropic.Op.sub q9 q10 (Input.M z))) }) 0 q11 11 rfl rfl
       have q40 := Tropic.spot_intro q9 ({ base := 11, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => q10) fun h => Input.sz z a)) (Tropic.fork q9 3 (fun h => Tropic.Op.sub q9 (Input.sz z a)
         (Input.M z)) (Tropic.fork q9 4 (fun h => Input.M z) fun h => Tropic.Op.sub q9 q10 (Input.M z))) }) 1 q10 11 rfl rfl
       have q41 := Tropic.checked q9 ({ base := 11, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => q10) fun h => Input.sz z a)) (Tropic.fork q9 3 (fun h => Tropic.Op.sub q9 (Input.sz z a) (Input.M z))
         (Tropic.fork q9 4 (fun h => Input.M z) fun h => Tropic.Op.sub q9 q10 (Input.M z))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
       have q43 := fun (q7 : ¬Input.sz z a ≤ Input.M z) => have q26 := (fun (q24 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 (Input.sz z a) (Input.M z))) => q7 (@Iff.mpr _ _ (@Tropic.Op.leSub q9 _ _)
         (@Tropic.Step.sign_cover q9 _ q24)) :); have q27 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q17 (Classical.byContradiction q26) :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 3)) q27 (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q29 q28) :); have q35 := (fun (q16 : ¬Tropic.Cmp q9 (Tropic.Step.two q9) q10 (Input.sz z a)) => have q23 := (Tropic.Lin.plus q9
         ({ base := 11, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => q10) fun h => Input.sz z a)) (Tropic.fork q9 3 (fun h => Tropic.Op.sub q9 (Input.sz z a) (Input.M z)) (Tropic.fork q9 4 (fun h =>
         Input.M z) fun h => Tropic.Op.sub q9 q10 (Input.M z))) }) true q10 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))
         (Tropic.Lin.ofZero _ _ true q10 _ q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q19 q16) :); (Tropic.Lin.finish q9
         ({ base := 11, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => q10) fun h => Input.sz z a)) (Tropic.fork q9 3 (fun h => Tropic.Op.sub q9 (Input.sz z a) (Input.M z)) (Tropic.fork q9 4 (fun h =>
         Input.M z) fun h => Tropic.Op.sub q9 q10 (Input.M z))) }) true q10 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q9 _ 1 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
         (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q30) 0 (@Tropic.checked q9 _ _ 11 rfl rfl) q33 :) :); have q36 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) (Tropic.Step.cmp_z _ _ _ _ q12) :);
         have q38 := (Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ q37 (And.right (Input.sz_mod z a)) q36 (Tropic.Mag.rootMark q9 (Scale.v z.G)) :); have q39 := (Tropic.Mag.plus _ _ _ _ q38 _ (@Tropic.Mag.weak q9 _ _ _ q10 _
         (@Tropic.spot_intro q9 _ 1 q10 11 rfl rfl) _ _ q19 (Classical.byContradiction q35) (Tropic.Step.cmp_z _ _ _ _ q12) (@Tropic.Mag.twoMark q9 _)) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _ q40 q12 q15 _ q39 q41 :);
         (Tropic.Mag.finish _ _ q42 :)
       have q57 := Classical.byContradiction q43
       have q65 := fun (q1 : ShelfModel.Stage) => have q63 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q61 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
         (q6 : Rep q4.stage a.val q5) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q45 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q44 q6 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z a.val) _ q45 :); have q47 := (Transfer.Prog.models_push _
         (fun ρ => ℝ) (fixed ℝ) _ (Input.sz z a) _ (fun i => Shape.vol (q5 i)) (@Transfer.Prog.models_empty q4.stage) q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.M._proof_1 z) _ q44 :);
         have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.M z) _ (fun i => Nat.cast (q2 (q4.run i)).s.M) q47 q48 :); have q50 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q49 :); have q59 := (fun
         (q51 : Reidx q4.stage) (q52 : ∀ (i : ShelfModel.Sample), Shape.vol (q5 (q51.run i)) ≤ Nat.cast (q2 (q4.run (q51.run i))).s.M) => have q53 := (@Transfer.Prog.models_assumeProof q51.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g)
         (fun ρ => Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M) (Input.sz z a ≤ Input.M z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
         (fixed Frame) Transfer.Prog.empty z.f) a.val) (Classical.byContradiction q43) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q51.run i))⟩, q5 (q51.run i)⟩) q52 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ (@Transfer.Prog.models_push _
         (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q4) q51)) (@Rep.reidx _ _ _ a.val q5 q6 q51)) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
         (fun i => q2 (q4.run (q51.run i))) (@Transfer.Prog.models_empty q51.stage) (Rep.reidx (Rep.reidx q3 q4) q51) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5
         (q51.run i)) q54 (@Rep.reidx _ _ _ a.val q5 q6 q51) :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ q55 :); have q58 := (@Transfer.Prog.fits q51.stage
         ({ ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g // Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M }) (fun ρ => Coin ρ.1.1.2 ρ.1.2) (fun ρ => Coin.pad ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.assumeProof
         ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M) (Input.sz z a ≤ Input.M z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) q57) (stamps a) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q51.run i))⟩, q5 (q51.run i)⟩, q52 i⟩) q53 q56 :);
         (Transfer.doneBase q51.stage _ q58 :) :); (Transfer.dischargeProof _ _ _ (Classical.byContradiction q43) _ q50 q59 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
         (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q63 :)
       exact Transfer.doneClose _ _ q65))

theorem legal_pad : Legal (@pad z) := by exact fun (I : Probe) => plot_fun fun (J : Probe) (r : Obj.El (↑J ⟶ᵢ ↑I)) (x : Obj.El ↑J → (Input.sig z).Wire) (a : Plot x) =>
                                           Transfer.Prog.plot_read { ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g // Shape.vol ρ.2 ≤ ↑ρ.1.2.s.M } (fun
                                           (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g // Shape.vol ρ.2 ≤ ↑ρ.1.2.s.M }) => Coin ρ.1.1.2 ρ.1.2) (fun
                                           (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g // Shape.vol ρ.2 ≤ ↑ρ.1.2.s.M }) => Coin.pad ρ.1.1.2 ρ.1.2 ((fun
                                           (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g // Shape.vol ρ.2 ≤ ↑ρ.1.2.s.M }) => ρ.2) ρ)) (Transfer.Prog.plot_assumeProof ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun
  (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) => Shape.vol ρ.2 ≤ ↑ρ.1.2.s.M) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun (ρ : (_ : PUnit.{1}) × Frame) => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun
  (ρ : PUnit.{1}) => Frame) (fixed Frame) Transfer.Prog.empty z.2) J) (plot_val ‹Plot x›)))

@[simp] theorem depth_pad : (pad a).depth = 0 := by (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) (capture_2 : Shape.vol capture_1 ≤ Nat.cast capture.s.M), dmax capture (Coin.batch (Coin.pad capture capture_1
                                                       (pad._proof_1 ⟨⟨⟨PUnit.unit, capture⟩, capture_1⟩, capture_2⟩))).l = 0 from (by
                                                        set_option backward.isDefEq.respectTransparency false in
                                                        let q8 := Input.sz z a
                                                        have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q10 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                                        let q11 := Input.Gbig z
                                                        let q12 := Tropic.Step.one q10
                                                        have q13 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v z.G) q11 q12) (@Iff.refl _) (And.left (@And.right _ _ (@Input.g_size z)))
                                                        have q16 := fun (q14 : Tropic.Good q10 false false q12) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q14)
                                                        have q18 := Tropic.spot_intro q10 ({ base := 11, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q12) (Tropic.fork q10 1 (fun h => q11) fun h => q8)) (Tropic.fork q10 3 (fun h =>
                                                          Tropic.Op.sub q10 q8 (Input.M z)) (Tropic.fork q10 4 (fun h => Input.M z) fun h => Tropic.Op.sub q10 q11 (Input.M z))) }) 3 (Tropic.Op.sub q10 q8 (Input.M z)) 11 rfl rfl
                                                        have q19 := Tropic.spot_intro q10 ({ base := 11, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q12) (Tropic.fork q10 1 (fun h => q11) fun h => q8)) (Tropic.fork q10 3 (fun h =>
                                                          Tropic.Op.sub q10 q8 (Input.M z)) (Tropic.fork q10 4 (fun h => Input.M z) fun h => Tropic.Op.sub q10 q11 (Input.M z))) }) 4 (Input.M z) 11 rfl rfl
                                                        have q20 := Tropic.spot_intro q10 ({ base := 11, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q12) (Tropic.fork q10 1 (fun h => q11) fun h => q8)) (Tropic.fork q10 3 (fun h =>
                                                          Tropic.Op.sub q10 q8 (Input.M z)) (Tropic.fork q10 4 (fun h => Input.M z) fun h => Tropic.Op.sub q10 q11 (Input.M z))) }) 2 q8 11 rfl rfl
                                                        have q21 := Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q20 (Tropic.Op.subRow q10 q8 (Input.M z))
                                                        have q22 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q10 _ 5 _ 11 rfl rfl) _ _ q19 _ _ (@Tropic.spot_intro q10 _ 1 q11 11 rfl rfl) (Tropic.Op.subRow q10 q11 (Input.M z))
                                                        have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ q22
                                                        have q29 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q11 (Input.M z))) (Tropic.Op.leSub q10 q11 (Input.M z)) (And.right (@And.right _ _ (@Input.g_size z)))
                                                        have q30 := Tropic.spot_intro q10 ({ base := 11, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q12) (Tropic.fork q10 1 (fun h => q11) fun h => q8)) (Tropic.fork q10 3 (fun h =>
                                                          Tropic.Op.sub q10 q8 (Input.M z)) (Tropic.fork q10 4 (fun h => Input.M z) fun h => Tropic.Op.sub q10 q11 (Input.M z))) }) 5 (Tropic.Op.sub q10 q11 (Input.M z)) 11 rfl rfl
                                                        have q34 := fun (q32 : Tropic.Good q10 true true q11) => have q33 := (Tropic.Step.sign_zero q10 q11 (@And.left _ _ (@Input.g_size z)) q32 :); (Tropic.Step.cmp_z _ _ _ _ q13 q33 :)
                                                        have q38 := Tropic.spot_intro q10 ({ base := 11, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q12) (Tropic.fork q10 1 (fun h => q11) fun h => q8)) (Tropic.fork q10 3 (fun h =>
                                                          Tropic.Op.sub q10 q8 (Input.M z)) (Tropic.fork q10 4 (fun h => Input.M z) fun h => Tropic.Op.sub q10 q11 (Input.M z))) }) 0 q12 11 rfl rfl
                                                        have q41 := Tropic.spot_intro q10 ({ base := 11, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q12) (Tropic.fork q10 1 (fun h => q11) fun h => q8)) (Tropic.fork q10 3 (fun h =>
                                                          Tropic.Op.sub q10 q8 (Input.M z)) (Tropic.fork q10 4 (fun h => Input.M z) fun h => Tropic.Op.sub q10 q11 (Input.M z))) }) 1 q11 11 rfl rfl
                                                        have q42 := Tropic.checked q10 ({ base := 11, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q12) (Tropic.fork q10 1 (fun h => q11) fun h => q8)) (Tropic.fork q10 3 (fun h =>
                                                          Tropic.Op.sub q10 q8 (Input.M z)) (Tropic.fork q10 4 (fun h => Input.M z) fun h => Tropic.Op.sub q10 q11 (Input.M z))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                          (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                                                        have q44 := fun (q7 : ¬q8 ≤ Input.M z) => have q27 := (fun (q25 : ¬Tropic.Good q10 true false (Tropic.Op.sub q10 q8 (Input.M z))) => q7 (@Iff.mpr _ _ (@Tropic.Op.leSub q10 q8 _)
                                                          (@Tropic.Step.sign_cover q10 _ q25)) :); have q28 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q18 (Classical.byContradiction q27) :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                          (Nat.pow 11 3)) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q30 q29) :); have q36 := (fun (q17 : ¬Tropic.Cmp q10
                                                          (Tropic.Step.two q10) q11 q8) => have q24 := (Tropic.Lin.plus q10 ({ base := 11, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q12) (Tropic.fork q10 1 (fun h => q11) fun h =>
                                                                                                                                 q8)) (Tropic.fork q10 3 (fun h => Tropic.Op.sub q10 q8 (Input.M z)) (Tropic.fork q10 4 (fun h => Input.M z)
                                                          fun h => Tropic.Op.sub q10 q11 (Input.M z))) }) true q11 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                                          (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4)))
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Lin.ofZero _ _ true q11 _ q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                          (Tropic.Lin.ofSmall _ _ true _ true _ _ q20 q17) :); (Tropic.Lin.finish q10
                                                          ({ base := 11, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q12) (Tropic.fork q10 1 (fun h => q11) fun h => q8)) (Tropic.fork q10 3 (fun h => Tropic.Op.sub q10 q8
                                                          (Input.M z)) (Tropic.fork q10 4 (fun h => Input.M z) fun h => Tropic.Op.sub q10 q11 (Input.M z))) }) true q11 true (Tropic.Pack.spot (Nat.pow 11 1))
                                                          (@Tropic.spot_intro q10 _ 1 q11 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                          (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
                                                          (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                          (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q31) 0 (@Tropic.checked q10 _ _ 11 rfl rfl) q34 :) :);
                                                          have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) (Tropic.Step.cmp_z _ _ _ _ q13) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ q38 (And.right
                                                          (Input.sz_mod z a)) q37 (Tropic.Mag.rootMark q10 (Scale.v z.G)) :); have q40 := (Tropic.Mag.plus _ _ _ _ q39 _ (@Tropic.Mag.weak q10 _ _ _ q11 _
                                                          (@Tropic.spot_intro q10 _ 1 q11 11 rfl rfl) q8 _ q20 (Classical.byContradiction q36) (Tropic.Step.cmp_z _ _ _ _ q13) (@Tropic.Mag.twoMark q10 _)) :);
                                                          have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q41 q13 q16 _ q40 q42 :); (Tropic.Mag.finish _ _ q43 :)
                                                        let q70 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                          (fixed Frame) Transfer.Prog.empty z.f) a.val
                                                        have q77 := fun (q54 : ShelfModel.Stage) => have q75 := (fun (q55 : ShelfModel.Sample → Frame) (q56 : Rep q54 z.f q55) => have q73 := (fun (q57 : Reidx q54)
                                                          (q58 : (i : ShelfModel.Sample) → Shape (q55 (q57.run i)).g) (q59 : Rep q57.stage a.val q58) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
                                                          (fun i => q55 (q57.run i)) (@Transfer.Prog.models_empty q57.stage) (Rep.reidx q56 q57) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
                                                          (Input.shapes z) _ a.val _ q58 q60 q59 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ q61 :); have q72 := (fun (q63 : Reidx q57.stage)
                                                          (q64 : (i : ShelfModel.Sample) → Coin (q55 (q57.run (q63.run i))) (q58 (q63.run i))) (q65 : Rep q63.stage (pad a) q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                          (fixed Frame) _ z.f _ (fun i => q55 (q57.run (q63.run i))) (@Transfer.Prog.models_empty q63.stage) (Rep.reidx (Rep.reidx q56 q57) q63) :); have q67 := (Transfer.Prog.models_push _
                                                          (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q58 (q63.run i)) q66 (@Rep.reidx _ _ _ a.val q58 q59 q63) :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
                                                          Coin ρ.1.2 ρ.2) (stamps a) _ (pad a) _ q64 q67 q65 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q67 :);
                                                          have q71 := (@Transfer.Prog.fits q63.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Coin ρ.1.2 ρ.2) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ =>
                                                          Coin.batch ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (stamps a) q70 (pad a)) (batches a) (fun i => ⟨⟨⟨PUnit.unit, q55 (q57.run
                                                          (q63.run i))⟩, q58 (q63.run i)⟩, q64 i⟩) q68 q69 :); (Transfer.doneBase q63.stage _ q71 :) :); (Transfer.discharge _ _ (stamps a) _ _ q62 q72 :) :); (Transfer.discharge _ _
                                                          (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q54 _ _ _ _ (@Transfer.Prog.models_push q54 (PUnit.{1}) _ _ _ z.f _ q55 (@Transfer.Prog.models_empty q54) q56)) q73 :) :);
                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q54 (Type 2) Frame) q75 :)
                                                        have q96 := Classical.byContradiction q44
                                                        have q104 := fun (q78 : ShelfModel.Stage) => have q102 := (fun (q79 : ShelfModel.Sample → Frame) (q80 : Rep q78 z.f q79) => have q100 := (fun (q81 : Reidx q78)
                                                          (q82 : (i : ShelfModel.Sample) → Shape (q79 (q81.run i)).g) (q83 : Rep q81.stage a.val q82) => have q84 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
                                                          (fun i => q79 (q81.run i)) (@Transfer.Prog.models_empty q81.stage) (Rep.reidx q80 q81) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
                                                          (Input.shapes z) _ a.val _ q82 q84 q83 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z a.val) _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                          (fixed ℝ) _ q8 _ (fun i => Shape.vol (q82 i)) (@Transfer.Prog.models_empty q81.stage) q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.M z) _
                                                          (fun i => Nat.cast (q79 (q81.run i)).s.M) q87 (@Transfer.Prog.rep_read _ _ _ _ _ _ (Input.M._proof_1 z) _ q84) :); have q89 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                          ρ.1.2 ≤ ρ.2) _ _ q88 :); have q98 := (fun (q90 : Reidx q81.stage) (q91 : ∀ (i : ShelfModel.Sample), Shape.vol (q82 (q90.run i)) ≤ Nat.cast (q79 (q81.run (q90.run i))).s.M) =>
                                                          have q92 := (@Transfer.Prog.models_assumeProof q90.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M) (q8 ≤ Input.M z) q70
                                                          (Classical.byContradiction q44) (fun i => ⟨⟨PUnit.unit, q79 (q81.run (q90.run i))⟩, q82 (q90.run i)⟩) q91 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _
                                                          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q80 q81) q90)) (@Rep.reidx _ _ _ a.val q82 q83 q90)) :);
                                                          have q93 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q79 (q81.run (q90.run i))) (@Transfer.Prog.models_empty q90.stage) (Rep.reidx
                                                          (Rep.reidx q80 q81) q90) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q82 (q90.run i)) q93
                                                          (@Rep.reidx _ _ _ a.val q82 q83 q90) :); have q95 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ q94 :); have q97 := (@Transfer.Prog.fits q90.stage
                                                          ({ ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g // Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M }) (fun ρ => Coin ρ.1.1.2 ρ.1.2) (fun ρ => Coin.pad ρ.1.1.2 ρ.1.2 ρ.2)
                                                          (Transfer.Prog.assumeProof ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M) (q8 ≤ Input.M z) q70 q96) (stamps a) (fun i =>
                                                          ⟨⟨⟨PUnit.unit, q79 (q81.run (q90.run i))⟩, q82 (q90.run i)⟩, q91 i⟩) q92 q95 :); (Transfer.doneBase q90.stage _ q97 :) :); (Transfer.dischargeProof _ _ _
                                                          (Classical.byContradiction q44) _ q89 q98 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q78 _ _ _ _ (@Transfer.Prog.models_push q78
                                                          (PUnit.{1}) _ _ _ z.f _ q79 (@Transfer.Prog.models_empty q78) q80)) q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78 (Type 2) Frame) q102 :)
                                                        have q123 := fun (q1 : ShelfModel.Stage) => have q121 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q119 := (fun (q4 : Reidx q1)
                                                          (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
                                                          (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q45 q6 :);
                                                          have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z a.val) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q8 _ (fun i => Shape.vol
                                                          (q5 i)) (@Transfer.Prog.models_empty q4.stage) q47 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.M._proof_1 z) _ q45 :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
                                                          ℝ) (fixed ℝ) _ (Input.M z) _ (fun i => Nat.cast (q2 (q4.run i)).s.M) q48 q49 :); have q51 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q50 :); have q117 := (fun
                                                          (q52 : Reidx q4.stage) (q53 : ∀ (i : ShelfModel.Sample), Shape.vol (q5 (q52.run i)) ≤ Nat.cast (q2 (q4.run (q52.run i))).s.M) =>
                                                          have q105 := (@Transfer.Prog.models_assumeProof q52.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M) (q8 ≤ Input.M z) q70 q96
                                                          (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q52.run i))⟩, q5 (q52.run i)⟩) q53 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
                                                          (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q4) q52)) (@Rep.reidx _ _ _ a.val q5 q6 q52)) :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _
                                                          (Transfer.doneClose _ _ q104) _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q52.run i)))
                                                          (@Transfer.Prog.models_empty q52.stage) (Rep.reidx (Rep.reidx q3 q4) q52) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5
                                                          (q52.run i)) q107 (@Rep.reidx _ _ _ a.val q5 q6 q52) :); have q109 := (@Transfer.Prog.models_push q52.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2)
                                                          (stamps a) q70 (pad a) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q52.run i))⟩, q5 (q52.run i)⟩) (fun (i : ShelfModel.Sample) => @Coin.pad (q2 (q4.run (q52.run i))) (q5 (q52.run i))
                                                          ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                                          (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) => @LE.le Real Real.instLE (@Shape.vol ρ.1.2.g ρ.2)
                                                          (@Nat.cast Real Real.instNatCast ρ.1.2.s.M)) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g)
                                                          (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) PUnit.unit (q2 (@Reidx.run q1 q4 (@Reidx.run (@Reidx.stage q1 q4) q52 i)))) (q5 (@Reidx.run (@Reidx.stage q1 q4) q52 i)))
                                                          (q53 i)).2)) q108 q106 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q77) _ q109 :); have q111 := (@Transfer.Prog.models_push q52.stage
                                                          ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) q70 (batch (pad a)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q52.run i))⟩, q5
                                                          (q52.run i)⟩) (fun (i : ShelfModel.Sample) => @Coin.batch (q2 (q4.run (q52.run i))) (q5 (q52.run i)) (@Coin.pad (q2 (q4.run (q52.run i))) (q5 (q52.run i)) ((@Subtype.mk (@Sigma
                                                          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                          Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) => @LE.le Real Real.instLE (@Shape.vol ρ.1.2.g ρ.2) (@Nat.cast Real Real.instNatCast ρ.1.2.s.M))
                                                          (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                                          Frame) PUnit.unit (q2 (@Reidx.run q1 q4 (@Reidx.run (@Reidx.stage q1 q4) q52 i)))) (q5 (@Reidx.run (@Reidx.stage q1 q4) q52 i))) (q53 i)).2))) q108 q110 :);
                                                          have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (@Batch.depth._proof_1 z a (batch (pad a))) _ q111 :); have q113 := (Transfer.tr_eq _ _ (depth (pad a)) _ _ _ q112
                                                          (@Transfer.tr_std q52.stage ℝ 0) :); have q115 := (fun (q114 : ShelfModel.Sample) => q0 _ _ (q53 q114) :); (Transfer.doneBase q52.stage _ (Transfer.finish _ _ q113 q115) :) :);
                                                          (Transfer.dischargeProof _ _ _ (_root_.id (Classical.byContradiction q44)) _ q51 q117 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q119 :) :);
                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q121 :)
                                                        exact Transfer.doneClose _ _ q123); intro capture capture capture); simp

theorem pad_fits : (pad a).Fits := by (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) (capture_2 : Shape.vol capture_1 ≤ Nat.cast capture.s.M), SlotList.All (Coin.batch (Coin.pad capture capture_1 (pad._proof_1
                                         ⟨⟨⟨PUnit.unit, capture⟩, capture_1⟩, capture_2⟩))).l (Catalog.Tok.Fits capture.s.M) from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          let q8 := Input.sz z a
                                          have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q10 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                          let q11 := Input.Gbig z
                                          let q12 := Tropic.Step.one q10
                                          have q13 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v z.G) q11 q12) (@Iff.refl _) (And.left (@And.right _ _ (@Input.g_size z)))
                                          have q16 := fun (q14 : Tropic.Good q10 false false q12) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q14)
                                          have q18 := Tropic.spot_intro q10 ({ base := 11, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q12) (Tropic.fork q10 1 (fun h => q11) fun h => q8)) (Tropic.fork q10 3 (fun h =>
                                            Tropic.Op.sub q10 q8 (Input.M z)) (Tropic.fork q10 4 (fun h => Input.M z) fun h => Tropic.Op.sub q10 q11 (Input.M z))) }) 3 (Tropic.Op.sub q10 q8 (Input.M z)) 11 rfl rfl
                                          have q19 := Tropic.spot_intro q10 ({ base := 11, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q12) (Tropic.fork q10 1 (fun h => q11) fun h => q8)) (Tropic.fork q10 3 (fun h =>
                                            Tropic.Op.sub q10 q8 (Input.M z)) (Tropic.fork q10 4 (fun h => Input.M z) fun h => Tropic.Op.sub q10 q11 (Input.M z))) }) 4 (Input.M z) 11 rfl rfl
                                          have q20 := Tropic.spot_intro q10 ({ base := 11, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q12) (Tropic.fork q10 1 (fun h => q11) fun h => q8)) (Tropic.fork q10 3 (fun h =>
                                            Tropic.Op.sub q10 q8 (Input.M z)) (Tropic.fork q10 4 (fun h => Input.M z) fun h => Tropic.Op.sub q10 q11 (Input.M z))) }) 2 q8 11 rfl rfl
                                          have q21 := Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q20 (Tropic.Op.subRow q10 q8 (Input.M z))
                                          have q22 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q10 _ 5 _ 11 rfl rfl) _ _ q19 _ _ (@Tropic.spot_intro q10 _ 1 q11 11 rfl rfl) (Tropic.Op.subRow q10 q11 (Input.M z))
                                          have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ q22
                                          have q29 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q11 (Input.M z))) (Tropic.Op.leSub q10 q11 (Input.M z)) (And.right (@And.right _ _ (@Input.g_size z)))
                                          have q30 := Tropic.spot_intro q10 ({ base := 11, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q12) (Tropic.fork q10 1 (fun h => q11) fun h => q8)) (Tropic.fork q10 3 (fun h =>
                                            Tropic.Op.sub q10 q8 (Input.M z)) (Tropic.fork q10 4 (fun h => Input.M z) fun h => Tropic.Op.sub q10 q11 (Input.M z))) }) 5 (Tropic.Op.sub q10 q11 (Input.M z)) 11 rfl rfl
                                          have q34 := fun (q32 : Tropic.Good q10 true true q11) => have q33 := (Tropic.Step.sign_zero q10 q11 (@And.left _ _ (@Input.g_size z)) q32 :); (Tropic.Step.cmp_z _ _ _ _ q13 q33 :)
                                          have q38 := Tropic.spot_intro q10 ({ base := 11, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q12) (Tropic.fork q10 1 (fun h => q11) fun h => q8)) (Tropic.fork q10 3 (fun h =>
                                            Tropic.Op.sub q10 q8 (Input.M z)) (Tropic.fork q10 4 (fun h => Input.M z) fun h => Tropic.Op.sub q10 q11 (Input.M z))) }) 0 q12 11 rfl rfl
                                          have q41 := Tropic.spot_intro q10 ({ base := 11, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q12) (Tropic.fork q10 1 (fun h => q11) fun h => q8)) (Tropic.fork q10 3 (fun h =>
                                            Tropic.Op.sub q10 q8 (Input.M z)) (Tropic.fork q10 4 (fun h => Input.M z) fun h => Tropic.Op.sub q10 q11 (Input.M z))) }) 1 q11 11 rfl rfl
                                          have q42 := Tropic.checked q10 ({ base := 11, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q12) (Tropic.fork q10 1 (fun h => q11) fun h => q8)) (Tropic.fork q10 3 (fun h =>
                                            Tropic.Op.sub q10 q8 (Input.M z)) (Tropic.fork q10 4 (fun h => Input.M z) fun h => Tropic.Op.sub q10 q11 (Input.M z))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                                          have q44 := fun (q7 : ¬q8 ≤ Input.M z) => have q27 := (fun (q25 : ¬Tropic.Good q10 true false (Tropic.Op.sub q10 q8 (Input.M z))) => q7 (@Iff.mpr _ _ (@Tropic.Op.leSub q10 q8 _)
                                            (@Tropic.Step.sign_cover q10 _ q25)) :); have q28 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q18 (Classical.byContradiction q27) :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                            (Nat.pow 11 3)) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q30 q29) :); have q36 := (fun (q17 : ¬Tropic.Cmp q10 (Tropic.Step.two q10) q11 q8) =>
                                            have q24 := (Tropic.Lin.plus q10 ({ base := 11, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q12) (Tropic.fork q10 1 (fun h => q11) fun h => q8)) (Tropic.fork q10 3 (fun h =>
                                            Tropic.Op.sub q10 q8 (Input.M z)) (Tropic.fork q10 4 (fun h => Input.M z) fun h => Tropic.Op.sub q10 q11 (Input.M z))) }) true q11 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Lin.ofZero _ _ true q11 _ q23) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 11 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q20 q17) :); (Tropic.Lin.finish q10
                                            ({ base := 11, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q12) (Tropic.fork q10 1 (fun h => q11) fun h => q8)) (Tropic.fork q10 3 (fun h => Tropic.Op.sub q10 q8 (Input.M z))
                                            (Tropic.fork q10 4 (fun h => Input.M z) fun h => Tropic.Op.sub q10 q11 (Input.M z))) }) true q11 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q10 _ 1 q11 11 rfl rfl)
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                                            (Tropic.Lin.plus _ _ _ _ _ q24 _ q31) 0 (@Tropic.checked q10 _ _ 11 rfl rfl) q34 :) :); have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36)
                                            (Tropic.Step.cmp_z _ _ _ _ q13) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ q38 (And.right (Input.sz_mod z a)) q37 (Tropic.Mag.rootMark q10 (Scale.v z.G)) :);
                                            have q40 := (Tropic.Mag.plus _ _ _ _ q39 _ (@Tropic.Mag.weak q10 _ _ _ q11 _ (@Tropic.spot_intro q10 _ 1 q11 11 rfl rfl) q8 _ q20 (Classical.byContradiction q36) (Tropic.Step.cmp_z _ _ _ _ q13)
                                            (@Tropic.Mag.twoMark q10 _)) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q41 q13 q16 _ q40 q42 :); (Tropic.Mag.finish _ _ q43 :)
                                          let q70 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val
                                          have q77 := fun (q54 : ShelfModel.Stage) => have q75 := (fun (q55 : ShelfModel.Sample → Frame) (q56 : Rep q54 z.f q55) => have q73 := (fun (q57 : Reidx q54) (q58 : (i : ShelfModel.Sample) → Shape
                                            (q55 (q57.run i)).g) (q59 : Rep q57.stage a.val q58) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q55 (q57.run i))
                                            (@Transfer.Prog.models_empty q57.stage) (Rep.reidx q56 q57) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q58 q60 q59 :);
                                            have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ q61 :); have q72 := (fun (q63 : Reidx q57.stage) (q64 : (i : ShelfModel.Sample) → Coin (q55 (q57.run (q63.run i))) (q58
                                            (q63.run i))) (q65 : Rep q63.stage (pad a) q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q55 (q57.run (q63.run i)))
                                            (@Transfer.Prog.models_empty q63.stage) (Rep.reidx (Rep.reidx q56 q57) q63) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q58
                                            (q63.run i)) q66 (@Rep.reidx _ _ _ a.val q58 q59 q63) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Coin ρ.1.2 ρ.2) (stamps a) _ (pad a) _ q64 q67 q65 :);
                                            have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q67 :); have q71 := (@Transfer.Prog.fits q63.stage
                                            ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Coin ρ.1.2 ρ.2) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ => Coin.batch ρ.2) (Transfer.Prog.push
                                            ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (stamps a) q70 (pad a)) (batches a) (fun i => ⟨⟨⟨PUnit.unit, q55 (q57.run (q63.run i))⟩, q58
                                            (q63.run i)⟩, q64 i⟩) q68 q69 :); (Transfer.doneBase q63.stage _ q71 :) :); (Transfer.discharge _ _ (stamps a) _ _ q62 q72 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _
                                            (@Transfer.Prog.rep_readType q54 _ _ _ _ (@Transfer.Prog.models_push q54 (PUnit.{1}) _ _ _ z.f _ q55 (@Transfer.Prog.models_empty q54) q56)) q73 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q54 (Type 2) Frame) q75 :)
                                          have q96 := Classical.byContradiction q44
                                          have q104 := fun (q78 : ShelfModel.Stage) => have q102 := (fun (q79 : ShelfModel.Sample → Frame) (q80 : Rep q78 z.f q79) => have q100 := (fun (q81 : Reidx q78) (q82 : (i : ShelfModel.Sample) → Shape
                                            (q79 (q81.run i)).g) (q83 : Rep q81.stage a.val q82) => have q84 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q79 (q81.run i))
                                            (@Transfer.Prog.models_empty q81.stage) (Rep.reidx q80 q81) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q82 q84 q83 :);
                                            have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z a.val) _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q8 _ (fun i => Shape.vol (q82 i))
                                            (@Transfer.Prog.models_empty q81.stage) q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.M z) _ (fun i => Nat.cast (q79 (q81.run i)).s.M) q87
                                            (@Transfer.Prog.rep_read _ _ _ _ _ _ (Input.M._proof_1 z) _ q84) :); have q89 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q88 :); have q98 := (fun (q90 : Reidx q81.stage)
                                            (q91 : ∀ (i : ShelfModel.Sample), Shape.vol (q82 (q90.run i)) ≤ Nat.cast (q79 (q81.run (q90.run i))).s.M) => have q92 := (@Transfer.Prog.models_assumeProof q90.stage
                                            ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M) (q8 ≤ Input.M z) q70 (Classical.byContradiction q44) (fun i => ⟨⟨PUnit.unit, q79 (q81.run
                                            (q90.run i))⟩, q82 (q90.run i)⟩) q91 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _
                                            (Rep.reidx q80 q81) q90)) (@Rep.reidx _ _ _ a.val q82 q83 q90)) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q79 (q81.run (q90.run i)))
                                            (@Transfer.Prog.models_empty q90.stage) (Rep.reidx (Rep.reidx q80 q81) q90) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q82
                                            (q90.run i)) q93 (@Rep.reidx _ _ _ a.val q82 q83 q90) :); have q95 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ q94 :); have q97 := (@Transfer.Prog.fits q90.stage
                                            ({ ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g // Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M }) (fun ρ => Coin ρ.1.1.2 ρ.1.2) (fun ρ => Coin.pad ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.assumeProof
                                            ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M) (q8 ≤ Input.M z) q70 q96) (stamps a) (fun i => ⟨⟨⟨PUnit.unit, q79 (q81.run (q90.run i))⟩, q82
                                            (q90.run i)⟩, q91 i⟩) q92 q95 :); (Transfer.doneBase q90.stage _ q97 :) :); (Transfer.dischargeProof _ _ _ (Classical.byContradiction q44) _ q89 q98 :) :); (Transfer.discharge _ _
                                            (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q78 _ _ _ _ (@Transfer.Prog.models_push q78 (PUnit.{1}) _ _ _ z.f _ q79 (@Transfer.Prog.models_empty q78) q80)) q100 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78 (Type 2) Frame) q102 :)
                                          have q122 := fun (q1 : ShelfModel.Stage) => have q120 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q118 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2
                                            (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                            (Rep.reidx q3 q4) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q45 q6 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _
                                            (Input.vol._proof_1 z a.val) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q8 _ (fun i => Shape.vol (q5 i)) (@Transfer.Prog.models_empty q4.stage) q47 :);
                                            have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.M._proof_1 z) _ q45 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.M z) _ (fun i => Nat.cast (q2
                                            (q4.run i)).s.M) q48 q49 :); have q51 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q50 :); have q116 := (fun (q52 : Reidx q4.stage) (q53 : ∀ (i : ShelfModel.Sample), Shape.vol (q5
                                            (q52.run i)) ≤ Nat.cast (q2 (q4.run (q52.run i))).s.M) => have q105 := (@Transfer.Prog.models_assumeProof q52.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
                                            Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M) (q8 ≤ Input.M z) q70 q96 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q52.run i))⟩, q5 (q52.run i)⟩) q53 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _
                                            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q4) q52)) (@Rep.reidx _ _ _ a.val q5 q6 q52)) :);
                                            have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q104) _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
                                            (q52.run i))) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx (Rep.reidx q3 q4) q52) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5
                                            (q52.run i)) q107 (@Rep.reidx _ _ _ a.val q5 q6 q52) :); have q109 := (@Transfer.Prog.models_push q52.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (stamps a) q70
                                            (pad a) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q52.run i))⟩, q5 (q52.run i)⟩) (fun (i : ShelfModel.Sample) => @Coin.pad (q2 (q4.run (q52.run i))) (q5 (q52.run i)) ((@Subtype.mk (@Sigma
                                            (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun
                                            (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) => @LE.le Real Real.instLE (@Shape.vol ρ.1.2.g ρ.2) (@Nat.cast Real Real.instNatCast ρ.1.2.s.M)) (@Sigma.mk
                                            (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) PUnit.unit (q2
                                            (@Reidx.run q1 q4 (@Reidx.run (@Reidx.stage q1 q4) q52 i)))) (q5 (@Reidx.run (@Reidx.stage q1 q4) q52 i))) (q53 i)).2)) q108 q106 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _
                                            (Transfer.doneClose _ _ q77) _ q109 :); have q111 := (@Transfer.Prog.models_push q52.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2)
                                            (batches a) q70 (batch (pad a)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q52.run i))⟩, q5 (q52.run i)⟩) (fun (i : ShelfModel.Sample) => @Coin.batch (q2 (q4.run (q52.run i))) (q5 (q52.run i)) (@Coin.pad
                                            (q2 (q4.run (q52.run i))) (q5 (q52.run i)) ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (fun
                                            (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) => @LE.le Real Real.instLE (@Shape.vol ρ.1.2.g ρ.2)
                                            (@Nat.cast Real Real.instNatCast ρ.1.2.s.M)) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g)
                                            (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) PUnit.unit (q2 (@Reidx.run q1 q4 (@Reidx.run (@Reidx.stage q1 q4) q52 i)))) (q5 (@Reidx.run (@Reidx.stage q1 q4) q52 i)))
                                            (q53 i)).2))) q108 q110 :); have q112 := (Transfer.Prog.tr_readProp _ (fun ρ => SlotList.All ρ.2.l (Catalog.Tok.Fits ρ.1.1.2.s.M)) _ _ q111 :); have q114 := (fun (q113 : ShelfModel.Sample) =>
                                            q0 _ _ (q53 q113) :); (Transfer.doneBase q52.stage _ (Transfer.finish (Fits (pad a)) _ q112 q114) :) :); (Transfer.dischargeProof _ _ _ (_root_.id
                                            (Classical.byContradiction q44)) _ q51 q116 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                            (@Transfer.Prog.models_empty q1) q3)) q118 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q120 :)
                                          exact Transfer.doneClose _ _ q122); intro capture capture capture); exact fun _ => Coin.fits_pad _ _ (by assumption)

theorem pad_ready (a : z.sig.Wire) : (pad a).Ready :=
  ready _ pad_fits (by rw [depth_pad]; (set_option backward.isDefEq.respectTransparency false in
                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                        have q6 := fun (q1 : ¬Grow 2 0 z.A) => Tropic.Step.cmp_z _ (Tropic.Step.two q4) (Tropic.Step.zero q4) z.A q1 rfl
                                        exact Classical.byContradiction q6))

end Stamp

namespace Batch

def pad (a : z.sig.Wire) := (Stamp.pad a).batch

theorem legal_pad : Legal (@pad z) := by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Coin ρ.1.2 ρ.2) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ =>
                                           Coin.batch ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g)
  (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J) (plot_val ‹Plot x›)) (Plot.app (Stamp.legal_pad J) ‹Plot x›))

theorem pad_ready (a : z.sig.Wire) : (pad a).Ready := Stamp.pad_ready _

@[simp] theorem depth_pad : (pad a).depth = 0 := Stamp.depth_pad

theorem rate_pad (ω : Oracle.Eye) : (pad a).rate ω = 0 := by
  refine ((pad_ready a).rate_reads ω).aeq reads_zero on_true ?_
  intro w _
  rw [iconst_apply]
  (suffices q0 : |ieval (Stage.rateRead (stage (pad a))) w| ≤ (Input.M z)⁻¹ → AlmostEq (Scale.v z.G) (ieval (Stage.rateRead (stage (pad a))) w) 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q9 := Input.shapes z
      let q13 := fixed ℝ
      let q14 := Input.sz z a
      have q15 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
      let q16 : Tropic.Kit := { K := Obj.El q13, field := instFieldHy, order := instLinearOrderHy, strict := q15 }
      let q17 := Input.Gbig z
      let q18 := Tropic.Step.one q16
      have q19 := @Iff.mp _ (¬Tropic.Cmp q16 (Scale.v z.G) q17 q18) (@Iff.refl _) (And.left (@And.right _ _ (@Input.g_size z)))
      have q22 := fun (q20 : Tropic.Good q16 false false q18) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q20)
      have q24 := Tropic.spot_intro q16 ({ base := 11, env := Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q18) (Tropic.fork q16 1 (fun h => q17) fun h => q14)) (Tropic.fork q16 3 (fun h => Tropic.Op.sub q16 q14 (Input.M z))
        (Tropic.fork q16 4 (fun h => Input.M z) fun h => Tropic.Op.sub q16 q17 (Input.M z))) }) 3 (Tropic.Op.sub q16 q14 (Input.M z)) 11 rfl rfl
      have q25 := Tropic.spot_intro q16 ({ base := 11, env := Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q18) (Tropic.fork q16 1 (fun h => q17) fun h => q14)) (Tropic.fork q16 3 (fun h => Tropic.Op.sub q16 q14 (Input.M z))
        (Tropic.fork q16 4 (fun h => Input.M z) fun h => Tropic.Op.sub q16 q17 (Input.M z))) }) 4 (Input.M z) 11 rfl rfl
      have q26 := Tropic.spot_intro q16 ({ base := 11, env := Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q18) (Tropic.fork q16 1 (fun h => q17) fun h => q14)) (Tropic.fork q16 3 (fun h => Tropic.Op.sub q16 q14 (Input.M z))
        (Tropic.fork q16 4 (fun h => Input.M z) fun h => Tropic.Op.sub q16 q17 (Input.M z))) }) 2 q14 11 rfl rfl
      have q27 := Tropic.Lin.radd _ _ _ _ q24 _ _ q25 _ _ q26 (Tropic.Op.subRow q16 q14 (Input.M z))
      have q28 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q16 _ 5 _ 11 rfl rfl) _ _ q25 _ _ (@Tropic.spot_intro q16 _ 1 q17 11 rfl rfl) (Tropic.Op.subRow q16 q17 (Input.M z))
      have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q27) _ q28
      have q35 := @Iff.mp _ (Tropic.Good q16 true true (Tropic.Op.sub q16 q17 (Input.M z))) (Tropic.Op.leSub q16 q17 (Input.M z)) (And.right (@And.right _ _ (@Input.g_size z)))
      have q36 := Tropic.spot_intro q16 ({ base := 11, env := Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q18) (Tropic.fork q16 1 (fun h => q17) fun h => q14)) (Tropic.fork q16 3 (fun h => Tropic.Op.sub q16 q14 (Input.M z))
        (Tropic.fork q16 4 (fun h => Input.M z) fun h => Tropic.Op.sub q16 q17 (Input.M z))) }) 5 (Tropic.Op.sub q16 q17 (Input.M z)) 11 rfl rfl
      have q40 := fun (q38 : Tropic.Good q16 true true q17) => have q39 := (Tropic.Step.sign_zero q16 q17 (@And.left _ _ (@Input.g_size z)) q38 :); (Tropic.Step.cmp_z _ _ _ _ q19 q39 :)
      have q44 := Tropic.spot_intro q16 ({ base := 11, env := Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q18) (Tropic.fork q16 1 (fun h => q17) fun h => q14)) (Tropic.fork q16 3 (fun h => Tropic.Op.sub q16 q14 (Input.M z))
        (Tropic.fork q16 4 (fun h => Input.M z) fun h => Tropic.Op.sub q16 q17 (Input.M z))) }) 0 q18 11 rfl rfl
      have q47 := Tropic.spot_intro q16 ({ base := 11, env := Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q18) (Tropic.fork q16 1 (fun h => q17) fun h => q14)) (Tropic.fork q16 3 (fun h => Tropic.Op.sub q16 q14 (Input.M z))
        (Tropic.fork q16 4 (fun h => Input.M z) fun h => Tropic.Op.sub q16 q17 (Input.M z))) }) 1 q17 11 rfl rfl
      have q48 := Tropic.checked q16 ({ base := 11, env := Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q18) (Tropic.fork q16 1 (fun h => q17) fun h => q14)) (Tropic.fork q16 3 (fun h => Tropic.Op.sub q16 q14 (Input.M z))
        (Tropic.fork q16 4 (fun h => Input.M z) fun h => Tropic.Op.sub q16 q17 (Input.M z))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
      have q50 := fun (q12 : ¬q14 ≤ Input.M z) => have q33 := (fun (q31 : ¬Tropic.Good q16 true false (Tropic.Op.sub q16 q14 (Input.M z))) => q12 (@Iff.mpr _ _ (@Tropic.Op.leSub q16 q14 _) (@Tropic.Step.sign_cover q16 _ q31)) :);
        have q34 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q24 (Classical.byContradiction q33) :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 3)) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))
        (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q36 q35) :); have q42 := (fun (q23 : ¬Tropic.Cmp q16 (Tropic.Step.two q16) q17 q14) => have q30 := (Tropic.Lin.plus q16
        ({ base := 11, env := Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q18) (Tropic.fork q16 1 (fun h => q17) fun h => q14)) (Tropic.fork q16 3 (fun h => Tropic.Op.sub q16 q14 (Input.M z)) (Tropic.fork q16 4 (fun h => Input.M z)
        fun h => Tropic.Op.sub q16 q17 (Input.M z))) }) true q17 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))
        (Tropic.Lin.ofZero _ _ true q17 _ q29) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q26 q23) :); (Tropic.Lin.finish q16
        ({ base := 11, env := Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q18) (Tropic.fork q16 1 (fun h => q17) fun h => q14)) (Tropic.fork q16 3 (fun h => Tropic.Op.sub q16 q14 (Input.M z)) (Tropic.fork q16 4 (fun h => Input.M z)
        fun h => Tropic.Op.sub q16 q17 (Input.M z))) }) true q17 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q16 _ 1 q17 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot
        (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
        (Tropic.Lin.plus _ _ _ _ _ q30 _ q37) 0 (@Tropic.checked q16 _ _ 11 rfl rfl) q40 :) :); have q43 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) (Tropic.Step.cmp_z _ _ _ _ q19) :);
        have q45 := (Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ q44 (And.right (Input.sz_mod z a)) q43 (Tropic.Mag.rootMark q16 (Scale.v z.G)) :); have q46 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.weak q16 _ _ _ q17 _
        (@Tropic.spot_intro q16 _ 1 q17 11 rfl rfl) q14 _ q26 (Classical.byContradiction q42) (Tropic.Step.cmp_z _ _ _ _ q19) (@Tropic.Mag.twoMark q16 _)) :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ q47 q19 q22 _ q46 q48 :);
        (Tropic.Mag.finish _ _ q49 :)
      let q68 := Stage.rateRead (stage (pad a))
      let q69 := ieval q68 w
      have q70 := @internal_abs ℝ Real.linearOrder Real.instAddGroup q69
      have q78 := fun (q71 : ShelfModel.Stage) => have q76 := (fun (q72 : ShelfModel.Sample → ℝ) (q73 : Rep q71 q69 q72) => have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ q69 _ q72 (@Transfer.Prog.models_empty q71) q73 :);
        have q75 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q13 _ q74 (@Transfer.tr_std q71 Type ℝ) :); (Transfer.doneBase q71 _ q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q71 Type ℝ) q76 :)
      have q104 := fun (q82 : ShelfModel.Stage) => have q102 := (fun (q83 : ShelfModel.Sample → Frame) (q84 : Rep q82 z.f q83) => have q100 := (fun (q85 : Reidx q82) (q86 : (i : ShelfModel.Sample) → Shape (q83 (q85.run i)).g)
        (q87 : Rep q85.stage a.val q86) => have q88 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q83 (q85.run i)) (@Transfer.Prog.models_empty q85.stage) (Rep.reidx q84 q85) :);
        have q89 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ q86 q88 q87 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ q89 :); have q99 := (fun (q91 : Reidx q85.stage)
        (q92 : (i : ShelfModel.Sample) → Coin (q83 (q85.run (q91.run i))) (q86 (q91.run i))) (q93 : Rep q91.stage (Stamp.pad a) q92) => have q94 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q83 (q85.run
        (q91.run i))) (@Transfer.Prog.models_empty q91.stage) (Rep.reidx (Rep.reidx q84 q85) q91) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q86 (q91.run i)) q94
        (@Rep.reidx _ q9 _ a.val q86 q87 q91) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Coin ρ.1.2 ρ.2) (stamps a) _ (Stamp.pad a) _ q92 q95 q93 :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q95 :); have q98 := (@Transfer.Prog.fits q91.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Coin ρ.1.2 ρ.2) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ => Coin.batch ρ.2)
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (stamps a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
        (fixed Frame) Transfer.Prog.empty z.f) a.val) (Stamp.pad a)) (batches a) (fun i => ⟨⟨⟨PUnit.unit, q83 (q85.run (q91.run i))⟩, q86 (q91.run i)⟩, q92 i⟩) q96 q97 :); (Transfer.doneBase q91.stage _ q98 :) :); (Transfer.discharge _ _
        (stamps a) _ _ q90 q99 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType q82 _ _ _ _ (@Transfer.Prog.models_push q82 (PUnit.{1}) _ _ _ z.f _ q83 (@Transfer.Prog.models_empty q82) q84)) q100 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q82 (Type 2) Frame) q102 :)
      have q123 := Classical.byContradiction q50
      have q131 := fun (q105 : ShelfModel.Stage) => have q129 := (fun (q106 : ShelfModel.Sample → Frame) (q107 : Rep q105 z.f q106) => have q127 := (fun (q108 : Reidx q105) (q109 : (i : ShelfModel.Sample) → Shape (q106 (q108.run i)).g)
        (q110 : Rep q108.stage a.val q109) => have q111 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q106 (q108.run i)) (@Transfer.Prog.models_empty q108.stage) (Rep.reidx q107 q108) :);
        have q112 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ q109 q111 q110 :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z a.val) _ q112 :); have q114 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q13 _ q14 _ (fun i => Shape.vol (q109 i)) (@Transfer.Prog.models_empty q108.stage) q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ (Input.M z) _ (fun i => Nat.cast (q106 (q108.run i)).s.M) q114
        (@Transfer.Prog.rep_read _ _ _ _ _ q13 (Input.M._proof_1 z) _ q111) :); have q116 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q115 :); have q125 := (fun (q117 : Reidx q108.stage)
        (q118 : ∀ (i : ShelfModel.Sample), Shape.vol (q109 (q117.run i)) ≤ Nat.cast (q106 (q108.run (q117.run i))).s.M) => have q119 := (@Transfer.Prog.models_assumeProof q117.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
        Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M) (q14 ≤ Input.M z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val)
        (Classical.byContradiction q50) (fun i => ⟨⟨PUnit.unit, q106 (q108.run (q117.run i))⟩, q109 (q117.run i)⟩) q118 (@Transfer.Prog.models_push _ _ _ q9 _ a.val _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q107 q108) q117)) (@Rep.reidx _ q9 _ a.val q109 q110 q117)) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q106
        (q108.run (q117.run i))) (@Transfer.Prog.models_empty q117.stage) (Rep.reidx (Rep.reidx q107 q108) q117) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q109 (q117.run i)) q120
        (@Rep.reidx _ q9 _ a.val q109 q110 q117) :); have q122 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ q121 :); have q124 := (@Transfer.Prog.fits q117.stage
        ({ ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g // Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M }) (fun ρ => Coin ρ.1.1.2 ρ.1.2) (fun ρ => Coin.pad ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.assumeProof ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g)
        (fun ρ => Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M) (q14 ≤ Input.M z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
        (fixed Frame) Transfer.Prog.empty z.f) a.val) q123) (stamps a) (fun i => ⟨⟨⟨PUnit.unit, q106 (q108.run (q117.run i))⟩, q109 (q117.run i)⟩, q118 i⟩) q119 q122 :); (Transfer.doneBase q117.stage _ q124 :) :);
        (Transfer.dischargeProof _ _ _ (Classical.byContradiction q50) _ q116 q125 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType q105 _ _ _ _ (@Transfer.Prog.models_push q105 (PUnit.{1}) _ _ _ z.f _ q106
        (@Transfer.Prog.models_empty q105) q107)) q127 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q105 (Type 2) Frame) q129 :)
      have q157 := @Subtype.property ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M)
      have q174 := fun (q1 : ShelfModel.Stage) => have q172 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q170 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q168 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q6.run i))).g) (q8 : Rep q6.stage a.val q7) => have q166 := (fun (q10 : Reidx q6.stage) (q11 : ∀ (i : ShelfModel.Sample), q7 (q10.run i) = q7
        (q10.run i)) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q10) :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q7 (q10.run i)) q51 (@Rep.reidx _ q9 _ a.val q7 q8 q10) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z a.val) _ q52 :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ q14 _ (fun i => Shape.vol (q7 (q10.run i))) (@Transfer.Prog.models_empty q10.stage) q53 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.M._proof_1 z) _ q51 :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ (Input.M z) _ (fun i => Nat.cast (q2 (q4.run (q6.run (q10.run i)))).s.M) q54 q55 :); have q57 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q56 :);
        have q164 := (fun (q58 : Reidx q10.stage) (q59 : ∀ (i : ShelfModel.Sample), Shape.vol (q7 (q10.run (q58.run i))) ≤ Nat.cast (q2 (q4.run (q6.run (q10.run (q58.run i))))).s.M) => have q60 := (Transfer.Prog.rep_read _ _ _ _ _
        (Input.vol._proof_1 z a.val) _ (@Transfer.Prog.models_push _ _ _ q9 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q58.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q6) q10) q58)) (@Rep.reidx _ q9 _ a.val _ (@Rep.reidx _ q9 _ a.val q7 q8 q10) q58)) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ q14 _ (fun i => Shape.vol (q7 (q10.run (q58.run i))))
        (@Transfer.Prog.models_empty q58.stage) q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ (Input.M z) _ (fun i => Nat.cast (q2 (q4.run (q6.run (q10.run (q58.run i))))).s.M) q61
        (@Transfer.Prog.rep_read _ _ _ _ _ q13 (Input.M._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q58.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q6) q10) q58))) :); have q63 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q62 :); have q162 := (fun (q64 : Reidx q58.stage) (q65 : ∀ (i : ShelfModel.Sample), Shape.vol (q7 (q10.run (q58.run
        (q64.run i)))) ≤ Nat.cast (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).s.M) => have q79 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q10.run (q58.run (q64.run i))))))
        (@Transfer.Prog.models_empty q64.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q10) q58) q64) :); have q80 := (Rep.reidx (@Rep.reidx _ q9 _ a.val _
        (@Rep.reidx _ q9 _ a.val q7 q8 q10) q58) q64 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q7 (q10.run (q58.run (q64.run i)))) q79 q80 :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q131) _ (@Transfer.Prog.models_assumeProof _ _ _ _ _ q123 _ q65 q81) :); have q133 := (@Transfer.Prog.models_push q64.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (stamps a)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) (Stamp.pad a) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q6.run (q10.run
        (q58.run (q64.run i)))))⟩, q7 (q10.run (q58.run (q64.run i)))⟩) (fun (i : ShelfModel.Sample) => @Coin.pad (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))) (q7 (q10.run (q58.run (q64.run i)))) ((@Subtype.mk (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) => @LE.le Real Real.instLE (@Shape.vol ρ.1.2.g ρ.2) (@Nat.cast Real Real.instNatCast ρ.1.2.s.M)) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) PUnit.unit (q2 (@Reidx.run q1 q4 (@Reidx.run (@Reidx.stage q1 q4) q6 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q6) q10 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58) q64 i))))))) (q7 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q6) q10
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58) q64 i))))) (q65 i)).2)) q81 q132 :);
        have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q104) _ q133 :); have q135 := (@Transfer.Prog.models_push q64.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2)
        (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) (pad a) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q6.run
        (q10.run (q58.run (q64.run i)))))⟩, q7 (q10.run (q58.run (q64.run i)))⟩) (fun (i : ShelfModel.Sample) => @Coin.batch (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))) (q7 (q10.run (q58.run (q64.run i)))) (@Coin.pad (q2 (q4.run
        (q6.run (q10.run (q58.run (q64.run i)))))) (q7 (q10.run (q58.run (q64.run i)))) ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) => @LE.le Real Real.instLE (@Shape.vol ρ.1.2.g ρ.2) (@Nat.cast Real Real.instNatCast ρ.1.2.s.M))
        (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) PUnit.unit (q2 (@Reidx.run q1 q4 (@Reidx.run
        (@Reidx.stage q1 q4) q6 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q6) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q4) q6) q10) q58) q64 i))))))) (q7 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q6) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58) q64 i))))) (q65 i)).2))) q81 q134 :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a (pad a)) _ q135 :); have q137 := (@Transfer.Prog.models_push q64.stage
        ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage (pad a)) (fun i => ⟨PUnit.unit, q2 (q4.run
        (q6.run (q10.run (q58.run (q64.run i)))))⟩) (fun (i : ShelfModel.Sample) => @Bundle.ctx ((q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).g) (q7 (q10.run (q58.run (q64.run i)))) (Catalog.tokens (q2 (q4.run (q6.run (q10.run
        (q58.run (q64.run i)))))).C) (@Coin.batch (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))) (q7 (q10.run (q58.run (q64.run i)))) (@Coin.pad (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))) (q7 (q10.run (q58.run
        (q64.run i)))) ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) => @LE.le Real Real.instLE (@Shape.vol ρ.1.2.g ρ.2) (@Nat.cast Real Real.instNatCast ρ.1.2.s.M)) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) PUnit.unit (q2 (@Reidx.run q1 q4 (@Reidx.run (@Reidx.stage q1 q4) q6 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q4) q6) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58) q64 i))))))) (q7 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q4) q6) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58) q64 i)))))
        (q65 i)).2)))) q79 q136 :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.rateRead._proof_1 z (stage (pad a))) _ q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _
        (fun i => Oracle.World) (@Transfer.Prog.models_empty q64.stage) (@Transfer.tr_std q64.stage Type Oracle.World) :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ (fun i => ℝ) q139
        (@Transfer.tr_std q64.stage Type ℝ) :); have q141 := (@Transfer.Prog.models_push q64.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr Oracle.Worlds q13) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q13) q68 (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun (i : ShelfModel.Sample) =>
        fun (x72 : Oracle.World) => @Finset.sum (@SlotList.I (Catalog.Slot (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) (@Ctx.toSlotList (Catalog.Slot (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run
        (q64.run i)))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) (@Bundle.ctx ((q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).g) (q7 (q10.run (q58.run (q64.run i))))
        (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C) (@Coin.batch (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))) (q7 (q10.run (q58.run (q64.run i)))) (@Coin.pad (q2 (q4.run (q6.run (q10.run (q58.run
        (q64.run i)))))) (q7 (q10.run (q58.run (q64.run i)))) ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) => @LE.le Real Real.instLE (@Shape.vol ρ.1.2.g ρ.2) (@Nat.cast Real Real.instNatCast ρ.1.2.s.M)) (@Sigma.mk
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) PUnit.unit (q2 (@Reidx.run q1 q4 (@Reidx.run
        (@Reidx.stage q1 q4) q6 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q6) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q4) q6) q10) q58) q64 i))))))) (q7 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q6) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58) q64 i))))) (q65 i)).2)))))) ℝ _ Finset.univ (fun (x73 : @SlotList.I (Catalog.Slot (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) (@Ctx.toSlotList
        (Catalog.Slot (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) (@Bundle.ctx ((q2 (q4.run (q6.run (q10.run (q58.run
        (q64.run i)))))).g) (q7 (q10.run (q58.run (q64.run i)))) (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C) (@Coin.batch (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))) (q7 (q10.run (q58.run
        (q64.run i)))) (@Coin.pad (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))) (q7 (q10.run (q58.run (q64.run i)))) ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) => @LE.le Real Real.instLE (@Shape.vol ρ.1.2.g ρ.2)
        (@Nat.cast Real Real.instNatCast ρ.1.2.s.M)) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Frame) PUnit.unit (q2 (@Reidx.run q1 q4 (@Reidx.run (@Reidx.stage q1 q4) q6 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q6) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58) q64 i))))))) (q7 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q6) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58) q64 i))))) (q65 i)).2)))))) => @Db.rate (Catalog.Slot (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) (Catalog.Sym
        (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) ((q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).K) ((q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).reader.table x72) (@SlotList.slot
        (Catalog.Slot (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) (@Ctx.toSlotList (Catalog.Slot (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) (Catalog.Sym (Catalog.tokens (q2
        (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) (@Bundle.ctx ((q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).g) (q7 (q10.run (q58.run (q64.run i)))) (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run
        (q64.run i)))))).C) (@Coin.batch (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))) (q7 (q10.run (q58.run (q64.run i)))) (@Coin.pad (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))) (q7 (q10.run (q58.run (q64.run i))))
        ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) => @LE.le Real Real.instLE (@Shape.vol ρ.1.2.g ρ.2) (@Nat.cast Real Real.instNatCast ρ.1.2.s.M)) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) PUnit.unit (q2 (@Reidx.run q1 q4 (@Reidx.run (@Reidx.stage q1 q4) q6 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q4) q6) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58) q64 i))))))) (q7 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q4) q6) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58) q64 i)))))
        (q65 i)).2))))) x73))) q140 q138 :); have q147 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (Input.M z)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q13 _ _ _ _ (@Transfer.Prog.models_empty q64.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q13 (Input.M._proof_1 z) _ q79)) :); have q160 := (fun (q66 : ShelfModel.Sample → Oracle.World) (q67 : Rep q64.stage w q66) => have q142 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) Oracle.Worlds _ w _ q66 q141 q67 :); have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds q13 q68 w) _ q142 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ q69 _ (fun
        (i : ShelfModel.Sample) => @Finset.sum (@SlotList.I (Catalog.Slot (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) (@Ctx.toSlotList (Catalog.Slot (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run
        (q64.run i)))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) (@Bundle.ctx ((q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).g) (q7 (q10.run (q58.run (q64.run i))))
        (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C) (@Coin.batch (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))) (q7 (q10.run (q58.run (q64.run i)))) (@Coin.pad (q2 (q4.run (q6.run (q10.run (q58.run
        (q64.run i)))))) (q7 (q10.run (q58.run (q64.run i)))) ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) => @LE.le Real Real.instLE (@Shape.vol ρ.1.2.g ρ.2) (@Nat.cast Real Real.instNatCast ρ.1.2.s.M)) (@Sigma.mk
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) PUnit.unit (q2 (@Reidx.run q1 q4 (@Reidx.run
        (@Reidx.stage q1 q4) q6 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q6) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q4) q6) q10) q58) q64 i))))))) (q7 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q6) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58) q64 i))))) (q65 i)).2)))))) ℝ _ Finset.univ (fun (x79 : @SlotList.I (Catalog.Slot (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) (@Ctx.toSlotList
        (Catalog.Slot (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) (@Bundle.ctx ((q2 (q4.run (q6.run (q10.run (q58.run
        (q64.run i)))))).g) (q7 (q10.run (q58.run (q64.run i)))) (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C) (@Coin.batch (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))) (q7 (q10.run (q58.run
        (q64.run i)))) (@Coin.pad (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))) (q7 (q10.run (q58.run (q64.run i)))) ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) => @LE.le Real Real.instLE (@Shape.vol ρ.1.2.g ρ.2)
        (@Nat.cast Real Real.instNatCast ρ.1.2.s.M)) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Frame) PUnit.unit (q2 (@Reidx.run q1 q4 (@Reidx.run (@Reidx.stage q1 q4) q6 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q6) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58) q64 i))))))) (q7 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q6) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58) q64 i))))) (q65 i)).2)))))) => @Db.rate (Catalog.Slot (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) (Catalog.Sym
        (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) ((q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).K) ((q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).reader.table (q66 i)) (@SlotList.slot
        (Catalog.Slot (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) (@Ctx.toSlotList (Catalog.Slot (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) (Catalog.Sym (Catalog.tokens (q2
        (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) (@Bundle.ctx ((q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).g) (q7 (q10.run (q58.run (q64.run i)))) (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run
        (q64.run i)))))).C) (@Coin.batch (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))) (q7 (q10.run (q58.run (q64.run i)))) (@Coin.pad (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))) (q7 (q10.run (q58.run (q64.run i))))
        ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) => @LE.le Real Real.instLE (@Shape.vol ρ.1.2.g ρ.2) (@Nat.cast Real Real.instNatCast ρ.1.2.s.M)) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) PUnit.unit (q2 (@Reidx.run q1 q4 (@Reidx.run (@Reidx.stage q1 q4) q6 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q4) q6) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58) q64 i))))))) (q7 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q4) q6) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58) q64 i)))))
        (q65 i)).2))))) x79))) (@Transfer.Prog.models_empty q64.stage) q143 :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q78) _ q144 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ (|q69|) _
        (fun (i : ShelfModel.Sample) => @abs ℝ _ _ (@Finset.sum (@SlotList.I (Catalog.Slot (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) (@Ctx.toSlotList (Catalog.Slot (Catalog.tokens (q2 (q4.run (q6.run
        (q10.run (q58.run (q64.run i)))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) (@Bundle.ctx ((q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).g) (q7 (q10.run (q58.run
        (q64.run i)))) (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C) (@Coin.batch (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))) (q7 (q10.run (q58.run (q64.run i)))) (@Coin.pad (q2 (q4.run (q6.run
        (q10.run (q58.run (q64.run i)))))) (q7 (q10.run (q58.run (q64.run i)))) ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) => @LE.le Real Real.instLE (@Shape.vol ρ.1.2.g ρ.2) (@Nat.cast Real Real.instNatCast ρ.1.2.s.M)) (@Sigma.mk
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) PUnit.unit (q2 (@Reidx.run q1 q4 (@Reidx.run
        (@Reidx.stage q1 q4) q6 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q6) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q4) q6) q10) q58) q64 i))))))) (q7 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q6) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58) q64 i))))) (q65 i)).2)))))) ℝ _ Finset.univ (fun (x81 : @SlotList.I (Catalog.Slot (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) (@Ctx.toSlotList
        (Catalog.Slot (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) (@Bundle.ctx ((q2 (q4.run (q6.run (q10.run (q58.run
        (q64.run i)))))).g) (q7 (q10.run (q58.run (q64.run i)))) (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C) (@Coin.batch (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))) (q7 (q10.run (q58.run
        (q64.run i)))) (@Coin.pad (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))) (q7 (q10.run (q58.run (q64.run i)))) ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) => @LE.le Real Real.instLE (@Shape.vol ρ.1.2.g ρ.2)
        (@Nat.cast Real Real.instNatCast ρ.1.2.s.M)) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Frame) PUnit.unit (q2 (@Reidx.run q1 q4 (@Reidx.run (@Reidx.stage q1 q4) q6 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q6) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58) q64 i))))))) (q7 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q6) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58) q64 i))))) (q65 i)).2)))))) => @Db.rate (Catalog.Slot (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) (Catalog.Sym
        (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) ((q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).K) ((q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).reader.table (q66 i)) (@SlotList.slot
        (Catalog.Slot (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) (@Ctx.toSlotList (Catalog.Slot (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) (Catalog.Sym (Catalog.tokens (q2
        (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).C)) (@Bundle.ctx ((q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))).g) (q7 (q10.run (q58.run (q64.run i)))) (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q58.run
        (q64.run i)))))).C) (@Coin.batch (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))) (q7 (q10.run (q58.run (q64.run i)))) (@Coin.pad (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))) (q7 (q10.run (q58.run (q64.run i))))
        ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) => @LE.le Real Real.instLE (@Shape.vol ρ.1.2.g ρ.2) (@Nat.cast Real Real.instNatCast ρ.1.2.s.M)) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) PUnit.unit (q2 (@Reidx.run q1 q4 (@Reidx.run (@Reidx.stage q1 q4) q6 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q4) q6) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58) q64 i))))))) (q7 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q4) q6) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q4) q6) q10) q58) q64 i)))))
        (q65 i)).2))))) x81)))) (@Transfer.Prog.models_empty q64.stage) (Transfer.rep_rewrite _ _ _ q70 _ _ q145) :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ ((Input.M z)⁻¹) _ (fun i => (Nat.cast (q2 (q4.run (q6.run
        (q10.run (q58.run (q64.run i)))))).s.M)⁻¹) q146 q147 :); have q149 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q148 :);
        have q158 : (∀ (q150 : ShelfModel.Sample), |∑ i, Db.rate ((q2 (q4.run (q6.run (q10.run (q58.run (q64.run q150)))))).reader.table (q66 q150)) ((Bundle.ctx (Coin.batch (Coin.pad (q2 (q4.run (q6.run (q10.run (q58.run
          (q64.run q150)))))) (q7 (q10.run (q58.run (q64.run q150)))) (q157 ⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q10.run (q58.run (q64.run q150)))))⟩, q7 (q10.run (q58.run (q64.run q150)))⟩, q65 q150⟩)))).slot i)| ≤ (Nat.cast (q2 (q4.run
          (q6.run (q10.run (q58.run (q64.run q150)))))).s.M)⁻¹) := (fun (q150 : ShelfModel.Sample) => let q151 := (q2 (q4.run (q6.run (q10.run (q58.run (q64.run q150))))) :); have q152 := (@Coin.total q151 (q7 (q10.run (q58.run
        (q64.run q150)))) (Coin.pad q151 (q7 (q10.run (q58.run (q64.run q150)))) (q59 (q64.run q150))) (Db.rkey (q151.reader.table (q66 q150))) :); have q153 := (@congrArg _ Prop _ _ (fun _a => |_a| ≤ (Nat.cast q151.s.M)⁻¹) q152 :);
        have q154 := (Coin.rate_pad _ _ (q59 (q64.run q150)) (q66 q150) :); have q155 := (@Subtype.property ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M) (⟨⟨⟨PUnit.unit, q151⟩, q7 (q10.run
        (q58.run (q64.run q150)))⟩, q65 q150⟩) :); (@_root_.id (|∑ i, Db.rate (q151.reader.table (q66 q150)) ((Bundle.ctx (Coin.batch (Coin.pad q151 (q7 (q10.run (q58.run (q64.run q150)))) q155))).slot i)| ≤ (Nat.cast q151.s.M)⁻¹) (Eq.mpr
        (_root_.id q153) q154) :) :); (Transfer.doneBase q64.stage _ (Transfer.finish _ _ q149 q158) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64.stage Type Oracle.World) q160 :) :); (Transfer.dischargeProof _ _ _
        (_root_.id (Classical.byContradiction q50)) _ q63 q162 :) :); (Transfer.dischargeProof _ _ _ (Classical.byContradiction q50) _ q57 q164 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ q9 _ _ _ q7 q7 q8 q8) q166 :) :);
        (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q168 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q170 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q172 :)
      exact q0 (Transfer.doneClose _ _ q174)); intro this)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.v z.G
   let q3 := ieval (Stage.rateRead (stage (pad a))) w
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Input.Gbig z
   let q7 := Tropic.Step.one q5
   have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q2 q6 q7) (@Iff.refl _) (And.left (@And.right _ _ (@Input.g_size z)))
   have q11 := fun (q9 : Tropic.Good q5 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q9)
   let q12 := q3 - 0
   let q13 := Tropic.Op.sub q5 |q3| (Input.M z)⁻¹
   let q14 := Tropic.Op.sub q5 |q3| (Tropic.Op.neg q5 q3)
   let q15 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q6) fun h => q12)) (Tropic.fork q5 3 (fun h => Input.M z) (Tropic.fork q5 4 (fun h =>
                                      (Input.M z)⁻¹) fun h => q13))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Op.sub q5 q6 (Input.M z)) (Tropic.fork q5 7 (fun h => Tropic.Step.zero q5) fun h => q3)) (Tropic.fork q5 10
     (Tropic.fork q5 9 (fun h => Tropic.Op.neg q5 q3) fun h => q14) (Tropic.fork q5 11 (fun h => |q3|) fun h => Tropic.Op.sub q5 |q3| q3))) }
   have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q15 0 q7 23 rfl rfl)
   have q17 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q2 _ q16) 2
   have q21 := Tropic.spot_intro q5 q15 3 (Input.M z) 23 rfl rfl
   have q22 := Tropic.spot_intro q5 q15 4 ((Input.M z)⁻¹) 23 rfl rfl
   have q24 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q6 (Input.M z))) (Tropic.Op.leSub q5 q6 (Input.M z)) (And.right (@And.right _ _ (@Input.g_size z)))
   have q25 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro q5 q15 6 _ 23 rfl rfl) q24
   have q30 := fun (q28 : Tropic.Good q5 true true q6) => have q29 := (Tropic.Step.sign_zero q5 q6 (@And.left _ _ (@Input.g_size z)) q28 :); (Tropic.Step.cmp_z _ _ _ _ q8 q29 :)
   have q32 := fun (q23 : ¬Tropic.Promo q5 true q6 (Input.M z)) => have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q21 q23) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 6))) q25 :); have q27 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q15 _ q6 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 6 _ 23 rfl rfl) _ _ q21 q6 _ (Tropic.spot_intro q5 q15 1 q6 23 rfl rfl)
     (@Tropic.Op.subRow q5 q6 _))) _ q26 :); (Tropic.Lin.finish q5 q15 true q6 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q5 q15 1 q6 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) q27 0 (@Tropic.checked q5 q15 _ 23 rfl rfl) q30 :)
   have q33 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q32)
   let q34 := Tropic.Step.two q5
   have q35 := Tropic.Step.cmp_link _ q34 _ _ q33 (Tropic.Step.cmp_z _ _ _ _ q8)
   have q36 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q21 _ _ q22 rfl q35)
   have q37 := Tropic.Mag.ofUnit _ _ q2 _ q36
   have q39 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q5 q15 1 q6 23 rfl rfl) _ _ q21 q33 (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q5 q2)
   have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q12 _ (Tropic.spot_intro q5 q15 2 q12 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 7 _ 23 rfl rfl) q3 _ (@Tropic.spot_intro q5 q15 8 q3 23 rfl rfl)
     (@Tropic.Op.subRow q5 q3 _))) _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 9 _ 23 rfl rfl) q3 _ (@Tropic.spot_intro q5 q15 8 q3 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 7 _ 23 rfl rfl)
     (@Tropic.Op.negRow q5 q3)))
   have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q15 q14 _ (@Tropic.spot_intro q5 q15 10 q14 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 9 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 11 _ 23 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _
     (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q13 _ (Tropic.spot_intro q5 q15 5 q13 23 rfl rfl) _ _ q22 _ _ (@Tropic.spot_intro q5 q15 11 _ 23 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
   have q43 := Tropic.Lin.ofZero _ _ false q12 _ (Tropic.Lin.rzPlus _ _ _ q41 _ q42)
   have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 9 _ 23 rfl rfl) q3 _ (@Tropic.spot_intro q5 q15 8 q3 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 7 _ 23 rfl rfl) (@Tropic.Op.negRow q5 q3)) _
     (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 12 _ 23 rfl rfl) q3 _ (@Tropic.spot_intro q5 q15 8 q3 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 11 _ 23 rfl rfl) (@Tropic.Op.subRow q5 _ q3)))
   have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q14 _ (Tropic.spot_intro q5 q15 10 q14 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 9 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 11 _ 23 rfl rfl)
     (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.rzTimes q5 q15 _ (@Tropic.Lin.radd q5 q15 q13 _ (Tropic.spot_intro q5 q15 5 q13 23 rfl rfl) _ _ q22 _ _ (@Tropic.spot_intro q5 q15 11 _ 23 rfl rfl) (@Tropic.Op.subRow q5 _ _)) 2)
   have q50 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q48 _ q49)
   have q51 := Tropic.spot_intro q5 q15 7 (Tropic.Step.zero q5) 23 rfl rfl
   have q52 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
   have q53 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ q51 (Tropic.Step.of_zero _ _ false q52)
   have q54 := Tropic.Lin.plus _ _ _ _ _ q50 (Tropic.Pack.spot (Nat.pow 23 7)) q53
   have q56 := @Iff.mp _ (Tropic.Good q5 true true q13) (Tropic.Op.leSub q5 (|q3|) ((Input.M z)⁻¹)) this
   have q57 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q5 q15 5 q13 23 rfl rfl) q56
   have q58 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q57 2
   have q59 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q5 q15 12 _ 23 rfl rfl) (@Tropic.Op.maxX q5 q3 _)
   have q82 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q5 q15 10 q14 23 rfl rfl) (@Tropic.Op.maxY q5 q3 _)
   have q85 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q5 q15 12 _ 23 rfl rfl) (@Tropic.Op.maxX q5 q3 _)
   have q87 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ q51 (Tropic.Step.of_zero _ _ false q52)
   have q88 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q15 _ q13 _ (Tropic.Lin.rzPlus _ _ _ q48 _ q49)) (Tropic.Pack.spot (Nat.pow 23 7)) q87
   have q97 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 23 0)) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot
     (Nat.pow 23 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))))) 23 rfl rfl
   have q99 := fun (q1 : ¬AlmostEq q2 q3 0) => have q19 := (fun (q18 : ¬Tropic.Cmp q5 q2 q7 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q7 23 rfl rfl) _ _
     (Tropic.spot_intro q5 q15 2 q12 23 rfl rfl) (Classical.byContradiction q19) q11 (Tropic.Mag.rootMark q5 q2) :); have q38 := (Tropic.Mag.plus _ _ _ _ q17 _ (Tropic.Mag.plus _ _ _ _ q20 _ q37) :);
     have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q11 :); have q69 := (fun (q44 : Tropic.Cmp q5 q34 q12 q14) => have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 2 q12 23 rfl rfl) _ _
     (Tropic.spot_intro q5 q15 10 q14 23 rfl rfl) q44 q45 (Tropic.Mag.twoMark q5 q2) :); have q63 := (fun (q61 : Tropic.Good q5 true true q14) => have q62 := (Tropic.Step.sign_zero _ q14 (@Tropic.Op.maxY q5 q3 _) q61 :);
     (Tropic.Step.cmp_link _ _ _ _ q44 q45 q62 :) :); have q65 := (fun (q47 : ¬Tropic.Cmp q5 q34 q14 (Input.M z)⁻¹) => have q55 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))
     (Tropic.Lin.ofSmall _ _ true _ true _ _ q22 q47) 2 :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 12)) q59 _ (Tropic.Lin.plus _ _ _ _ _ q55 _ q58) :); (Tropic.Lin.finish q5 q15 true q14 true (Tropic.Pack.spot
     (Nat.pow 23 10)) (Tropic.spot_intro q5 q15 10 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot
     (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))))
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) 2))) (Tropic.Pack.spot (Nat.pow 23 7)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) 2))))
     (Tropic.Lin.plus _ _ _ _ _ q54 _ q60) 0 (@Tropic.checked q5 q15 _ 23 rfl rfl) q63 :) :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 10 q14 23 rfl rfl) _ _ q22 (Classical.byContradiction q65)
     (Tropic.Step.cmp_link _ _ _ _ q44 q45) (Tropic.Mag.twoMark q5 q2) :); have q67 := (Tropic.Mag.plus _ _ _ _ q39 _ (Tropic.Mag.plus _ _ _ _ q46 _ q66) :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q15 0 q7 23 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q6 23 rfl rfl) q8 q11 _ (Tropic.Mag.plus _ _ _ _ q38 _ q67) (@Tropic.checked q5 q15 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :) :);
     have q70 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q15 10 q14 23 rfl rfl) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ _ q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q70 :); have q75 := (fun
     (q72 : Tropic.Cmp q5 q34 q12 (Input.M z)⁻¹) => have q73 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q15 q2 _ q17 _ q20) _ (@Tropic.Mag.plus q5 q15 q2 _ q37 _ (@Tropic.Mag.plus q5 q15 q2 _ q39 _
     (@Tropic.Mag.weak q5 q15 q2 q34 q12 _ (Tropic.spot_intro q5 q15 2 q12 23 rfl rfl) _ _ q22 q72 q45 (Tropic.Mag.twoMark q5 q2)))) :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q7 23 rfl rfl) _ _
     (Tropic.spot_intro q5 q15 1 q6 23 rfl rfl) q8 q11 _ q73 (@Tropic.checked q5 q15 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q74 :) :); have q79 := (fun (q40 : ¬Tropic.Cmp q5 q34 q12 q13) =>
     have q76 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q15 5 q13 23 rfl rfl) q40 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q22 q75)
     (Tropic.Pack.spot (Nat.pow 23 5)) q76 :); (Tropic.Lin.finish q5 q15 false q12 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q5 q15 2 q12 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot
     (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 11))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Lin.plus _ _ _ _ _ q71 _ q77) 0
     (@Tropic.checked q5 q15 _ 23 rfl rfl) q45 :) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 2 q12 23 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q13 23 rfl rfl) (Classical.byContradiction q79) q45
     (Tropic.Mag.twoMark q5 q2) :); have q91 := (fun (q89 : Tropic.Good q5 true false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q79) q45 (Tropic.Step.sign_zero _ _ q89 q56) :); have q93 := (fun
     (q81 : ¬Tropic.Cmp q5 q34 q13 (Input.M z)⁻¹) => have q83 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q22 q81) 2 :); have q84 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 23 10)) q82 _ q83 :); have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 12)) q85 _ q84 :); (Tropic.Lin.finish q5 q15 true q13 false (Tropic.Pack.spot (Nat.pow 23 5))
     (Tropic.spot_intro q5 q15 5 q13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) 2))) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q88 _ q86) 1 (@Tropic.checked q5 q15 _ 23 rfl rfl) q91 :) :);
     have q94 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q79) q45 :); have q95 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 5 q13 23 rfl rfl) _ _ q22 (Classical.byContradiction q93) q94
     (Tropic.Mag.twoMark q5 q2) :); have q96 := (Tropic.Mag.plus _ _ _ _ q39 _ (Tropic.Mag.plus _ _ _ _ q80 _ q95) :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q7 23 rfl rfl) _ _
     (Tropic.spot_intro q5 q15 1 q6 23 rfl rfl) q8 q11 _ (Tropic.Mag.plus _ _ _ _ q38 _ q96) q97 :); (Tropic.Mag.finish _ _ q98 :)
   exact Classical.byContradiction q99)

@[simp] theorem pane_pad (ω : Oracle.Eye) (v : Mode z) :
    (pad a).pane ω v (pad_ready _) = ⊥ := by
  rw [← HX.Zone.dim_eq_zero, pane_dim,rate_pad,mul_zero]

@[simp] theorem sale_pad (ω : Oracle.Eye) :
    (pad a).sale ω (pad_ready _) = ⊥ := pane_pad ..

@[simp] theorem zone_pad : (pad a).zone (pad_ready _) = ⊥ := sale_pad ..
