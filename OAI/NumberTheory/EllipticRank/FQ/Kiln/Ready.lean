-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Split
public import OAI.NumberTheory.EllipticRank.Inv.API.Mix

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

/-- Shadow: max depth. -/
def dmax (F : Frame) (l : SlotList F.C.Tok) : ℝ := (Finset.univ.sup (fun i => (l.slot i).depth) : ℕ)

theorem dmax_le (F : Frame) (l : SlotList F.C.Tok) {d : ℝ} :
    dmax F l ≤ d ↔ 0 ≤ d ∧ ∀ i, ((l.slot i).depth : ℝ) ≤ d := by
  unfold dmax
  constructor
  · intro h
    exact ⟨(Nat.cast_nonneg _).trans h,fun i => le_trans (Nat.cast_le.mpr
      (Finset.le_sup (f := fun j => (l.slot j).depth) (Finset.mem_univ i))) h⟩
  · intro ⟨h,g⟩
    rw [← Nat.le_floor_iff h]
    exact Finset.sup_le fun i _ => (Nat.le_floor_iff h).mpr (g i)

namespace Batch
variable (x : Batch a)

def count : ℝˢ := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (fun ρ => ℝ) (fun ρ => Nat.cast (SlotList.size (delta% ρ.2).l))
  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g)
  (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) x) (fixed ℝ) (by
                      (set_option backward.isDefEq.respectTransparency false in
                       have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q18 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
                         (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                         have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :);
                         have q17 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _
                         (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
                         (Input.shapes z) _ a.val _ (fun i => q5 (q10.run i)) q13 (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2)
                         (batches a) _ x _ q11 q14 q12 :); have q16 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (SlotList.size ρ.2.l)) _ (fixed ℝ) _ q15 (@Transfer.tr_std q10.stage Type ℝ) :);
                         (Transfer.doneBase q10.stage _ q16 :) :); (Transfer.discharge _ _ (batches a) _ _ q9 q17 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                         (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q20 :)
                       exact Transfer.doneClose _ _ q22))
def depth : ℝˢ := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (fun ρ => ℝ) (fun ρ => dmax (delta% (delta% (delta% ρ.1).1).2)
  (delta% ρ.2).l) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape
  (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) x) (fixed ℝ) (by
                      (set_option backward.isDefEq.respectTransparency false in
                       have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q18 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
                         (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                         have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :);
                         have q17 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _
                         (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
                         (Input.shapes z) _ a.val _ (fun i => q5 (q10.run i)) q13 (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2)
                         (batches a) _ x _ q11 q14 q12 :); have q16 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => dmax ρ.1.1.2 ρ.2.l) _ (fixed ℝ) _ q15 (@Transfer.tr_std q10.stage Type ℝ) :); (Transfer.doneBase q10.stage _ q16 :) :);
                         (Transfer.discharge _ _ (batches a) _ _ q9 q17 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                         (@Transfer.Prog.models_empty q1) q3)) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q20 :)
                       exact Transfer.doneClose _ _ q22))
def Fits := Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (fun ρ => SlotList.All (delta% ρ.2).l (Catalog.Tok.Fits
  (delta% (delta% (delta% ρ.1).1).2).s.M)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (batches a) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) x)

def tok (i : x.stage.idx) : Tok z := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) × (Bundle.ctx (delta% ρ.2)).I) (fun ρ =>
  (Catalog.tokens (delta% (delta% (delta% (delta% ρ.1).1).1).2).C).Key) (fun ρ => (delta% (delta% ρ.1).2).l.slot (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens
  (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (fun ρ => (Bundle.ctx (delta% ρ.2)).I) (Stage.idx (stage x)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C)
  (delta% ρ.2)) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) x) i)
  (toks z) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q29 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2
                                            (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                            (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
                                            (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :); have q28 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i)))
                                            (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
                                            (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ q11 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q13
                                            (@Rep.reidx _ _ _ a.val q5 q6 q10)) q12) :); have q15 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z)
                                            (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run i))⟩) (fun i => Bundle.ctx (q11 i)) q13 q14 :);
                                            have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q15 :); have q26 := (fun (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → (Bundle.ctx (q11 (q17.run i))).I)
                                            (q19 : Rep q17.stage i q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage)
                                            (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run (q17.run i))) q20
                                            (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q10) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q11
                                            (q17.run i)) q21 (Rep.reidx q12 q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => (Bundle.ctx ρ.2).I) (Stage.idx (stage x)) _ i _ q18 q22 q19 :);
                                            have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Catalog.Tok ρ.2.C) _ _ q20 :); have q25 := (@Transfer.Prog.fits q17.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
                                            (Catalog.tokens ρ.1.2.C) ρ.2) × (Bundle.ctx ρ.2).I) (fun ρ => (Catalog.tokens ρ.1.1.1.2.C).Key) (fun ρ => ρ.1.2.l.slot ρ.2) (Transfer.Prog.push
                                            ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => (Bundle.ctx ρ.2).I) (Stage.idx (stage x)) (Transfer.Prog.push
                                            ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z)
                                            (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) i) (toks z) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q17.run i)))⟩, q5 (q10.run
                                            (q17.run i))⟩, q11 (q17.run i)⟩, q18 i⟩) q23 q24 :); (Transfer.doneBase q17.stage _ q25 :) :); (Transfer.discharge _ _ (Stage.idx (stage x)) _ _ q16 q26 :) :); (Transfer.discharge _ _
                                            (batches a) _ _ q9 q28 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                            (@Transfer.Prog.models_empty q1) q3)) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q31 :)
                                          exact Transfer.doneClose _ _ q33))

theorem count_eq : x.count = hcard x.stage.idx := by
  (suffices q0 : ∀ (capture : Frame), ∀ (x5 : Shape capture.g), ∀ (x6 : Bundle (Catalog.tokens capture.C) x5), @Eq ℝ (Nat.cast (SlotList.size x6.l)) (Nat.cast (Nat.card (Bundle.ctx x6).I)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q34 := fun (q13 : ShelfModel.Stage) => have q32 := (fun (q14 : ShelfModel.Sample → Frame) (q15 : Rep q13 z.f q14) => have q30 := (fun (q16 : Reidx q13) (q17 : (i : ShelfModel.Sample) → Shape (q14 (q16.run i)).g)
        (q18 : Rep q16.stage a.val q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q14 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q15 q16) :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q17 q19 q18 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q20 :); have q29 := (fun
        (q22 : Reidx q16.stage) (q23 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q14 (q16.run (q22.run i))).C) (q17 (q22.run i))) (q24 : Rep q22.stage x q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q14 (q16.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q15 q16) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _
        (fun i => q17 (q22.run i)) q25 (@Rep.reidx _ _ _ a.val q17 q18 q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ q23 q26 q24 :); have q28 := (Transfer.Prog.fits _
        (fun ρ => ℝ) (fun ρ => Nat.cast (SlotList.size ρ.2.l)) _ (fixed ℝ) _ q27 (@Transfer.tr_std q22.stage Type ℝ) :); (Transfer.doneBase q22.stage _ q28 :) :); (Transfer.discharge _ _ (batches a) _ _ q21 q29 :) :);
        (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q13 _ _ _ _ (@Transfer.Prog.models_push q13 (PUnit.{1}) _ _ _ z.f _ q14 (@Transfer.Prog.models_empty q13) q15)) q30 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 (Type 2) Frame) q32 :)
      let q39 := Stage.idx (stage x)
      have q40 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard q39)
      have q57 := fun (q1 : ShelfModel.Stage) => have q55 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q53 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
        (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :); have q52 := (fun
        (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _
        (fun i => q5 (q10.run i)) q35 (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ q11 q36 q12 :);
        have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q34) _ q37 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ q37 :); have q42 := (@Transfer.Prog.models_push q10.stage
        ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run
        (q10.run i))⟩) (fun i => Bundle.ctx (q11 i)) q35 q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q39 _ (fun i =>
        (Bundle.ctx (q11 i)).I) (@Transfer.Prog.models_empty q10.stage) q43 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q39) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard q39) _
        (fun i => Nat.card (Bundle.ctx (q11 i)).I) (@Transfer.Prog.models_empty q10.stage) q45 :); have q47 := (Transfer.tr_eq _ _ (count x) (hnatCast (hcard q39)) _ _ q38 (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q46) :); have q50 := (fun
        (q48 : ShelfModel.Sample) => q0 (q2 (q4.run (q10.run q48))) (q5 (q10.run q48)) (q11 q48) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q47 q50) :) :); (Transfer.discharge _ _ (batches a) _ _ q9 q52 :) :);
        (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q53 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q55 :)
      exact Transfer.doneClose _ _ q57); clear x count_eq; intro capture capture x); unfold SlotList.size; rw [Nat.card_eq_fintype_card]; rfl

theorem depth_le {d} : x.depth ≤ d ↔ 0 ≤ d ∧ ∀ i, (x.tok i).depth ≤ d := by
  (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) (x : Bundle (Catalog.tokens capture.C) capture_1) {d : ℝ}, dmax capture x.l ≤ d ↔ 0 ≤ d ∧ ∀ (i : (Bundle.ctx x).I), Nat.cast (Catalog.Tok.depth (x.l.slot i)) ≤ d from (by
      set_option backward.isDefEq.respectTransparency false in
      let q13 := batches a
      have q37 := fun (q16 : ShelfModel.Stage) => have q35 := (fun (q17 : ShelfModel.Sample → Frame) (q18 : Rep q16 z.f q17) => have q33 := (fun (q19 : Reidx q16) (q20 : (i : ShelfModel.Sample) → Shape (q17 (q19.run i)).g)
        (q21 : Rep q19.stage a.val q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q17 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q18 q19) :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q20 q22 q21 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q23 :); have q32 := (fun
        (q25 : Reidx q19.stage) (q26 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q17 (q19.run (q25.run i))).C) (q20 (q25.run i))) (q27 : Rep q25.stage x q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q17 (q19.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q18 q19) q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _
        (fun i => q20 (q25.run i)) q28 (@Rep.reidx _ _ _ a.val q20 q21 q25) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q13 _ x _ q26 q29 q27 :); have q31 := (Transfer.Prog.fits _ (fun ρ => ℝ)
        (fun ρ => dmax ρ.1.1.2 ρ.2.l) _ (fixed ℝ) _ q30 (@Transfer.tr_std q25.stage Type ℝ) :); (Transfer.doneBase q25.stage _ q31 :) :); (Transfer.discharge _ _ q13 _ _ q24 q32 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _
        (@Transfer.Prog.rep_readType q16 _ _ _ _ (@Transfer.Prog.models_push q16 (PUnit.{1}) _ _ _ z.f _ q17 (@Transfer.Prog.models_empty q16) q18)) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type 2) Frame) q35 :)
      let q52 := Stage.idx (stage x)
      have q113 := fun (q1 : ShelfModel.Stage) => have q111 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q109 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
        (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :); have q108 := (fun
        (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _
        (fun i => q5 (q10.run i)) q38 (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q13 _ x _ q11 q39 q12 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q37) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (depth x) _ (fun i => dmax (q2 (q4.run (q10.run i))) (q11 i).l) (@Transfer.Prog.models_empty q10.stage) q41 :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std q10.stage ℝ 0) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _
        (@stage._proof_1 z a x) _ q40 :); have q49 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
        (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run i))⟩) (fun i => Bundle.ctx (q11 i)) q38 q48 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q49 :); have q106 := (fun
        (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q10.stage d q14) => have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q14 q42 q15 :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q43 :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q14 q45 q15 :); have q47 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q46 :); have q99 := (fun (q51 : Obj.El q52) (q53 : Reidx q10.stage)
        (q54 : (i : ShelfModel.Sample) → (Bundle.ctx (q11 (q53.run i))).I) (q55 : Rep q53.stage q51 q54) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q53.run i))))
        (@Transfer.Prog.models_empty q53.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q53) :); have q89 := (fun (q57 : ShelfModel.Stage) => have q87 := (fun (q58 : ShelfModel.Sample → Frame) (q59 : Rep q57 z.f q58) =>
        have q85 := (fun (q60 : Reidx q57) (q61 : (i : ShelfModel.Sample) → Shape (q58 (q60.run i)).g) (q62 : Rep q60.stage a.val q61) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q58
        (q60.run i)) (@Transfer.Prog.models_empty q60.stage) (Rep.reidx q59 q60) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q61 q63 q62 :); have q65 := (Transfer.Prog.rep_readType _
        (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q64 :); have q84 := (fun (q66 : Reidx q60.stage) (q67 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q58 (q60.run (q66.run i))).C) (q61 (q66.run i)))
        (q68 : Rep q66.stage x q67) => have q69 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q58 (q60.run (q66.run i))) (@Transfer.Prog.models_empty q66.stage) (Rep.reidx (Rep.reidx q59 q60) q66) :);
        have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ (@Transfer.Prog.models_push _ _ _ q13 _ x _ q67 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q69 (@Rep.reidx _ _ _ a.val q61 q62 q66)) q68) :);
        have q71 := (@Transfer.Prog.models_push q66.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f)
        (stage x) (fun i => ⟨PUnit.unit, q58 (q60.run (q66.run i))⟩) (fun i => Bundle.ctx (q67 i)) q69 q70 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q71 :); have q83 := (fun (q73 : Reidx q66.stage)
        (q74 : (i : ShelfModel.Sample) → (Bundle.ctx (q67 (q73.run i))).I) (q75 : Rep q73.stage q51 q74) => have q76 := (Rep.reidx (Rep.reidx (Rep.reidx q59 q60) q66) q73 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q58 (q60.run (q66.run (q73.run i)))) (@Transfer.Prog.models_empty q73.stage) q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q61 (q66.run
        (q73.run i))) q77 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q61 q62 q66) q73) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q13 _ x _ (fun i => q67 (q73.run i)) q78
        (Rep.reidx q68 q73) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => (Bundle.ctx ρ.2).I) q52 _ q51 _ q74 q79 q75 :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => Catalog.Tok ρ.2.C) _ _ q77 :);
        have q82 := (@Transfer.Prog.fits q73.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × (Bundle.ctx ρ.2).I) (fun ρ => (Catalog.tokens ρ.1.1.1.2.C).Key) (fun ρ => ρ.1.2.l.slot ρ.2)
        (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => (Bundle.ctx ρ.2).I) q52 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) q51) (toks z)
        (fun i => ⟨⟨⟨⟨PUnit.unit, q58 (q60.run (q66.run (q73.run i)))⟩, q61 (q66.run (q73.run i))⟩, q67 (q73.run i)⟩, q74 i⟩) q80 q81 :); (Transfer.doneBase q73.stage _ q82 :) :); (Transfer.discharge _ _ q52 _ _ q72 q83 :) :);
        (Transfer.discharge _ _ q13 _ _ q65 q84 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q57 _ _ _ _ (@Transfer.Prog.models_push q57 (PUnit.{1}) _ _ _ z.f _ q58
        (@Transfer.Prog.models_empty q57) q59)) q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q57 (Type 2) Frame) q87 :) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _
        (fun i => q5 (q10.run (q53.run i))) q56 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q10) q53) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q13 _ x _ (fun i => q11
        (q53.run i)) q90 (Rep.reidx q12 q53) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => (Bundle.ctx ρ.2).I) q52 _ q51 _ q54 q91 q55 :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q89) _ q92 :);
        have q94 := (@Transfer.Prog.models_push q53.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Catalog.Tok ρ.2.C) (toks z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (tok x q51) (fun i =>
        ⟨PUnit.unit, q2 (q4.run (q10.run (q53.run i)))⟩) (fun i => (q11 (q53.run i)).l.slot (q54 i)) q56 q93 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@Tok.depth._proof_1 z (tok x q51)) _ q94 :);
        have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Tok.depth (tok x q51)) _ (fun i => Nat.cast (Catalog.Tok.depth ((q11 (q53.run i)).l.slot (q54 i)))) (@Transfer.Prog.models_empty q53.stage) q95 :);
        have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q14 (q53.run i)) q96 (Rep.reidx q15 q53) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q97 :) :);
        have q100 := (@Transfer.tr_all q10.stage q52 (fun i => (Bundle.ctx (q11 i)).I) (fun i => Tok.depth (tok x i) ≤ d) (fun i i_1 => Nat.cast (Catalog.Tok.depth ((q11 i).l.slot i_1)) ≤ q14 i) q50 q99 :);
        have q101 := (Transfer.tr_iff _ _ _ _ q44 (Transfer.tr_and _ _ _ _ q47 q100) :); have q104 := (fun (q102 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run q102))) (q5 (q10.run q102)) (q11 q102) (q14 q102) :);
        (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q101 q104) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type ℝ) q106 :) :); (Transfer.discharge _ _ q13 _ _ q9 q108 :) :); (Transfer.discharge _ _
        (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q109 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q111 :)
      exact Transfer.doneClose _ _ q113); clear x depth_le d; intro capture capture x d); exact dmax_le ..

theorem depth_nn : 0 ≤ x.depth := (x.depth_le.mp le_rfl).1

theorem fits_iff : x.Fits ↔ ∀ i, (x.tok i).Fits := by (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) (x : Bundle (Catalog.tokens capture.C) capture_1), SlotList.All x.l
                                                         (Catalog.Tok.Fits capture.s.M) ↔ ∀ (i : (Bundle.ctx x).I), Catalog.Tok.Fits capture.s.M (x.l.slot i) from (by
                                                          set_option backward.isDefEq.respectTransparency false in
                                                          let q21 := Stage.idx (stage x)
                                                          have q76 := fun (q1 : ShelfModel.Stage) => have q74 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q72 := (fun (q4 : Reidx q1)
                                                            (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
                                                            (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :);
                                                            have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :); have q71 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle
                                                            (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
                                                            (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
                                                            (Input.shapes z) _ a.val _ (fun i => q5 (q10.run i)) q13 (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Bundle
                                                            (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ q11 q14 q12 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => SlotList.All ρ.2.l (Catalog.Tok.Fits ρ.1.1.2.s.M)) _ _ q15 :);
                                                            have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ q15 :); have q18 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx
                                                            (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run
                                                            (q10.run i))⟩) (fun i => Bundle.ctx (q11 i)) q13 q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q18 :); have q65 := (fun (q20 : Obj.El q21)
                                                            (q22 : Reidx q10.stage) (q23 : (i : ShelfModel.Sample) → (Bundle.ctx (q11 (q22.run i))).I) (q24 : Rep q22.stage q20 q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                                                            Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q22) :);
                                                            have q58 := (fun (q26 : ShelfModel.Stage) => have q56 := (fun (q27 : ShelfModel.Sample → Frame) (q28 : Rep q26 z.f q27) => have q54 := (fun (q29 : Reidx q26)
                                                            (q30 : (i : ShelfModel.Sample) → Shape (q27 (q29.run i)).g) (q31 : Rep q29.stage a.val q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
                                                            (fun i => q27 (q29.run i)) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx q28 q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
                                                            (Input.shapes z) _ a.val _ q30 q32 q31 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q33 :); have q53 := (fun
                                                            (q35 : Reidx q29.stage) (q36 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q27 (q29.run (q35.run i))).C) (q30 (q35.run i))) (q37 : Rep q35.stage x q36) =>
                                                            have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q27 (q29.run (q35.run i))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx
                                                            (Rep.reidx q28 q29) q35) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ q36
                                                            (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q38 (@Rep.reidx _ _ _ a.val q30 q31 q35)) q37) :); have q40 := (@Transfer.Prog.models_push q35.stage ((_ : PUnit.{1}) × Frame)
                                                            (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i =>
                                                            ⟨PUnit.unit, q27 (q29.run (q35.run i))⟩) (fun i => Bundle.ctx (q36 i)) q38 q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q40 :); have q52 := (fun
                                                            (q42 : Reidx q35.stage) (q43 : (i : ShelfModel.Sample) → (Bundle.ctx (q36 (q42.run i))).I) (q44 : Rep q42.stage q20 q43) => have q45 := (Rep.reidx (Rep.reidx
                                                            (Rep.reidx q28 q29) q35) q42 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q27 (q29.run (q35.run (q42.run i))))
                                                            (@Transfer.Prog.models_empty q42.stage) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q30 (q35.run (q42.run i))) q46
                                                            (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q30 q31 q35) q42) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _
                                                            (fun i => q36 (q42.run i)) q47 (Rep.reidx q37 q42) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => (Bundle.ctx ρ.2).I) q21 _ q20 _ q43 q48 q44 :);
                                                            have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Catalog.Tok ρ.2.C) _ _ q46 :); have q51 := (@Transfer.Prog.fits q42.stage
                                                            ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × (Bundle.ctx ρ.2).I) (fun ρ => (Catalog.tokens ρ.1.1.1.2.C).Key) (fun ρ =>
                                                            ρ.1.2.l.slot ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => (Bundle.ctx ρ.2).I) q21
                                                            (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
                                                            Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) q20) (toks z) (fun i => ⟨⟨⟨⟨PUnit.unit, q27 (q29.run
                                                            (q35.run (q42.run i)))⟩, q30 (q35.run (q42.run i))⟩, q36 (q42.run i)⟩, q43 i⟩) q49 q50 :); (Transfer.doneBase q42.stage _ q51 :) :); (Transfer.discharge _ _ q21 _ _ q41 q52 :) :);
                                                            (Transfer.discharge _ _ (batches a) _ _ q34 q53 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q26 _ _ _ _ (@Transfer.Prog.models_push q26
                                                            (PUnit.{1}) _ _ _ z.f _ q27 (@Transfer.Prog.models_empty q26) q28)) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type 2) Frame) q56 :) :);
                                                            have q59 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run (q22.run i))) q25 (@Rep.reidx _ _ _ a.val _
                                                            (@Rep.reidx _ _ _ a.val q5 q6 q10) q22) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q11 (q22.run i)) q59
                                                            (Rep.reidx q12 q22) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => (Bundle.ctx ρ.2).I) q21 _ q20 _ q23 q60 q24 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _
                                                            (Transfer.doneClose _ _ q58) _ q61 :); have q63 := (@Transfer.Prog.models_push q22.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Catalog.Tok ρ.2.C) (toks z)
                                                            (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (tok x q20) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q22.run i)))⟩) (fun i => (q11
                                                            (q22.run i)).l.slot (q23 i)) q25 q62 :); (Transfer.Prog.tr_readProp _ (fun ρ => Catalog.Tok.Fits ρ.1.2.s.M ρ.2) _ _ q63 :) :); have q66 := (@Transfer.tr_all q10.stage q21 (fun i =>
                                                            (Bundle.ctx (q11 i)).I) (fun i => Tok.Fits (tok x i)) (fun i i_1 => Catalog.Tok.Fits (q2 (q4.run (q10.run i))).s.M ((q11 i).l.slot i_1)) q19 q65 :); have q69 := (fun
                                                            (q67 : ShelfModel.Sample) => q0 (q2 (q4.run (q10.run q67))) (q5 (q10.run q67)) (q11 q67) :); have q70 := (Transfer.finish _ _ (Transfer.tr_iff (Fits x) _ _ _ q16 q66) q69 :);
                                                            (Transfer.doneBase q10.stage _ q70 :) :); (Transfer.discharge _ _ (batches a) _ _ q9 q71 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                            (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q72 :) :);
                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q74 :)
                                                          exact Transfer.doneClose _ _ q76); clear x fits_iff; intro capture capture x); rfl

theorem at_eq (i) : x.stage.atSlot i = (x.tok i).slot := by (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) (x : Bundle (Catalog.tokens capture.C) capture_1) (i : (Bundle.ctx x).I), (Bundle.ctx x).slot i = Catalog.Slot.key
                                                               (x.l.slot i) from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                let q15 := stage x
                                                                have q61 := fun (q28 : ShelfModel.Stage) => have q59 := (fun (q29 : ShelfModel.Sample → Frame) (q30 : Rep q28 z.f q29) => have q57 := (fun (q31 : Reidx q28)
                                                                  (q32 : (i : ShelfModel.Sample) → Shape (q29 (q31.run i)).g) (q33 : Rep q31.stage a.val q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
                                                                  (fun i => q29 (q31.run i)) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx q30 q31) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
                                                                  (Input.shapes z) _ a.val _ q32 q34 q33 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q35 :); have q56 := (fun
                                                                  (q37 : Reidx q31.stage) (q38 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q29 (q31.run (q37.run i))).C) (q32 (q37.run i))) (q39 : Rep q37.stage x q38) =>
                                                                  have q40 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q29 (q31.run (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx
                                                                  (Rep.reidx q30 q31) q37) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ q38
                                                                  (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q40 (@Rep.reidx _ _ _ a.val q32 q33 q37)) q39) :); have q42 := (@Transfer.Prog.models_push q37.stage ((_ : PUnit.{1}) × Frame)
                                                                  (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q15 (fun i =>
                                                                  ⟨PUnit.unit, q29 (q31.run (q37.run i))⟩) (fun i => Bundle.ctx (q38 i)) q40 q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q42 :); have q54 := (fun
                                                                  (q44 : Reidx q37.stage) (q45 : (i : ShelfModel.Sample) → (Bundle.ctx (q38 (q44.run i))).I) (q46 : Rep q44.stage i q45) => have q47 := (Rep.reidx (Rep.reidx
                                                                  (Rep.reidx q30 q31) q37) q44 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q29 (q31.run (q37.run (q44.run i))))
                                                                  (@Transfer.Prog.models_empty q44.stage) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q32 (q37.run
                                                                  (q44.run i))) q48 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q32 q33 q37) q44) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Bundle
                                                                  (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q38 (q44.run i)) q49 (Rep.reidx q39 q44) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => (Bundle.ctx ρ.2).I)
                                                                  (Stage.idx q15) _ i _ q45 q50 q46 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Catalog.Tok ρ.2.C) _ _ q48 :); have q53 := (@Transfer.Prog.fits q44.stage
                                                                  ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × (Bundle.ctx ρ.2).I) (fun ρ => (Catalog.tokens ρ.1.1.1.2.C).Key) (fun ρ =>
                                                                  ρ.1.2.l.slot ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => (Bundle.ctx ρ.2).I) (Stage.idx q15)
                                                                  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
                                                                  (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) i) (toks z) (fun i =>
                                                                  ⟨⟨⟨⟨PUnit.unit, q29 (q31.run (q37.run (q44.run i)))⟩, q32 (q37.run (q44.run i))⟩, q38 (q44.run i)⟩, q45 i⟩) q51 q52 :); (Transfer.doneBase q44.stage _ q53 :) :);
                                                                  (Transfer.discharge _ _ (Stage.idx q15) _ _ q43 q54 :) :); (Transfer.discharge _ _ (batches a) _ _ q36 q56 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _
                                                                  (@Transfer.Prog.rep_readType q28 _ _ _ _ (@Transfer.Prog.models_push q28 (PUnit.{1}) _ _ _ z.f _ q29 (@Transfer.Prog.models_empty q28) q30)) q57 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type 2) Frame) q59 :)
                                                                have q77 := fun (q1 : ShelfModel.Stage) => have q75 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q73 := (fun (q4 : Reidx q1)
                                                                  (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
                                                                  (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
                                                                  (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :); have q72 := (fun
                                                                  (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) =>
                                                                  have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
                                                                  (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ q11
                                                                  (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q13 (@Rep.reidx _ _ _ a.val q5 q6 q10)) q12) :); have q16 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Frame)
                                                                  (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q15 (fun i =>
                                                                  ⟨PUnit.unit, q2 (q4.run (q10.run i))⟩) (fun i => Bundle.ctx (q11 i)) q13 q14 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q16 :); have q70 := (fun
                                                                  (q18 : Reidx q10.stage) (q19 : (i : ShelfModel.Sample) → (Bundle.ctx (q11 (q18.run i))).I) (q20 : Rep q18.stage i q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q18) :);
                                                                  have q22 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run (q18.run i))) q21 (@Rep.reidx _ _ _ a.val _
                                                                  (@Rep.reidx _ _ _ a.val q5 q6 q10) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q11
                                                                  (q18.run i)) q22 (Rep.reidx q12 q18) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ q23 :); have q25 := (@Transfer.Prog.models_push q18.stage
                                                                  ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                                  (fixed Frame) Transfer.Prog.empty z.f) q15 (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q18.run i)))⟩) (fun i => Bundle.ctx (q11 (q18.run i))) q21 q24 :);
                                                                  have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.I) (Stage.idx q15) _ i _ q19 q25 q20 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                  (@Stage.atSlot._proof_1 z q15 i) _ q26 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q61) _
                                                                  (@Transfer.Prog.models_push _ _ _ _ _ i _ q19 q23 q20) :); have q63 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Catalog.Tok ρ.2.C) (toks z)
                                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (tok x i) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q18.run i)))⟩) (fun i => (q11
                                                                  (q18.run i)).l.slot (q19 i)) q21 q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@Tok.slot._proof_1 z (tok x i)) _ q63 :); have q65 := (Transfer.tr_eq _ _
                                                                  (Stage.atSlot q15 i) (Tok.slot (tok x i)) _ _ q27 q64 :); have q68 := (fun (q66 : ShelfModel.Sample) => q0 (q2 (q4.run (q10.run (q18.run q66)))) (q5 (q10.run (q18.run q66)))
                                                                  (q11 (q18.run q66)) (q19 q66) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q65 q68) :) :); (Transfer.discharge _ _ (Stage.idx q15) _ _ q17 q70 :) :);
                                                                  (Transfer.discharge _ _ (batches a) _ _ q9 q72 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                                  (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q75 :)
                                                                exact Transfer.doneClose _ _ q77); clear x at_eq i; intro capture capture x i); rfl

theorem size_tok (i) : z.G.Mod (x.tok i).size := by
  have : 0 ≤ (x.tok i).size ∧ (x.tok i).size ≤ z.sz a := by
    (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) (x : Bundle (Catalog.tokens capture.C) capture_1) (i : (Bundle.ctx x).I), 0 ≤ Shape.vol (Catalog.Tok.shape (x.l.slot i)) ∧ Shape.vol (Catalog.Tok.shape
       (x.l.slot i)) ≤ Shape.vol capture_1 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q55 := fun (q22 : ShelfModel.Stage) => have q53 := (fun (q23 : ShelfModel.Sample → Frame) (q24 : Rep q22 z.f q23) => have q51 := (fun (q25 : Reidx q22) (q26 : (i : ShelfModel.Sample) → Shape (q23 (q25.run i)).g)
          (q27 : Rep q25.stage a.val q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q23 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q24 q25) :);
          have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q26 q28 q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q29 :); have q50 := (fun
          (q31 : Reidx q25.stage) (q32 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q23 (q25.run (q31.run i))).C) (q26 (q31.run i))) (q33 : Rep q31.stage x q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q23 (q25.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q24 q25) q31) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _
          (@Transfer.Prog.models_push _ _ _ _ _ x _ q32 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q34 (@Rep.reidx _ _ _ a.val q26 q27 q31)) q33) :); have q36 := (@Transfer.Prog.models_push q31.stage ((_ : PUnit.{1}) × Frame) (fun ρ =>
          Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q23 (q25.run (q31.run i))⟩) (fun i => Bundle.ctx
          (q32 i)) q34 q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q36 :); have q48 := (fun (q38 : Reidx q31.stage) (q39 : (i : ShelfModel.Sample) → (Bundle.ctx (q32 (q38.run i))).I) (q40 : Rep q38.stage i q39) =>
          have q41 := (Rep.reidx (Rep.reidx (Rep.reidx q24 q25) q31) q38 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q23 (q25.run (q31.run (q38.run i))))
          (@Transfer.Prog.models_empty q38.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q26 (q31.run (q38.run i))) q42 (@Rep.reidx _ _ _ a.val _
          (@Rep.reidx _ _ _ a.val q26 q27 q31) q38) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q32 (q38.run i)) q43 (Rep.reidx q33 q38) :);
          have q45 := (Transfer.Prog.models_push _ (fun ρ => (Bundle.ctx ρ.2).I) (Stage.idx (stage x)) _ i _ q39 q44 q40 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Catalog.Tok ρ.2.C) _ _ q42 :);
          have q47 := (@Transfer.Prog.fits q38.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × (Bundle.ctx ρ.2).I) (fun ρ => (Catalog.tokens ρ.1.1.1.2.C).Key) (fun ρ =>
          ρ.1.2.l.slot ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => (Bundle.ctx ρ.2).I) (Stage.idx (stage x)) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) i) (toks z) (fun i => ⟨⟨⟨⟨PUnit.unit, q23 (q25.run (q31.run (q38.run i)))⟩, q26 (q31.run (q38.run i))⟩, q32 (q38.run i)⟩, q39 i⟩) q45 q46 :);
          (Transfer.doneBase q38.stage _ q47 :) :); (Transfer.discharge _ _ (Stage.idx (stage x)) _ _ q37 q48 :) :); (Transfer.discharge _ _ (batches a) _ _ q30 q50 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _
          (@Transfer.Prog.rep_readType q22 _ _ _ _ (@Transfer.Prog.models_push q22 (PUnit.{1}) _ _ _ z.f _ q23 (@Transfer.Prog.models_empty q22) q24)) q51 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 2) Frame) q53 :)
        have q79 := fun (q1 : ShelfModel.Stage) => have q77 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q75 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
          (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
          have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :); have q74 := (fun
          (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _
          (@Transfer.Prog.models_push _ _ _ _ _ x _ q11 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q13 (@Rep.reidx _ _ _ a.val q5 q6 q10)) q12) :); have q15 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Frame) (fun ρ =>
          Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run i))⟩) (fun i => Bundle.ctx
          (q11 i)) q13 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q15 :); have q72 := (fun (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → (Bundle.ctx (q11 (q17.run i))).I) (q19 : Rep q17.stage i q18) =>
          have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std q17.stage ℝ 0) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
          (Input.shapes z) _ a.val _ (fun i => q5 (q10.run (q17.run i))) q21 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q10) q17) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2)
          (batches a) _ x _ (fun i => q11 (q17.run i)) q56 (Rep.reidx q12 q17) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => (Bundle.ctx ρ.2).I) (Stage.idx (stage x)) _ i _ q18 q57 q19 :);
          have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q55) _ q58 :); have q60 := (@Transfer.Prog.models_push q17.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Catalog.Tok ρ.2.C) (toks z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (tok x i) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q17.run i)))⟩) (fun i => (q11 (q17.run i)).l.slot (q18 i)) q21 q59 :);
          have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@Tok.size._proof_1 z (tok x i)) _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Tok.size (tok x i)) _ (fun i => Shape.vol (Catalog.Tok.shape ((q11
          (q17.run i)).l.slot (q18 i)))) q20 q61 :); have q63 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z a.val) _
          (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q21 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q10) q17)) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Tok.size (tok x i)) _ (fun i => Shape.vol
          (Catalog.Tok.shape ((q11 (q17.run i)).l.slot (q18 i)))) (@Transfer.Prog.models_empty q17.stage) q61 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.sz z a) _ (fun i => Shape.vol (q5 (q10.run
          (q17.run i)))) q65 q64 :); have q67 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q66 :); have q70 := (fun (q68 : ShelfModel.Sample) => q0 (q2 (q4.run (q10.run (q17.run q68)))) (q5 (q10.run (q17.run q68))) (q11
          (q17.run q68)) (q18 q68) :); have q71 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q63 q67) q70 :); (Transfer.doneBase q17.stage _ q71 :) :); (Transfer.discharge _ _ (Stage.idx (stage x)) _ _ q16 q72 :) :);
          (Transfer.discharge _ _ (batches a) _ _ q9 q74 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
          (@Transfer.Prog.models_empty q1) q3)) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q77 :)
        exact Transfer.doneClose _ _ q79); clear x size_tok i; intro capture capture x i); constructor
    · exact Shape.vol_nonneg _
    · rw [x.vol]
      exact Finset.single_le_sum (fun j _ => Shape.vol_nonneg (x.l.slot j).shape) (Finset.mem_univ i)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Tok.size (tok x i)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Input.sz z a) fun h => Tropic.Op.sub q5 q2 (Input.sz z a)) }) 2 (Input.sz z a) 7 rfl rfl
   have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Input.sz z a) fun h => Tropic.Op.sub q5 q2 (Input.sz z a)) }) 3 (Tropic.Op.sub q5 q2
     (Input.sz z a)) 7 rfl rfl
   have q12 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (Input.sz z a))) (Tropic.Op.leSub q5 q2 (Input.sz z a)) (And.right this)
   have q21 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Input.sz z a) fun h => Tropic.Op.sub q5 q2 (Input.sz z a)) }) 0 q6 7 rfl rfl
   have q24 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Input.sz z a) fun h => Tropic.Op.sub q5 q2 (Input.sz z a)) }) 1 q2 7 rfl rfl
   have q25 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Input.sz z a) fun h => Tropic.Op.sub q5 q2 (Input.sz z a)) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q27 := fun (q1 : ¬Scale.Mod z.G q2) => have q17 := (fun (q15 : Tropic.Good q5 true true q2) => Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q6 q1 (Tropic.Step.sign_zero q5 q2 (And.left this) q15) :); have q19 := (fun (q9 : ¬Tropic.Cmp q5
     (Tropic.Step.two q5) q2 (Input.sz z a)) => have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q10 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))
     (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q11 q12) :); have q14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _
     (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q13 :); (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Input.sz z a)
     fun h => Tropic.Op.sub q5 q2 (Input.sz z a)) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
     (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q14 0
     (@Tropic.checked q5 _ _ 7 rfl rfl) q17 :) :); have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q6 q1) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q21 (And.right
     (Input.sz_mod z a)) q20 (Tropic.Mag.rootMark q5 (Scale.v z.G)) :); have q23 := (Tropic.Mag.plus _ _ _ _ q22 _ (@Tropic.Mag.weak q5 _ _ _ q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ _ q10 (Classical.byContradiction q19)
     (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q24 q1 q8 _ q23 q25 :); (Tropic.Mag.finish _ _ q26 :)
   exact Classical.byContradiction q27)

/-- Criterion: moderate arity, max depth `O(A)`, fits (volume control from wire). -/
theorem ready (hc : z.G.Mod x.count) (hd : x.depth ≼ z.A) (hf : x.Fits) : x.Ready := by
  rw [count_eq] at hc
  refine ⟨⟨inferInstance,hc⟩,fun i => ⟨x.tok i,⟨?_,x.size_tok i,x.fits_iff.mp hf i⟩,x.at_eq i⟩⟩
  have : 0 ≤ (x.tok i).depth := by (suffices q0 : ∀ (capture : Frame), ∀ (x10 : Shape capture.g), ∀ (x11 : Bundle (Catalog.tokens capture.C) x10), ∀ (x12 : (Bundle.ctx x11).I), @LE.le ℝ _ 0 (Nat.cast (Catalog.Tok.depth
                                      (x11.l.slot x12))) from (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       have q55 := fun (q22 : ShelfModel.Stage) => have q53 := (fun (q23 : ShelfModel.Sample → Frame) (q24 : Rep q22 z.f q23) => have q51 := (fun (q25 : Reidx q22) (q26 : (i : ShelfModel.Sample) → Shape (q23
                                         (q25.run i)).g) (q27 : Rep q25.stage a.val q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q23 (q25.run i)) (@Transfer.Prog.models_empty q25.stage)
                                         (Rep.reidx q24 q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q26 q28 q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
                                         (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q29 :); have q50 := (fun (q31 : Reidx q25.stage) (q32 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q23 (q25.run (q31.run i))).C) (q26 (q31.run i)))
                                         (q33 : Rep q31.stage x q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q23 (q25.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx
                                         (Rep.reidx q24 q25) q31) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ q32 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q34
                                         (@Rep.reidx _ _ _ a.val q26 q27 q31)) q33) :); have q36 := (@Transfer.Prog.models_push q31.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z)
                                         (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q23 (q25.run (q31.run i))⟩) (fun i => Bundle.ctx (q32 i)) q34 q35 :);
                                         have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q36 :); have q48 := (fun (q38 : Reidx q31.stage) (q39 : (i : ShelfModel.Sample) → (Bundle.ctx (q32 (q38.run i))).I)
                                         (q40 : Rep q38.stage i q39) => have q41 := (Rep.reidx (Rep.reidx (Rep.reidx q24 q25) q31) q38 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q23
                                         (q25.run (q31.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q26 (q31.run
                                         (q38.run i))) q42 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q26 q27 q31) q38) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _
                                         (fun i => q32 (q38.run i)) q43 (Rep.reidx q33 q38) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => (Bundle.ctx ρ.2).I) (Stage.idx (stage x)) _ i _ q39 q44 q40 :);
                                         have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Catalog.Tok ρ.2.C) _ _ q42 :); have q47 := (@Transfer.Prog.fits q38.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
                                         (Catalog.tokens ρ.1.2.C) ρ.2) × (Bundle.ctx ρ.2).I) (fun ρ => (Catalog.tokens ρ.1.1.1.2.C).Key) (fun ρ => ρ.1.2.l.slot ρ.2) (Transfer.Prog.push
                                         ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => (Bundle.ctx ρ.2).I) (Stage.idx (stage x)) (Transfer.Prog.push
                                         ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z)
                                         (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) i) (toks z) (fun i => ⟨⟨⟨⟨PUnit.unit, q23 (q25.run (q31.run (q38.run i)))⟩, q26 (q31.run
                                         (q38.run i))⟩, q32 (q38.run i)⟩, q39 i⟩) q45 q46 :); (Transfer.doneBase q38.stage _ q47 :) :); (Transfer.discharge _ _ (Stage.idx (stage x)) _ _ q37 q48 :) :); (Transfer.discharge _ _
                                         (batches a) _ _ q30 q50 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q22 _ _ _ _ (@Transfer.Prog.models_push q22 (PUnit.{1}) _ _ _ z.f _ q23
                                         (@Transfer.Prog.models_empty q22) q24)) q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 2) Frame) q53 :)
                                       have q75 := fun (q1 : ShelfModel.Stage) => have q73 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q71 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2
                                         (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                         (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
                                         (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :); have q70 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i)))
                                         (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
                                         (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ q11 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q13
                                         (@Rep.reidx _ _ _ a.val q5 q6 q10)) q12) :); have q15 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z)
                                         (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run i))⟩) (fun i => Bundle.ctx (q11 i)) q13 q14 :);
                                         have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q15 :); have q68 := (fun (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → (Bundle.ctx (q11 (q17.run i))).I)
                                         (q19 : Rep q17.stage i q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std q17.stage ℝ 0) :);
                                         have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx
                                         (Rep.reidx q3 q4) q10) q17) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run (q17.run i))) q21 (@Rep.reidx _ _ _ a.val _
                                         (@Rep.reidx _ _ _ a.val q5 q6 q10) q17) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q11 (q17.run i)) q56
                                         (Rep.reidx q12 q17) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => (Bundle.ctx ρ.2).I) (Stage.idx (stage x)) _ i _ q18 q57 q19 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _
                                         (Transfer.doneClose _ _ q55) _ q58 :); have q60 := (@Transfer.Prog.models_push q17.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Catalog.Tok ρ.2.C) (toks z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                         (fixed Frame) Transfer.Prog.empty z.f) (tok x i) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q17.run i)))⟩) (fun i => (q11 (q17.run i)).l.slot (q18 i)) q21 q59 :);
                                         have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@Tok.depth._proof_1 z (tok x i)) _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Tok.depth (tok x i)) _ (fun i => Nat.cast
                                         (Catalog.Tok.depth ((q11 (q17.run i)).l.slot (q18 i)))) q20 q61 :); have q63 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q62 :); have q66 := (fun (q64 : ShelfModel.Sample) => q0 (q2
                                         (q4.run (q10.run (q17.run q64)))) (q5 (q10.run (q17.run q64))) (q11 (q17.run q64)) (q18 q64) :); (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q63 q66) :) :); (Transfer.discharge _ _ (Stage.idx
                                         (stage x)) _ _ q16 q68 :) :); (Transfer.discharge _ _ (batches a) _ _ q9 q70 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                         (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q73 :)
                                       exact Transfer.doneClose _ _ q75); clear x ready hc hd hf i; intro capture capture x i); positivity
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := Tok.depth (tok x i)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   let q8 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => z.A) (Tropic.fork q6 1 (fun h => q3) fun h => depth x)) (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q7 z.A) (Tropic.fork q6 4 (fun h => q7)
     fun h => Tropic.Op.sub q6 q3 (depth x))) }
   have q9 := Tropic.spot_intro q6 q8 3 (Tropic.Op.sub q6 q7 z.A) 7 rfl rfl
   have q10 := @Iff.mp (1 ≤ z.A) (Tropic.Good q6 true true (Tropic.Op.sub q6 q7 z.A)) (Tropic.Op.leSub q6 q7 z.A) (And.left (Input.age_size z))
   have q15 := fun (q4 : ¬Tropic.Promo q6 true q7 z.A) => have q11 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q8 0 z.A 7 rfl rfl) q4 :); have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 0))) q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 q10) :); have q13 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q7 _ (@Tropic.Lin.radd q6 _ _ _
     (@Tropic.spot_intro q6 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 0 _ 7 rfl rfl) q7 _ (@Tropic.spot_intro q6 _ 4 q7 7 rfl rfl) (@Tropic.Op.subRow q6 q7 _))) _ q12 :);
     (Tropic.Lin.finish q6 q8 true q7 true (Tropic.Pack.spot (Nat.pow 7 4)) (@Tropic.spot_intro q6 _ 4 q7 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 0)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q13 0 (@Tropic.checked q6 q8 _ 7 rfl rfl)
        (Tropic.Step.pos_one q6) :)
   have q16 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q15)
   have q19 := fun (q17 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q17)
   let q20 := Tropic.Step.two q6
   have q23 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q3 (depth x))) (Tropic.Op.leSub q6 q3 (depth x)) (@And.right _ _ (@Iff.mp _ _ (@depth_le z a x _) (@le_rfl _ _ _)) i)
   have q24 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (@Tropic.spot_intro q6 q8 5 _ 7 rfl rfl) q23
   have q35 := Tropic.checked q6 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q37 := fun (q1 : ¬Grow 2 q3 z.A) => have q29 := (fun (q27 : Tropic.Good q6 true true q3) => Tropic.Step.cmp_z q6 q20 q3 z.A q1 (Tropic.Step.sign_zero q6 q3 this q27) :); have q31 := (fun (q21 : ¬Tropic.Cmp q6 q20 q3 (depth x)) =>
     have q22 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q8 2 (depth x) 7 rfl rfl) q21 :); have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q22 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 5))) q24 :); have q26 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q8 _ q3 _ (@Tropic.Lin.radd q6 q8 _ _ (@Tropic.spot_intro q6 q8 5 _ 7 rfl rfl) _ _ (Tropic.spot_intro q6 q8 2
     (depth x) 7 rfl rfl) q3 _ (Tropic.spot_intro q6 q8 1 q3 7 rfl rfl) (@Tropic.Op.subRow q6 q3 _))) _ q25 :); (Tropic.Lin.finish q6 q8 true q3 true (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro q6 q8 1 q3 7 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 5)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5))))) q26 0 (@Tropic.checked q6 q8 _ 7 rfl rfl) q29 :) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31)
     (Tropic.Step.cmp_z q6 q20 q3 z.A q1) :); have q33 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q6 q8 2 (depth x) 7 rfl rfl) _ _ (Tropic.spot_intro q6 q8 0 z.A 7 rfl rfl) hd q32 (Tropic.Mag.rootMark q6 q20) :);
     have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q8 1 q3 7 rfl rfl) _ _ (Tropic.spot_intro q6 q8 2 (depth x) 7 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z q6 q20 q3 z.A q1) (Tropic.Mag.rootMark q6 q20) :);
     have q36 := (Tropic.Mag.forceOut _ _ _ q20 _ _ (Tropic.spot_intro q6 q8 0 z.A 7 rfl rfl) _ _ (Tropic.spot_intro q6 q8 1 q3 7 rfl rfl) q1 (Tropic.Step.cmp_link _ q20 _ _ q16 q19) _ (Tropic.Mag.plus _ _ _ _ q33 _ q34) q35 :);
     (Tropic.Mag.finish _ _ q36 :)
   exact Classical.byContradiction q37)

namespace Ready
variable {x}

theorem count (h : x.Ready) : z.G.Mod x.count := by rw [count_eq]; exact h.small.mod

theorem active (h : x.Ready) (i) : (x.tok i).Active := by
  obtain ⟨t,g,e⟩ := h.awake i
  rwa [show x.tok i = t from by (suffices q0 : ∀ (capture : Frame), ∀ (x10 : Shape capture.g), ∀ {x11 : Bundle (Catalog.tokens capture.C) x10}, ∀ (x12 : (Bundle.ctx x11).I), ∀ (x13 : Catalog.Tok capture.C), ((Bundle.ctx x11).slot x12 = Catalog.Slot.key x13) → @Eq
                                   (Catalog.Tok capture.C) (x11.l.slot x12) x13 from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    let q20 := Stage.idx (stage x)
                                    have q69 := fun (q37 : ShelfModel.Stage) => have q67 := (fun (q38 : ShelfModel.Sample → Frame) (q39 : Rep q37 z.f q38) => have q65 := (fun (q40 : Reidx q37) (q41 : (i : ShelfModel.Sample) → Shape (q38
                                      (q40.run i)).g) (q42 : Rep q40.stage a.val q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q38 (q40.run i)) (@Transfer.Prog.models_empty q40.stage)
                                      (Rep.reidx q39 q40) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q41 q43 q42 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
                                      (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q44 :); have q64 := (fun (q46 : Reidx q40.stage) (q47 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q38 (q40.run (q46.run i))).C) (q41 (q46.run i)))
                                      (q48 : Rep q46.stage x q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q38 (q40.run (q46.run i))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx
                                      (Rep.reidx q39 q40) q46) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ q47 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q49
                                      (@Rep.reidx _ _ _ a.val q41 q42 q46)) q48) :); have q51 := (@Transfer.Prog.models_push q46.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z)
                                      (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q38 (q40.run (q46.run i))⟩) (fun i => Bundle.ctx (q47 i)) q49 q50 :);
                                      have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q51 :); have q63 := (fun (q53 : Reidx q46.stage) (q54 : (i : ShelfModel.Sample) → (Bundle.ctx (q47 (q53.run i))).I)
                                      (q55 : Rep q53.stage i q54) => have q56 := (Rep.reidx (Rep.reidx (Rep.reidx q39 q40) q46) q53 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q38 (q40.run
                                      (q46.run (q53.run i)))) (@Transfer.Prog.models_empty q53.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q41 (q46.run
                                      (q53.run i))) q57 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q41 q42 q46) q53) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _
                                      (fun i => q47 (q53.run i)) q58 (Rep.reidx q48 q53) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => (Bundle.ctx ρ.2).I) q20 _ i _ q54 q59 q55 :); have q61 := (Transfer.Prog.rep_readType _
                                      (fun ρ => Catalog.Tok ρ.2.C) _ _ q57 :); have q62 := (@Transfer.Prog.fits q53.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × (Bundle.ctx ρ.2).I)
                                      (fun ρ => (Catalog.tokens ρ.1.1.1.2.C).Key) (fun ρ => ρ.1.2.l.slot ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ =>
                                      (Bundle.ctx ρ.2).I) q20 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
                                      (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) i) (toks z) (fun i => ⟨⟨⟨⟨PUnit.unit, q38 (q40.run (q46.run
                                      (q53.run i)))⟩, q41 (q46.run (q53.run i))⟩, q47 (q53.run i)⟩, q54 i⟩) q60 q61 :); (Transfer.doneBase q53.stage _ q62 :) :); (Transfer.discharge _ _ q20 _ _ q52 q63 :) :); (Transfer.discharge _ _
                                      (batches a) _ _ q45 q64 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q37 _ _ _ _ (@Transfer.Prog.models_push q37 (PUnit.{1}) _ _ _ z.f _ q38
                                      (@Transfer.Prog.models_empty q37) q39)) q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37 (Type 2) Frame) q67 :)
                                    have q89 := fun (q1 : ShelfModel.Stage) => have q87 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q85 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2
                                      (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                      (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
                                      (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :); have q84 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i)))
                                      (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
                                      (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ q11 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q13
                                      (@Rep.reidx _ _ _ a.val q5 q6 q10)) q12) :); have q15 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z)
                                      (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run i))⟩) (fun i => Bundle.ctx (q11 i)) q13 q14 :);
                                      have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q15 :); have q83 := (fun (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → (Bundle.ctx (q11 (q17.run i))).I)
                                      (q19 : Rep q17.stage i q18) => have q81 := (fun (q21 : Reidx q17.stage) (q22 : (i : ShelfModel.Sample) → Catalog.Tok (q2 (q4.run (q10.run (q17.run (q21.run i))))).C) (q23 : Rep q21.stage t q22) =>
                                      have q24 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) q21 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q17.run
                                      (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q24 :); have q26 := (Rep.reidx (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q10) q17) q21 :); have q27 := (Transfer.Prog.models_push _
                                      (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run (q17.run (q21.run i)))) q25 q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2)
                                      (batches a) _ x _ (fun i => q11 (q17.run (q21.run i))) q27 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q11 q12 q17) q21) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ q28 :);
                                      have q30 := (@Transfer.Prog.models_push q21.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                      (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q17.run (q21.run i))))⟩) (fun i => Bundle.ctx (q11 (q17.run (q21.run i)))) q25 q29 :);
                                      have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.I) q20 _ i _ (fun i => q18 (q21.run i)) q30 (@Rep.reidx _ q20 _ i q18 q19 q21) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
                                      (@Stage.atSlot._proof_1 z (stage x) i) _ q31 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@Tok.slot._proof_1 z t) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ q22 q25 q23) :);
                                      have q34 := (Transfer.tr_eq _ _ (Stage.atSlot (stage x) i) (Tok.slot t) _ _ q32 q33 :); have q80 := (fun (q35 : Reidx q21.stage) (q36 : ∀ (i : ShelfModel.Sample), (Bundle.ctx (q11 (q17.run (q21.run
                                      (q35.run i))))).slot (q18 (q21.run (q35.run i))) = Catalog.Slot.key (q22 (q35.run i))) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run
                                      (q17.run (q21.run (q35.run i)))))) (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ _ _ z.f _ q24 q35) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _
                                      (fun i => q5 (q10.run (q17.run (q21.run (q35.run i))))) q70 (Rep.reidx q26 q35) :); have q72 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q11 q12 q17) q21) q35 :);
                                      have q73 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q11 (q17.run (q21.run (q35.run i)))) q71 q72 :);
                                      have q74 := (Transfer.Prog.models_push _ (fun ρ => (Bundle.ctx ρ.2).I) q20 _ i _ (fun i => q18 (q21.run (q35.run i))) q73 (@Rep.reidx _ q20 _ i _ (@Rep.reidx _ q20 _ i q18 q19 q21) q35) :);
                                      have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q69) _ q74 :); have q76 := (Transfer.tr_eq _ _ (tok x i) _ _ _ q75 (@Rep.reidx _ _ _ t q22 q23 q35) :); have q78 := (fun
                                      (q77 : ShelfModel.Sample) => q0 _ _ _ _ (q36 q77) :); (Transfer.doneBase q35.stage _ (Transfer.finish _ _ q76 q78) :) :); (Transfer.dischargeProof _ _ _ e _ q34 q80 :) :); (Transfer.discharge _ _
                                      (toks z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx
                                      (Rep.reidx q3 q4) q10) q17))) q81 :) :); (Transfer.discharge _ _ q20 _ _ q16 q83 :) :); (Transfer.discharge _ _ (batches a) _ _ q9 q84 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _
                                      (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q85 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q87 :)
                                    exact Transfer.doneClose _ _ q89); clear x active h i t g e; intro capture capture x i t e); exact Catalog.Slot.key.inj e]

theorem fits (h : x.Ready) : x.Fits := x.fits_iff.mpr fun i => (active h i).fits

theorem depth (h : x.Ready) : x.depth ≼ z.A := by
  have : x.depth = 0 ∨ ∃ i, x.depth = (x.tok i).depth := by
    (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) {x : Bundle (Catalog.tokens capture.C) capture_1}, dmax capture x.l = OfNat.ofNat (nat_lit 0) ∨ ∃ (i : (Bundle.ctx x).I), dmax capture x.l = Nat.cast (Catalog.Tok.depth
       (x.l.slot i)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q13 := batches a
        have q35 := fun (q14 : ShelfModel.Stage) => have q33 := (fun (q15 : ShelfModel.Sample → Frame) (q16 : Rep q14 z.f q15) => have q31 := (fun (q17 : Reidx q14) (q18 : (i : ShelfModel.Sample) → Shape (q15 (q17.run i)).g)
          (q19 : Rep q17.stage a.val q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q15 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q16 q17) :);
          have q21 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q18 q20 q19 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q21 :); have q30 := (fun
          (q23 : Reidx q17.stage) (q24 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q15 (q17.run (q23.run i))).C) (q18 (q23.run i))) (q25 : Rep q23.stage x q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q15 (q17.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q16 q17) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _
          (fun i => q18 (q23.run i)) q26 (@Rep.reidx _ _ _ a.val q18 q19 q23) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q13 _ x _ q24 q27 q25 :); have q29 := (Transfer.Prog.fits _ (fun ρ =>
          ℝ) (fun ρ => dmax ρ.1.1.2 ρ.2.l) _ (fixed ℝ) _ q28 (@Transfer.tr_std q23.stage Type ℝ) :); (Transfer.doneBase q23.stage _ q29 :) :); (Transfer.discharge _ _ q13 _ _ q22 q30 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _
          (@Transfer.Prog.rep_readType q14 _ _ _ _ (@Transfer.Prog.models_push q14 (PUnit.{1}) _ _ _ z.f _ q15 (@Transfer.Prog.models_empty q14) q16)) q31 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type 2) Frame) q33 :)
        have q101 := fun (q1 : ShelfModel.Stage) => have q99 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q97 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
          (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
          have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :); have q96 := (fun
          (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _
          (fun i => q5 (q10.run i)) q36 (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q13 _ x _ q11 q37 q12 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q35) _ q38 :); have q40 := (Transfer.tr_eq _ _ (Batch.depth x) _ _ _ q39 (@Transfer.tr_std q10.stage ℝ 0) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ q38 :);
          have q42 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f)
          (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run i))⟩) (fun i => Bundle.ctx (q11 i)) q36 q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q42 :); have q90 := (fun (q44 : Obj.El (Stage.idx (stage x)))
          (q45 : Reidx q10.stage) (q46 : (i : ShelfModel.Sample) → (Bundle.ctx (q11 (q45.run i))).I) (q47 : Rep q45.stage q44 q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
          (q10.run (q45.run i)))) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q45) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run
          (q45.run i))) q48 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q10) q45) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q13 _ x _ (fun i => q11 (q45.run i)) q49
          (Rep.reidx q12 q45) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ q50 :); have q85 := (fun (q52 : ShelfModel.Stage) => have q83 := (fun (q53 : ShelfModel.Sample → Frame)
          (q54 : Rep q52 z.f q53) => have q81 := (fun (q55 : Reidx q52) (q56 : (i : ShelfModel.Sample) → Shape (q53 (q55.run i)).g) (q57 : Rep q55.stage a.val q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q53 (q55.run i)) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q54 q55) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q56 q58 q57 :);
          have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q59 :); have q80 := (fun (q61 : Reidx q55.stage) (q62 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q53 (q55.run (q61.run i))).C)
          (q56 (q61.run i))) (q63 : Rep q61.stage x q62) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q53 (q55.run (q61.run i))) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx
          (Rep.reidx q54 q55) q61) :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ (@Transfer.Prog.models_push _ _ _ q13 _ x _ q62 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q64
          (@Rep.reidx _ _ _ a.val q56 q57 q61)) q63) :); have q66 := (@Transfer.Prog.models_push q61.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q53 (q55.run (q61.run i))⟩) (fun i => Bundle.ctx (q62 i)) q64 q65 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q66 :);
          have q78 := (fun (q68 : Reidx q61.stage) (q69 : (i : ShelfModel.Sample) → (Bundle.ctx (q62 (q68.run i))).I) (q70 : Rep q68.stage q44 q69) => have q71 := (Rep.reidx (Rep.reidx (Rep.reidx q54 q55) q61) q68 :);
          have q72 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q53 (q55.run (q61.run (q68.run i)))) (@Transfer.Prog.models_empty q68.stage) q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q56 (q61.run (q68.run i))) q72 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q56 q57 q61) q68) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) q13 _ x _ (fun i => q62 (q68.run i)) q73 (Rep.reidx q63 q68) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => (Bundle.ctx ρ.2).I) (Stage.idx (stage x)) _ q44 _ q69 q74 q70 :);
          have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Catalog.Tok ρ.2.C) _ _ q72 :); have q77 := (@Transfer.Prog.fits q68.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) × (Bundle.ctx ρ.2).I) (fun ρ => (Catalog.tokens ρ.1.1.1.2.C).Key) (fun ρ => ρ.1.2.l.slot ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => (Bundle.ctx ρ.2).I) (Stage.idx (stage x)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q13 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) q44) (toks z) (fun i => ⟨⟨⟨⟨PUnit.unit, q53 (q55.run (q61.run
          (q68.run i)))⟩, q56 (q61.run (q68.run i))⟩, q62 (q68.run i)⟩, q69 i⟩) q75 q76 :); (Transfer.doneBase q68.stage _ q77 :) :); (Transfer.discharge _ _ (Stage.idx (stage x)) _ _ q67 q78 :) :);
          (Transfer.discharge _ _ q13 _ _ q60 q80 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q52 _ _ _ _ (@Transfer.Prog.models_push q52 (PUnit.{1}) _ _ _ z.f _ q53
          (@Transfer.Prog.models_empty q52) q54)) q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 (Type 2) Frame) q83 :) :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q85) _
          (@Transfer.Prog.models_push _ _ _ _ _ q44 _ q46 q50 q47) :); have q87 := (@Transfer.Prog.models_push q45.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Catalog.Tok ρ.2.C) (toks z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) (tok x q44) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q45.run i)))⟩) (fun i => (q11 (q45.run i)).l.slot (q46 i)) q48 q86 :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Tok.depth._proof_1 z (tok x q44)) _ q87 :); (Transfer.tr_eq _ _ (Batch.depth x) (Tok.depth (tok x q44)) _ _ q51 q88 :) :); have q91 := (@Transfer.tr_ex q10.stage (Stage.idx (stage x)) (fun i => (Bundle.ctx (q11 i)).I) (fun i =>
          Batch.depth x = Tok.depth (tok x i)) (fun i i_1 => dmax (q2 (q4.run (q10.run i))) (q11 i).l = Nat.cast (Catalog.Tok.depth ((q11 i).l.slot i_1))) q43 q90 :); have q94 := (fun (q92 : ShelfModel.Sample) => @q0 (q2 (q4.run
          (q10.run q92))) (q5 (q10.run q92)) (q11 q92) :); have q95 := (Transfer.finish _ _ (Transfer.tr_or _ _ _ _ q40 q91) q94 :); (Transfer.doneBase q10.stage _ q95 :) :); (Transfer.discharge _ _ q13 _ _ q9 q96 :) :);
          (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q97 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q99 :)
        exact Transfer.doneClose _ _ q101); clear x depth h; intro capture capture x)
    rcases isEmpty_or_nonempty x.l.I with n|n
    · left; simp [dmax]
    · obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => (x.l.slot i).depth)
      exact .inr ⟨i,congrArg (Nat.cast : ℕ → ℝ) e⟩
  rcases this with e|⟨i,e⟩
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     have q6 := fun (q3 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) (Batch.depth x) z.A) => Tropic.Step.cmp_z _ _ _ _ q3 e
     have q7 := fun (q1 : ¬Grow 2 (Batch.depth x) z.A) => q1 (Classical.byContradiction q6)
     exact Classical.byContradiction q7)
  · rw [e]; exact (h.active i).depth

theorem good (h : x.Ready) : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (fun ρ => Inv.Palette.GoodLot
  (delta% (delta% (delta% ρ.1).1).2).toPalette (delta% ρ.2).l) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (batches a)
  (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) x)) := by
  have a := fun i => (h.active i).good
  (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) {x : Bundle (Catalog.tokens capture.C) capture_1}, Fintype.card (Bundle.ctx x).I ≤ capture.s.M ∧ SlotList.size
     (Bundle.ctx x).toSlotList ≤ capture.s.M ^ 5 → (∀ (i : (Bundle.ctx x).I), Inv.Palette.Good capture.toPalette (x.l.slot i)) → Inv.Palette.GoodLot capture.toPalette x.l from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q26 := Stage.idx (stage x)
      have q93 := fun (q1 : ShelfModel.Stage) => have q91 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q89 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
        (q6 : Rep q4.stage qi1.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ qi1.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :); have q88 := (fun
        (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z qi1 x) _
        (@Transfer.Prog.models_push _ _ _ _ _ x _ q11 (@Transfer.Prog.models_push _ _ _ _ _ qi1.val _ _ q13 (@Rep.reidx _ _ _ qi1.val q5 q6 q10)) q12) :); have q15 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Frame) (fun ρ =>
        Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run i))⟩) (fun i => Bundle.ctx
        (q11 i)) q13 q14 :); have q16 := (Transfer.Prog.tr_readProp _ ((fun ρ => Fintype.card ρ.2.I ≤ ρ.1.2.s.M ∧ SlotList.size ρ.2.toSlotList ≤ ρ.1.2.s.M ^ 5 : ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
        (Catalog.tokens ρ.2.C)) → Prop)) :) _ _ q15 :); have q86 := (fun (q17 : Reidx q10.stage) (q18 : (∀ (i : ShelfModel.Sample), Fintype.card (Bundle.ctx (q11 (q17.run i))).I ≤ (q2 (q4.run (q10.run (q17.run i)))).s.M ∧ SlotList.size
        (Bundle.ctx (q11 (q17.run i))).toSlotList ≤ (q2 (q4.run (q10.run (q17.run i)))).s.M ^ 5 :)) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q17.run i))))
        (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ qi1.val _ (fun i => q5 (q10.run (q17.run i))) q19
        (@Rep.reidx _ _ _ qi1.val _ (@Rep.reidx _ _ _ qi1.val q5 q6 q10) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches qi1) _ x _ (fun i => q11 (q17.run i)) q20
        (Rep.reidx q12 q17) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z qi1 x) _ q21 :); have q23 := (@Transfer.Prog.models_push q17.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
        (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q17.run i)))⟩) (fun i => Bundle.ctx (q11
        (q17.run i))) q19 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q23 :); have q72 := (fun (q25 : Obj.El q26) (q27 : Reidx q17.stage) (q28 : (i : ShelfModel.Sample) → (Bundle.ctx (q11 (q17.run
        (q27.run i)))).I) (q29 : Rep q27.stage q25 q28) => have q62 := (fun (q30 : ShelfModel.Stage) => have q60 := (fun (q31 : ShelfModel.Sample → Frame) (q32 : Rep q30 z.f q31) => have q58 := (fun (q33 : Reidx q30)
        (q34 : (i : ShelfModel.Sample) → Shape (q31 (q33.run i)).g) (q35 : Rep q33.stage qi1.val q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q31 (q33.run i))
        (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q32 q33) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ qi1.val _ q34 q36 q35 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q37 :); have q57 := (fun (q39 : Reidx q33.stage) (q40 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q31 (q33.run (q39.run i))).C) (q34 (q39.run i))) (q41 : Rep q39.stage x q40) =>
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q31 (q33.run (q39.run i))) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx q32 q33) q39) :);
        have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z qi1 x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ q40 (@Transfer.Prog.models_push _ _ _ _ _ qi1.val _ _ q42 (@Rep.reidx _ _ _ qi1.val q34 q35 q39)) q41) :);
        have q44 := (@Transfer.Prog.models_push q39.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f)
        (stage x) (fun i => ⟨PUnit.unit, q31 (q33.run (q39.run i))⟩) (fun i => Bundle.ctx (q40 i)) q42 q43 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q44 :); have q56 := (fun (q46 : Reidx q39.stage)
        (q47 : (i : ShelfModel.Sample) → (Bundle.ctx (q40 (q46.run i))).I) (q48 : Rep q46.stage q25 q47) => have q49 := (Rep.reidx (Rep.reidx (Rep.reidx q32 q33) q39) q46 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q31 (q33.run (q39.run (q46.run i)))) (@Transfer.Prog.models_empty q46.stage) q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ qi1.val _ (fun i => q34 (q39.run
        (q46.run i))) q50 (@Rep.reidx _ _ _ qi1.val _ (@Rep.reidx _ _ _ qi1.val q34 q35 q39) q46) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches qi1) _ x _ (fun i => q40 (q46.run i)) q51
        (Rep.reidx q41 q46) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => (Bundle.ctx ρ.2).I) q26 _ q25 _ q47 q52 q48 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Catalog.Tok ρ.2.C) _ _ q50 :);
        have q55 := (@Transfer.Prog.fits q46.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × (Bundle.ctx ρ.2).I) (fun ρ => (Catalog.tokens ρ.1.1.1.2.C).Key) (fun ρ => ρ.1.2.l.slot ρ.2)
        (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => (Bundle.ctx ρ.2).I) q26 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) (batches qi1) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) qi1.val) x) q25)
        (toks z) (fun i => ⟨⟨⟨⟨PUnit.unit, q31 (q33.run (q39.run (q46.run i)))⟩, q34 (q39.run (q46.run i))⟩, q40 (q46.run i)⟩, q47 i⟩) q53 q54 :); (Transfer.doneBase q46.stage _ q55 :) :); (Transfer.discharge _ _ q26 _ _ q45 q56 :) :);
        (Transfer.discharge _ _ (batches qi1) _ _ q38 q57 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q30 _ _ _ _ (@Transfer.Prog.models_push q30 (PUnit.{1}) _ _ _ z.f _ q31
        (@Transfer.Prog.models_empty q30) q32)) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type 2) Frame) q60 :) :); have q63 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) q27 :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q17.run (q27.run i))))) (@Transfer.Prog.models_empty q27.stage) q63 :); have q65 := (Rep.reidx
        (@Rep.reidx _ _ _ qi1.val _ (@Rep.reidx _ _ _ qi1.val q5 q6 q10) q17) q27 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ qi1.val _ (fun i => q5 (q10.run (q17.run (q27.run i)))) q64 q65 :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches qi1) _ x _ (fun i => q11 (q17.run (q27.run i))) q66 (@Rep.reidx _ _ _ x _ (Rep.reidx q12 q17) q27) :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => (Bundle.ctx ρ.2).I) q26 _ q25 _ q28 q67 q29 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ q68 :);
        have q70 := (@Transfer.Prog.models_push q27.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Catalog.Tok ρ.2.C) (toks z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (tok x q25) (fun i =>
        ⟨PUnit.unit, q2 (q4.run (q10.run (q17.run (q27.run i))))⟩) (fun i => (q11 (q17.run (q27.run i))).l.slot (q28 i)) q64 q69 :); (Transfer.Prog.tr_readProp _ (fun ρ => Inv.Palette.Good ρ.1.2.toPalette ρ.2) _ _ q70 :) :);
        have q73 := (@Transfer.tr_all q17.stage q26 (fun i => (Bundle.ctx (q11 (q17.run i))).I) (fun i => Tok.Good (tok x i)) (fun i i_1 => Inv.Palette.Good (q2 (q4.run (q10.run (q17.run i)))).toPalette ((q11
        (q17.run i)).l.slot i_1)) q24 q72 :); have q85 := (fun (q74 : Reidx q17.stage) (q75 : ∀ (i : ShelfModel.Sample) (i_1 : (Bundle.ctx (q11 (q17.run (q74.run i)))).I), Inv.Palette.Good (q2 (q4.run (q10.run (q17.run
        (q74.run i))))).toPalette ((q11 (q17.run (q74.run i))).l.slot i_1)) => have q76 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) q74 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
        (fun i => q2 (q4.run (q10.run (q17.run (q74.run i))))) (@Transfer.Prog.models_empty q74.stage) q76 :); have q78 := (Rep.reidx (@Rep.reidx _ _ _ qi1.val _ (@Rep.reidx _ _ _ qi1.val q5 q6 q10) q17) q74 :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ qi1.val _ (fun i => q5 (q10.run (q17.run (q74.run i)))) q77 q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) (batches qi1) _ x _ (fun i => q11 (q17.run (q74.run i))) q79 (@Rep.reidx _ _ _ x _ (Rep.reidx q12 q17) q74) :); have q81 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Inv.Palette.GoodLot ρ.1.1.2.toPalette ρ.2.l) _ _ q80 :); have q83 := (fun (q82 : ShelfModel.Sample) => q0 _ _ (q18 (q74.run q82)) (q75 q82) :); (Transfer.doneBase q74.stage _ (Transfer.finish _ _ q81 q83) :) :);
        (Transfer.dischargeProof _ _ _ a _ q73 q85 :) :); (Transfer.dischargeProof _ _ _ (Stage.Sound.size h) _ q16 q86 :) :); (Transfer.discharge _ _ (batches qi1) _ _ q9 q88 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q91 :)
      exact Transfer.doneClose _ _ q93); clear x good h a; intro capture capture x s a)
  exact ⟨s.1,a⟩
