-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Ready

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

def plain (a : z.Reg) : z.Voices a := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Voice (delta% ρ.2)) (fun ρ => Voice.std (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape
  (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (Input.Voices z a) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2
                                             (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                             (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                             Voice ρ.2) _ _ q8 :); have q10 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) (fun ρ => Voice.std ρ.2) (Transfer.Prog.push
                                             ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) (Input.Voices z a) (fun i =>
                                             ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 q9 :); (Transfer.doneBase q4.stage _ q10 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                             (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q13 :)
                                           exact Transfer.doneClose _ _ q15))

namespace Batch

variable (x : Batch a)

abbrev rate (ω : Oracle.Eye) := x.stage.rate ω

theorem rate_le (h : x.Ready) (ω : Oracle.Eye) : x.rate ω ≤ z.G.res (z.sz a) := by
  refine (h.rate_reads ω).le (reads_const (by (set_option backward.isDefEq.respectTransparency false in
                                               have q2 := fun (q1 : ¬Scale.Mod z.G (Input.sz z a)) => q1 (And.right (Input.sz_mod z a))
                                               exact Classical.byContradiction q2))) h.on ?_
  (suffices q0 : ∀ (F : Frame) (capture : Shape F.g) (x : Bundle (Catalog.tokens F.C) capture) (w : Oracle.World), Window F (Bundle.ctx x) w → (fun w => ∑ i, Db.rate (F.reader.table w) ((Bundle.ctx x).slot i)) w ≤ (fun x =>
     Shape.vol capture) w from (by
      set_option backward.isDefEq.respectTransparency false in
      let q27 := fixed ℝ
      let q35 := iconst Oracle.Worlds (Input.sz z a)
      have q36 := @iconst._proof_1 q27 Oracle.Worlds (Input.sz z a)
      have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q54 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q52 := (fun
        (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q6.run i))).g) (q8 : Rep q6.stage a.val q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run i)))
        (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q7 q9 q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q10 :); have q51 := (fun (q12 : Reidx q6.stage) (q13 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q6.run (q12.run i)))).C) (q7 (q12.run i))) (q14 : Rep q12.stage x q13) =>
        have q45 := (fun (q15 : Obj.El Oracle.Worlds) (q16 : Reidx q12.stage) (q17 : ShelfModel.Sample → Oracle.World) (q18 : Rep q16.stage q15 q17) => have q19 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q12) q16 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q12.run (q16.run i))))) (@Transfer.Prog.models_empty q16.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q7 (q12.run (q16.run i))) q20 (Rep.reidx (@Rep.reidx _ _ _ a.val q7 q8 q12) q16) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2)
        (batches a) _ x _ (fun i => q13 (q16.run i)) q21 (@Rep.reidx _ _ _ x q13 q14 q16) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ q22 :); have q24 := (@Transfer.Prog.models_push q16.stage
        ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run (q6.run
        (q12.run (q16.run i))))⟩) (fun i => Bundle.ctx (q13 (q16.run i))) q20 q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ q15 _ q17 q24 q18 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Window ρ.1.1.2 ρ.1.2 ρ.2) _ _ q25 :); have q28 := (@ieval._proof_1 Oracle.Worlds q27 (Stage.rateRead (stage x)) q15 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.rateRead._proof_1 z (stage x)) _ q24 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std q16.stage Type Oracle.World) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q27 _ (fun i => ℝ) q30 (@Transfer.tr_std q16.stage Type ℝ) :); have q32 := (@Transfer.Prog.models_push q16.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr Oracle.Worlds q27) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q27) (Stage.rateRead (stage x)) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => ∑ i_1, Db.rate ((q2 (q4.run (q6.run (q12.run (q16.run i))))).reader.table w)
        ((Bundle.ctx (q13 (q16.run i))).slot i_1)) q31 q29 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q15 _ q17 q32 q18 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (ieval
        (Stage.rateRead (stage x)) q15) _ (fun i => ∑ i_1, Db.rate ((q2 (q4.run (q6.run (q12.run (q16.run i))))).reader.table (q17 i)) ((Bundle.ctx (q13 (q16.run i))).slot i_1)) (@Transfer.Prog.models_empty q16.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q33) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z a.val) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q20 (Rep.reidx (@Rep.reidx _ _ _ a.val q7 q8 q12) q16)) :);
        have q38 := (@Transfer.Prog.models_push q16.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2) q27 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q27) (Input.sz z a) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i => Shape.vol (q7 (q12.run (q16.run i)))) q31 q37 :);
        have q39 := (@Transfer.Prog.models_push q16.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr Oracle.Worlds q27) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q27) q35 (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i x => Shape.vol (q7 (q12.run (q16.run i)))) q31
        (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q38) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q15 _ q17 q39 q18 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 Oracle.Worlds q27 q35 q15) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (ieval q35 q15) _ (fun i => Shape.vol (q7 (q12.run (q16.run i)))) q34 q41 :); have q43 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q42 :); (Transfer.tr_arrow (window (stage x) q15) _ _ _ q26 q43 :) :); have q46 := (Transfer.tr_all _ _ (fun w => window (stage x) w → ieval (Stage.rateRead (stage x)) w ≤ ieval q35 w) (fun i w => Window
        (q2 (q4.run (q6.run (q12.run i)))) (Bundle.ctx (q13 i)) w → ∑ i_1, Db.rate ((q2 (q4.run (q6.run (q12.run i)))).reader.table w) ((Bundle.ctx (q13 i)).slot i_1) ≤ Shape.vol (q7 (q12.run i)))
        (@Transfer.tr_std q12.stage Type Oracle.World) q45 :); have q49 := (fun (q47 : ShelfModel.Sample) => q0 (q2 (q4.run (q6.run (q12.run q47)))) (q7 (q12.run q47)) (q13 q47) :); (Transfer.doneBase q12.stage _
        (Transfer.finish _ _ q46 q49) :) :); (Transfer.discharge _ _ (batches a) _ _ q11 q51 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q52 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q54 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q56 :)
      exact Transfer.doneClose _ _ q58); clear x rate_le h; intro F capture x)
  rintro w ⟨m,p,_,k⟩
  rw [x.vol]
  refine Finset.sum_le_sum fun i _ => p.cap _ ?_
  obtain ⟨_,t,e⟩ := k i; rwa [Catalog.Slot.key.inj e]

def duet (r : z.Voices a) : Scan (x.stage.prod x.stage) :=
  Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) × Voice (delta% (delta% ρ.1).2)) (fun ρ => Shot (Ctx.prod (Bundle.ctx
    (delta% (delta% ρ.1).2)) (Bundle.ctx (delta% (delta% ρ.1).2))).Ω) (fun ρ => { Dest := (delta% ρ.2).Band, fn := fun u => (delta% ρ.2).code (delta% u.1) - (delta% ρ.2).code (delta% u.2) }) (Transfer.Prog.push
    ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (fun ρ => Voice (delta% (delta% ρ.1).2)) (Input.Voices z a) (Transfer.Prog.push
    ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) x) r) (scans (Stage.prod (stage x) (stage x))) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q23 := stage x
       have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q34 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
         (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q8 :); have q32 := (fun (q10 : Reidx q4.stage)
         (q11 : (i : ShelfModel.Sample) → Voice (q5 (q10.run i))) (q12 : Rep q10.stage r q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i)))
         (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run i)) q13
         (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q14 :); have q31 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → Bundle
         (Catalog.tokens (q2 (q4.run (q10.run (q16.run i)))).C) (q5 (q10.run (q16.run i)))) (q18 : Rep q16.stage x q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run
         (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run
         (q16.run i))) q19 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q10) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ q17 q20 q18 :);
         have q22 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Input.Voices z a) _ r _ (fun i => q11 (q16.run i)) q21 (Rep.reidx q12 q16) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ q21 :);
         have q25 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q23
         (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q16.run i)))⟩) (fun i => Bundle.ctx (q17 i)) q19 q24 :); have q26 := (@Transfer.Prog.models_push q16.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
         (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
         (fixed Frame) Transfer.Prog.empty z.f) q23) q23 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q10.run (q16.run i)))⟩, Bundle.ctx (q17 i)⟩) (fun i => Bundle.ctx (q17 i)) q25 q24 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
         (@Stage.prod._proof_1 z q23 q23) _ q26 :); have q28 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
         (fixed Frame) Transfer.Prog.empty z.f) (Stage.prod q23 q23) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q16.run i)))⟩) (fun i => Ctx.prod (Bundle.ctx (q17 i)) (Bundle.ctx (q17 i))) q19 q27 :);
         have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q28 :); have q30 := (@Transfer.Prog.fits q16.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Voice ρ.1.2)
         (fun ρ => Shot (Ctx.prod (Bundle.ctx ρ.1.2) (Bundle.ctx ρ.1.2)).Ω) (fun ρ => { Dest := ρ.2.Band, fn := fun u => ρ.2.code u.1 - ρ.2.code u.2 }) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
         (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Voice ρ.1.2) (Input.Voices z a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push
         ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) r) (scans (Stage.prod q23 q23)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run
         (q10.run (q16.run i)))⟩, q5 (q10.run (q16.run i))⟩, q17 i⟩, q11 (q16.run i)⟩) q22 q29 :); (Transfer.doneBase q16.stage _ q30 :) :); (Transfer.discharge _ _ (batches a) _ _ q15 q31 :) :); (Transfer.discharge _ _
         (Input.Voices z a) _ _ q9 q32 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q34 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q36 :)
       exact Transfer.doneClose _ _ q38))

/-- Voice flatness via entropy of difference, all Eyes. -/
def Clear (r : z.Voices a) :=
  x.Ready ∧ ∀ ω, (x.duet r).h ω ≤ x.rate ω

variable {x}

theorem Clear.sings {r} (h : x.Clear r) : x.Sings r := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [show rawShape (x.slot r).tag = a.val from by (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) {x : Bundle (Catalog.tokens capture.C) capture_1} {r : Voice capture_1}, (Kiln.slot x r).tag.a = capture_1 from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q38 := (fun (q4 : Reidx q1)
                                                           (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
                                                           (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :);
                                                           have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :); have q37 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle
                                                           (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
                                                           (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
                                                           (Input.shapes z) _ a.val _ (fun i => q5 (q10.run i)) q13 (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q14 :);
                                                           have q35 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → Voice (q5 (q10.run (q16.run i)))) (q18 : Rep q16.stage r q17) => have q19 := (Transfer.Prog.models_push _
                                                           (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q16) :);
                                                           have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters
                                                           (q2 (q4.run (q10.run (q16.run i))))) (@Transfer.Prog.models_empty q16.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _
                                                           (fun i => q5 (q10.run (q16.run i))) q19 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q10) q16) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Bundle
                                                           (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q11 (q16.run i)) q22 (Rep.reidx q12 q16) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2)
                                                           (Input.Voices z a) _ r _ q17 q23 q18 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@slot._proof_1 z a x r) _ q24 :); have q26 := (@Transfer.Prog.models_push q16.stage
                                                           ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Key ρ.2) (keys (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) (slot x r)
                                                           (fun i => ⟨PUnit.unit, letters (q2 (q4.run (q10.run (q16.run i))))⟩) (fun i => Kiln.slot (q11 (q16.run i)) (q17 i)) q21 q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
                                                           (@Key.tag._proof_1 (abc z) (slot x r)) _ q26 :); have q28 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Frame) (fun ρ => (letters ρ.2).Tag) (tags (abc z))
                                                           (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Key.tag (slot x r)) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q16.run i)))⟩) (fun i =>
                                                           (Kiln.slot (q11 (q16.run i)) (q17 i)).tag) q19 q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawShape._proof_1 z (Key.tag (slot x r))) _ q28 :);
                                                           have q30 := (Transfer.tr_eq _ _ (rawShape (Key.tag (slot x r))) _ _ _ q29 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q10) q16) :); have q33 := (fun
                                                           (q31 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run (q16.run q31)))) (q5 (q10.run (q16.run q31))) (q11 (q16.run q31)) (q17 q31) :); (Transfer.doneBase q16.stage _
                                                           (Transfer.finish _ _ q30 q33) :) :); (Transfer.discharge _ _ (Input.Voices z a) _ _ q15 q35 :) :); (Transfer.discharge _ _ (batches a) _ _ q9 q37 :) :); (Transfer.discharge _ _
                                                           (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q38 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q40 :)
                                                         exact Transfer.doneClose _ _ q42); clear x sings r h; intro capture capture x r); rfl]
    exact a.property
  · intro ω d md
    let t := raw (x.slot r).tag d
    have e : t.stage = x.stage := by (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) {x : Bundle (Catalog.tokens capture.C) capture_1} {r : Voice capture_1} (d : ℝ), (seed (Kiln.slot x r).tag d).c = Bundle.ctx x from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q46 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2
                                           (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                           (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
                                           (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :); have q45 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i)))
                                           (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
                                           (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run i)) q13 (@Rep.reidx _ _ _ a.val q5 q6 q10) :);
                                           have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q14 :); have q43 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → Voice (q5 (q10.run (q16.run i))))
                                           (q18 : Rep q16.stage r q17) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage)
                                           (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q16) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                           (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q4.run (q10.run (q16.run i))))) (@Transfer.Prog.models_empty q16.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
                                           (Input.shapes z) _ a.val _ (fun i => q5 (q10.run (q16.run i))) q21 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q10) q16) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Bundle
                                           (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q11 (q16.run i)) q24 (Rep.reidx q12 q16) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2)
                                           (Input.Voices z a) _ r _ q17 q25 q18 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@slot._proof_1 z a x r) _ q26 :); have q28 := (@Transfer.Prog.models_push q16.stage
                                           ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Key ρ.2) (keys (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) (slot x r) (fun i =>
                                           ⟨PUnit.unit, letters (q2 (q4.run (q10.run (q16.run i))))⟩) (fun i => Kiln.slot (q11 (q16.run i)) (q17 i)) q23 q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@Key.tag._proof_1 (abc z)
                                           (slot x r)) _ q28 :); have q30 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Frame) (fun ρ => (letters ρ.2).Tag) (tags (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                           (fixed Frame) Transfer.Prog.empty z.f) (Key.tag (slot x r)) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q16.run i)))⟩) (fun i => (Kiln.slot (q11 (q16.run i)) (q17 i)).tag) q21 q29 :);
                                           have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ q25 :); have q41 := (fun (q19 : ShelfModel.Sample → ℝ) (q20 : Rep q16.stage d q19) =>
                                           have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q19 q30 q20 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@raw._proof_1 z (Key.tag (slot x r)) d) _ q31 :);
                                           have q33 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                           (fixed Frame) Transfer.Prog.empty z.f) t (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q16.run i)))⟩) (fun i => seed (Kiln.slot (q11 (q16.run i)) (q17 i)).tag (q19 i)) q21 q32 :);
                                           have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.stage._proof_1 z t) _ q33 :); have q36 := (Transfer.tr_eq _ _ (Bed.stage t) (stage x) _ _ q34 q35 :); have q39 := (fun
                                           (q37 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run (q16.run q37)))) (q5 (q10.run (q16.run q37))) (q11 (q16.run q37)) (q17 q37) (q19 q37) :); (Transfer.doneBase q16.stage _
                                           (Transfer.finish _ _ q36 q39) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage Type ℝ) q41 :) :); (Transfer.discharge _ _ (Input.Voices z a) _ _ q15 q43 :) :);
                                           (Transfer.discharge _ _ (batches a) _ _ q9 q45 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                           (@Transfer.Prog.models_empty q1) q3)) q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q48 :)
                                         exact Transfer.doneClose _ _ q50); clear x sings r h d md t; intro capture capture x r d); rfl
    have k : t.Ready := ⟨by rw [e]; exact h.1, fun i => by
      rwa [show t.start i = d from by (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) {x : Bundle (Catalog.tokens capture.C) capture_1} {r : Voice capture_1} (d : ℝ) (i : (seed (Kiln.slot x r).tag d).c.I), (seed
                                         (Kiln.slot x r).tag d).s i = d from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          let q22 := slot x r
                                          have q73 := fun (q1 : ShelfModel.Stage) => have q71 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q69 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2
                                            (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                            (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
                                            (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :); have q68 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i)))
                                            (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
                                            (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run i)) q13 (@Rep.reidx _ _ _ a.val q5 q6 q10) :);
                                            have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q14 :); have q66 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → Voice (q5 (q10.run (q16.run i))))
                                            (q18 : Rep q16.stage r q17) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage)
                                            (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q16) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                            (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q4.run (q10.run (q16.run i))))) (@Transfer.Prog.models_empty q16.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
                                            (Input.shapes z) _ a.val _ (fun i => q5 (q10.run (q16.run i))) q21 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q10) q16) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Bundle
                                            (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q11 (q16.run i)) q25 (Rep.reidx q12 q16) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2)
                                            (Input.Voices z a) _ r _ q17 q26 q18 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@slot._proof_1 z a x r) _ q27 :); have q29 := (@Transfer.Prog.models_push q16.stage
                                            ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Key ρ.2) (keys (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) q22 (fun i =>
                                            ⟨PUnit.unit, letters (q2 (q4.run (q10.run (q16.run i))))⟩) (fun i => Kiln.slot (q11 (q16.run i)) (q17 i)) q24 q28 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@Key.tag._proof_1
                                            (abc z) q22) _ q29 :); have q31 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Frame) (fun ρ => (letters ρ.2).Tag) (tags (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                            (fixed Frame) Transfer.Prog.empty z.f) (Key.tag q22) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q16.run i)))⟩) (fun i => (Kiln.slot (q11 (q16.run i)) (q17 i)).tag) q21 q30 :); have q64 := (fun
                                            (q19 : ShelfModel.Sample → ℝ) (q20 : Rep q16.stage d q19) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q19 q31 q20 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
                                            (@raw._proof_1 z (Key.tag q22) d) _ q32 :); have q34 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z)
                                            (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) t (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q16.run i)))⟩) (fun i => seed (Kiln.slot (q11 (q16.run i))
                                            (q17 i)).tag (q19 i)) q21 q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.stage._proof_1 z t) _ q34 :); have q36 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Frame)
                                            (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Bed.stage t) (fun i => ⟨PUnit.unit, q2
                                            (q4.run (q10.run (q16.run i)))⟩) (fun i => (seed (Kiln.slot (q11 (q16.run i)) (q17 i)).tag (q19 i)).c) q21 q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q36 :);
                                            have q62 := (fun (q38 : Reidx q16.stage) (q39 : (i : ShelfModel.Sample) → (seed (Kiln.slot (q11 (q16.run (q38.run i))) (q17 (q38.run i))).tag (q19 (q38.run i))).c.I) (q40 : Rep q38.stage i q39) =>
                                            have q41 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q4.run (q10.run (q16.run (q38.run i)))))) (@Transfer.Prog.models_empty q38.stage)
                                            (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx
                                            (Rep.reidx (Rep.reidx q3 q4) q10) q16) q38))) :); have q42 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q16) q38 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                            (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q16.run (q38.run i))))) (@Transfer.Prog.models_empty q38.stage) q42 :); have q44 := (Rep.reidx (@Rep.reidx _ _ _ a.val _
                                            (@Rep.reidx _ _ _ a.val q5 q6 q10) q16) q38 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run (q16.run (q38.run i)))) q43 q44 :);
                                            have q46 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q11 (q16.run (q38.run i))) q45 (@Rep.reidx _ _ _ x _
                                            (Rep.reidx q12 q16) q38) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Input.Voices z a) _ r _ (fun i => q17 (q38.run i)) q46 (Rep.reidx q18 q38) :);
                                            have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@slot._proof_1 z a x r) _ q47 :); have q49 := (@Transfer.Prog.models_push q38.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Key ρ.2) (keys
                                            (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) q22 (fun i => ⟨PUnit.unit, letters (q2 (q4.run (q10.run (q16.run (q38.run i)))))⟩)
                                            (fun i => Kiln.slot (q11 (q16.run (q38.run i))) (q17 (q38.run i))) q41 q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@Key.tag._proof_1 (abc z) q22) _ q49 :);
                                            have q51 := (@Transfer.Prog.models_push q38.stage ((_ : PUnit.{1}) × Frame) (fun ρ => (letters ρ.2).Tag) (tags (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                            (fixed Frame) Transfer.Prog.empty z.f) (Key.tag q22) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q16.run (q38.run i))))⟩) (fun i => (Kiln.slot (q11 (q16.run (q38.run i))) (q17
                                            (q38.run i))).tag) q43 q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q19 (q38.run i)) q51 (Rep.reidx q20 q38) :);
                                            have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@raw._proof_1 z (Key.tag q22) d) _ q52 :); have q54 := (@Transfer.Prog.models_push q38.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym
                                            (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) t (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q16.run (q38.run i))))⟩)
                                            (fun i => seed (Kiln.slot (q11 (q16.run (q38.run i))) (q17 (q38.run i))).tag (q19 (q38.run i))) q43 q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.c.I) (Stage.idx
                                            (Bed.stage t)) _ i _ q39 q54 q40 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.start._proof_1 z t i) _ q55 :); have q57 := (Transfer.tr_eq _ _ (Bed.start t i) _ _ _ q56
                                            (Rep.reidx q20 q38) :); have q60 := (fun (q58 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run (q16.run (q38.run q58))))) (q5 (q10.run (q16.run (q38.run q58)))) (q11 (q16.run (q38.run q58))) (q17
                                            (q38.run q58)) (q19 (q38.run q58)) (q39 q58) :); (Transfer.doneBase q38.stage _ (Transfer.finish _ _ q57 q60) :) :); (Transfer.discharge _ _ (Stage.idx (Bed.stage t)) _ _ q37 q62 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage Type ℝ) q64 :) :); (Transfer.discharge _ _ (Input.Voices z a) _ _ q15 q66 :) :); (Transfer.discharge _ _
                                            (batches a) _ _ q9 q68 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                            (@Transfer.Prog.models_empty q1) q3)) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q71 :)
                                          exact Transfer.doneClose _ _ q73); clear x sings r h d md t e i; intro capture capture x r d i); rfl]⟩
    refine ⟨k,k,Link.timely_refl _,?_⟩
    change (Link.refl t).mix.h ω ≤ t.rate ω
    rw [Bed.rate,e]
    refine le_trans (le_of_eq ?_) (h.2 ω)
    apply Scan.marginal _ _ _ (k.prod k).sound
    (suffices q0 : ∀ (capture : Frame), ∀ (x13 : Shape capture.g), ∀ {x14 : Bundle (Catalog.tokens capture.C) x13}, ∀ {x15 : Voice x13}, ∀ (x16 : ℝ), @Exists ((Slab.prod (seed (Kiln.slot x14 x15).tag x16) (seed
       (Kiln.slot x14 x15).tag x16)).c.Ω → (Ctx.prod (Bundle.ctx x14) (Bundle.ctx x14)).Ω) (fun (f : (Slab.prod (seed (Kiln.slot x14 x15).tag x16) (seed (Kiln.slot x14 x15).tag x16)).c.Ω → (Ctx.prod (Bundle.ctx x14) (Bundle.ctx x14)).Ω) =>
       @And (Ctx.Project (Slab.prod (seed (Kiln.slot x14 x15).tag x16) (seed (Kiln.slot x14 x15).tag x16)).c (Ctx.prod (Bundle.ctx x14) (Bundle.ctx x14)) f) (∀ (x18 : (Slab.prod (seed (Kiln.slot x14 x15).tag x16) (seed
       (Kiln.slot x14 x15).tag x16)).c.Ω), ∀ (b : (Slab.prod (seed (Kiln.slot x14 x15).tag x16) (seed (Kiln.slot x14 x15).tag x16)).c.Ω), @Iff (@Eq (@Shot.Dest ((Slab.prod (seed (Kiln.slot x14 x15).tag x16) (seed
       (Kiln.slot x14 x15).tag x16)).c.Ω) ({ Dest := (seed (Kiln.slot x14 x15).tag x16).A, fn := Slab.mix (seed (Kiln.slot x14 x15).tag x16) (seed (Kiln.slot x14 x15).tag x16) (AddMonoidHom.id (seed (Kiln.slot x14 x15).tag x16).A) }))
       (@Shot.fn ((Slab.prod (seed (Kiln.slot x14 x15).tag x16) (seed (Kiln.slot x14 x15).tag x16)).c.Ω)
       ({ Dest := (seed (Kiln.slot x14 x15).tag x16).A, fn := Slab.mix (seed (Kiln.slot x14 x15).tag x16) (seed (Kiln.slot x14 x15).tag x16) (AddMonoidHom.id (seed (Kiln.slot x14 x15).tag x16).A) }) x18) (@Shot.fn ((Slab.prod (seed
       (Kiln.slot x14 x15).tag x16) (seed (Kiln.slot x14 x15).tag x16)).c.Ω) ({ Dest := (seed (Kiln.slot x14 x15).tag x16).A, fn := Slab.mix (seed (Kiln.slot x14 x15).tag x16) (seed (Kiln.slot x14 x15).tag x16) (AddMonoidHom.id (seed
       (Kiln.slot x14 x15).tag x16).A) }) b)) (@Eq (@Shot.Dest ((Ctx.prod (Bundle.ctx x14) (Bundle.ctx x14)).Ω) ({ Dest := x15.Band, fn := fun u => x15.code u.1 - x15.code u.2 })) (@Shot.fn ((Ctx.prod (Bundle.ctx x14) (Bundle.ctx x14)).Ω)
       ({ Dest := x15.Band, fn := fun u => x15.code u.1 - x15.code u.2 }) (f x18)) (@Shot.fn ((Ctx.prod (Bundle.ctx x14) (Bundle.ctx x14)).Ω) ({ Dest := x15.Band, fn := fun u => x15.code u.1 - x15.code u.2 }) (f b))))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q43 := Stage.prod (stage x) (stage x)
        have q83 := fun (q49 : ShelfModel.Stage) => have q81 := (fun (q50 : ShelfModel.Sample → Frame) (q51 : Rep q49 z.f q50) => have q79 := (fun (q52 : Reidx q49) (q53 : (i : ShelfModel.Sample) → Shape (q50 (q52.run i)).g)
          (q54 : Rep q52.stage a.val q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q50 (q52.run i)) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx q51 q52) :);
          have q56 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q53 q55 q54 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q56 :); have q77 := (fun (q58 : Reidx q52.stage)
          (q59 : (i : ShelfModel.Sample) → Voice (q53 (q58.run i))) (q60 : Rep q58.stage r q59) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q50 (q52.run (q58.run i)))
          (@Transfer.Prog.models_empty q58.stage) (Rep.reidx (Rep.reidx q51 q52) q58) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q53 (q58.run i)) q61
          (@Rep.reidx _ _ _ a.val q53 q54 q58) :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q62 :); have q76 := (fun (q64 : Reidx q58.stage) (q65 : (i : ShelfModel.Sample) → Bundle
          (Catalog.tokens (q50 (q52.run (q58.run (q64.run i)))).C) (q53 (q58.run (q64.run i)))) (q66 : Rep q64.stage x q65) => have q67 := (Rep.reidx (Rep.reidx (Rep.reidx q51 q52) q58) q64 :); have q68 := (Transfer.Prog.models_push _
          (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q50 (q52.run (q58.run (q64.run i)))) (@Transfer.Prog.models_empty q64.stage) q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _
          (fun i => q53 (q58.run (q64.run i))) q68 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q53 q54 q58) q64) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2)
          (batches a) _ x _ q65 q69 q66 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Input.Voices z a) _ r _ (fun i => q59 (q64.run i)) q70 (Rep.reidx q60 q64) :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Stage.prod._proof_1 z (stage x) (stage x)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q68 (@Transfer.Prog.rep_read _ _ _ _ _ _ (@stage._proof_1 z a x) _ q70))
          (@Transfer.Prog.rep_read _ _ _ _ _ _ (@stage._proof_1 z a x) _ q70)) :); have q73 := (@Transfer.Prog.models_push q64.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q43 (fun i => ⟨PUnit.unit, q50 (q52.run (q58.run (q64.run i)))⟩) (fun i => Ctx.prod (Bundle.ctx (q65 i)) (Bundle.ctx (q65 i))) q68 q72 :);
          have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q73 :); have q75 := (@Transfer.Prog.fits q64.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Voice ρ.1.2)
          (fun ρ => Shot (Ctx.prod (Bundle.ctx ρ.1.2) (Bundle.ctx ρ.1.2)).Ω) (fun ρ => { Dest := ρ.2.Band, fn := fun u => ρ.2.code u.1 - ρ.2.code u.2 }) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Voice ρ.1.2) (Input.Voices z a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) r) (scans q43) (fun i => ⟨⟨⟨⟨PUnit.unit, q50 (q52.run (q58.run
          (q64.run i)))⟩, q53 (q58.run (q64.run i))⟩, q65 i⟩, q59 (q64.run i)⟩) q71 q74 :); (Transfer.doneBase q64.stage _ q75 :) :); (Transfer.discharge _ _ (batches a) _ _ q63 q76 :) :); (Transfer.discharge _ _
          (Input.Voices z a) _ _ q57 q77 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q49 _ _ _ _ (@Transfer.Prog.models_push q49 (PUnit.{1}) _ _ _ z.f _ q50
          (@Transfer.Prog.models_empty q49) q51)) q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49 (Type 2) Frame) q81 :)
        have q100 := fun (q1 : ShelfModel.Stage) => have q98 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q96 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
          (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
          have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :); have q95 := (fun
          (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _
          (fun i => q5 (q10.run i)) q13 (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q14 :); have q93 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → Voice (q5
          (q10.run (q16.run i)))) (q18 : Rep q16.stage r q17) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q4) q10) q16) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2
          (q4.run (q10.run (q16.run i))))) (@Transfer.Prog.models_empty q16.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run (q16.run i))) q21
          (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q10) q16) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q11 (q16.run i)) q24 (Rep.reidx q12 q16) :);
          have q26 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Input.Voices z a) _ r _ q17 q25 q18 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@slot._proof_1 z a x r) _ q26 :);
          have q28 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Key ρ.2) (keys (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) (slot x r)
          (fun i => ⟨PUnit.unit, letters (q2 (q4.run (q10.run (q16.run i))))⟩) (fun i => Kiln.slot (q11 (q16.run i)) (q17 i)) q23 q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@Key.tag._proof_1 (abc z) (slot x r)) _ q28 :);
          have q30 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Frame) (fun ρ => (letters ρ.2).Tag) (tags (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Key.tag (slot x r))
          (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q16.run i)))⟩) (fun i => (Kiln.slot (q11 (q16.run i)) (q17 i)).tag) q21 q29 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ q25 :);
          have q40 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f)
          (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q16.run i)))⟩) (fun i => Bundle.ctx (q11 (q16.run i))) q21 q39 :); have q41 := (@Transfer.Prog.models_push q16.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x)) (stage x) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q10.run (q16.run i)))⟩, Bundle.ctx (q11 (q16.run i))⟩) (fun i => Bundle.ctx (q11
          (q16.run i))) q40 q39 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.prod._proof_1 z (stage x) (stage x)) _ q41 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q83) _ q26 :); have q91 := (fun
          (q19 : ShelfModel.Sample → ℝ) (q20 : Rep q16.stage d q19) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q19 q30 q20 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@raw._proof_1 z (Key.tag
          (slot x r)) d) _ q31 :); have q33 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) t (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q16.run i)))⟩) (fun i => seed (Kiln.slot (q11 (q16.run i)) (q17 i)).tag (q19 i)) q21 q32 :); have q34 := (@Transfer.Prog.models_push q16.stage
          ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) t) t (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q10.run (q16.run i)))⟩, seed (Kiln.slot (q11 (q16.run i))
          (q17 i)).tag (q19 i)⟩) (fun i => seed (Kiln.slot (q11 (q16.run i)) (q17 i)).tag (q19 i)) q33 q32 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.prod._proof_1 z t t) _ q34 :);
          have q36 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f)
          (Bed.prod t t) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q16.run i)))⟩) (fun i => Slab.prod (seed (Kiln.slot (q11 (q16.run i)) (q17 i)).tag (q19 i)) (seed (Kiln.slot (q11 (q16.run i)) (q17 i)).tag (q19 i))) q21 q35 :);
          have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.stage._proof_1 z (Bed.prod t t)) _ q36 :); have q38 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
          (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Bed.stage (Bed.prod t t)) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q16.run i)))⟩) (fun i => (Slab.prod (seed (Kiln.slot (q11
          (q16.run i)) (q17 i)).tag (q19 i)) (seed (Kiln.slot (q11 (q16.run i)) (q17 i)).tag (q19 i))).c) q21 q37 :); have q44 := (@Transfer.Prog.models_push q16.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Bed.stage (Bed.prod t t))) q43 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q10.run (q16.run i)))⟩, (Slab.prod (seed (Kiln.slot (q11 (q16.run i))
          (q17 i)).tag (q19 i)) (seed (Kiln.slot (q11 (q16.run i)) (q17 i)).tag (q19 i))).c⟩) (fun i => Ctx.prod (Bundle.ctx (q11 (q16.run i))) (Bundle.ctx (q11 (q16.run i)))) q38 q42 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Link.refl._proof_1 z t) _ q33 :); have q46 := (@Transfer.Prog.models_push q16.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ =>
          Slab.Hom ρ.1.2 ρ.2) (links t t) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) t) t) (Link.refl t) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run
          (q10.run (q16.run i)))⟩, seed (Kiln.slot (q11 (q16.run i)) (q17 i)).tag (q19 i)⟩, seed (Kiln.slot (q11 (q16.run i)) (q17 i)).tag (q19 i)⟩) (fun i => AddMonoidHom.id (seed (Kiln.slot (q11 (q16.run i)) (q17 i)).tag
          (q19 i)).A) q34 q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@Link.mix._proof_1 z t t (Link.refl t)) _ q46 :); have q48 := (@Transfer.Prog.models_push q16.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Shot ρ.1.2.Ω) (scans (Bed.stage (Bed.prod t t))) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
          (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) (Bed.stage (Bed.prod t t))) q43) (Link.mix (Link.refl t)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q16.run i)))⟩, (Slab.prod (seed (Kiln.slot (q11 (q16.run i)) (q17 i)).tag (q19 i))
          (seed (Kiln.slot (q11 (q16.run i)) (q17 i)).tag (q19 i))).c⟩, Ctx.prod (Bundle.ctx (q11 (q16.run i))) (Bundle.ctx (q11 (q16.run i)))⟩) (fun i =>
          { Dest := (seed (Kiln.slot (q11 (q16.run i)) (q17 i)).tag (q19 i)).A, fn := Slab.mix (seed (Kiln.slot (q11 (q16.run i)) (q17 i)).tag (q19 i)) (seed (Kiln.slot (q11 (q16.run i)) (q17 i)).tag (q19 i)) (AddMonoidHom.id (seed
          (Kiln.slot (q11 (q16.run i)) (q17 i)).tag (q19 i)).A) }) q44 q47 :); have q85 := (@Transfer.Prog.models_push q16.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) × Shot ρ.1.2.Ω) (fun ρ => Shot ρ.1.2.Ω) (scans q43) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
          (fun ρ => Shot ρ.1.2.Ω) (scans (Bed.stage (Bed.prod t t))) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Bed.stage (Bed.prod t t))) q43)
          (Link.mix (Link.refl t))) (duet x r) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q16.run i)))⟩, (Slab.prod (seed (Kiln.slot (q11 (q16.run i)) (q17 i)).tag (q19 i)) (seed (Kiln.slot (q11 (q16.run i)) (q17 i)).tag
          (q19 i))).c⟩, Ctx.prod (Bundle.ctx (q11 (q16.run i))) (Bundle.ctx (q11 (q16.run i)))⟩, { Dest := (seed (Kiln.slot (q11 (q16.run i)) (q17 i)).tag (q19 i)).A, fn := Slab.mix (seed (Kiln.slot (q11 (q16.run i)) (q17 i)).tag (q19 i))
                                                                                                     (seed (Kiln.slot (q11 (q16.run i)) (q17 i)).tag (q19 i)) (AddMonoidHom.id (seed (Kiln.slot (q11 (q16.run i)) (q17 i)).tag (q19 i)).A) }⟩)
          (fun i => { Dest := (q17 i).Band, fn := fun u => (q17 i).code u.1 - (q17 i).code u.2 }) q48 q84 :); have q86 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ∃ f, Ctx.Project ρ.1.1.1.2 ρ.1.1.2 f ∧ ∀ (a b : ρ.1.1.1.2.Ω), ρ.1.2.fn a = ρ.1.2.fn b ↔ ρ.2.fn (f a) = ρ.2.fn (f b)) _ _ q85 :); have q89 := (fun (q87 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run (q16.run q87)))) (q5 (q10.run
          (q16.run q87))) (q11 (q16.run q87)) (q17 q87) (q19 q87) :); have q90 := (Transfer.finish (Scan.Marginal (Link.mix (Link.refl t)) (duet x r)) _ q86 q89 :); (Transfer.doneBase q16.stage _ q90 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage Type ℝ) q91 :) :); (Transfer.discharge _ _ (Input.Voices z a) _ _ q15 q93 :) :); (Transfer.discharge _ _ (batches a) _ _ q9 q95 :) :); (Transfer.discharge _ _
          (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q96 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q98 :)
        exact Transfer.doneClose _ _ q100); clear x sings r h d md t e k; intro capture capture x r d)
    exact ⟨_,.of_reindex (.swap ..),fun _ _ => Iff.rfl⟩
  · rw [show (x.slot r).time = 0 from by (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) {x : Bundle (Catalog.tokens capture.C) capture_1} {r : Voice capture_1}, (Kiln.slot x r).time = 0 from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q36 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2
                                               (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                               (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
                                               (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :); have q35 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i)))
                                               (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage)
                                               (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run i)) q13
                                               (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q14 :); have q33 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → Voice
                                               (q5 (q10.run (q16.run i)))) (q18 : Rep q16.stage r q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q16.run i))))
                                               (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q16) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q19 :);
                                               have q21 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q4.run (q10.run (q16.run i))))) (@Transfer.Prog.models_empty q16.stage) q20 :);
                                               have q22 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run (q16.run i))) q19 (@Rep.reidx _ _ _ a.val _
                                               (@Rep.reidx _ _ _ a.val q5 q6 q10) q16) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q11 (q16.run i)) q22
                                               (Rep.reidx q12 q16) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Input.Voices z a) _ r _ q17 q23 q18 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _
                                               (@slot._proof_1 z a x r) _ q24 :); have q26 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Key ρ.2) (keys (abc z))
                                               (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) (slot x r) (fun i => ⟨PUnit.unit, letters (q2 (q4.run (q10.run (q16.run i))))⟩) (fun i =>
                                               Kiln.slot (q11 (q16.run i)) (q17 i)) q21 q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@Key.time._proof_1 (abc z) (slot x r)) _ q26 :); have q28 := (Transfer.tr_eq _ _ (Key.time
                                               (slot x r)) _ _ _ q27 (@Transfer.tr_std q16.stage ℝ 0) :); have q31 := (fun (q29 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run (q16.run q29)))) (q5 (q10.run (q16.run q29))) (q11
                                               (q16.run q29)) (q17 q29) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q28 q31) :) :); (Transfer.discharge _ _ (Input.Voices z a) _ _ q15 q33 :) :); (Transfer.discharge _ _
                                               (batches a) _ _ q9 q35 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                               (@Transfer.Prog.models_empty q1) q3)) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q38 :)
                                             exact Transfer.doneClose _ _ q40); clear x sings r h; intro capture capture x r); rfl]
    exact z.G.mod_zero

def cells (x : Batch a) :
    x.stage.idx ⟶ᵢ scans (x.stage.prod x.stage) :=
  Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (fun ρ => (Bundle.ctx (delta% ρ.2)).I → Shot (Ctx.prod (Bundle.ctx (delta% ρ.2)) (Bundle.ctx
    (delta% ρ.2))).Ω) (fun ρ i => { Dest := (delta% (delta% (delta% ρ.1).1).2).g.Rep → ((fun i => (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C).shape ((delta% ρ.2).l.slot i)) i).Sig, fn := fun u j => DFunLike.coe (delta% ρ.2).coords
                                      ((delta% u.1) j - (delta% u.2) j) i }) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (batches a)
    (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) x) (NSA.Arr (Stage.idx
    (stage x)) (scans (Stage.prod (stage x) (stage x)))) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q21 := Stage.prod (stage x) (stage x)
       have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q28 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
         (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :); have q27 := (fun
         (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame)
         (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _
         (fun i => q5 (q10.run i)) q13 (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ q11 q14 q12 :);
         have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ q15 :); have q17 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run i))⟩) (fun i => Bundle.ctx (q11 i)) q13 q16 :); have q18 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.2.I) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Stage.idx (stage x)) _ (fun i => (Bundle.ctx (q11 i)).I) (@Transfer.Prog.models_empty q10.stage) q18 :);
         have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.prod._proof_1 z (stage x) (stage x)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q17 q16) :); have q22 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Frame)
         (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q21 (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run i))⟩) (fun i => Ctx.prod
         (Bundle.ctx (q11 i)) (Bundle.ctx (q11 i))) q13 q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _
         (scans q21) _ (fun i => Shot (Ctx.prod (Bundle.ctx (q11 i)) (Bundle.ctx (q11 i))).Ω) q19 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q26 := (@Transfer.Prog.fits q10.stage
         ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => (Bundle.ctx ρ.2).I → Shot (Ctx.prod (Bundle.ctx ρ.2) (Bundle.ctx ρ.2)).Ω) (fun ρ i =>
         { Dest := ρ.1.1.2.g.Rep → ((Catalog.tokens ρ.1.1.2.C).shape (ρ.2.l.slot i)).Sig, fn := fun u j => DFunLike.coe ρ.2.coords (u.1 j - u.2 j) i }) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
         (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x)
         (NSA.Arr (Stage.idx (stage x)) (scans q21)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, q5 (q10.run i)⟩, q11 i⟩) q15 q25 :); (Transfer.doneBase q10.stage _ q26 :) :); (Transfer.discharge _ _ (batches a) _ _ q9 q27 :) :);
         (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q28 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q30 :)
       exact Transfer.doneClose _ _ q32))

set_option maxHeartbeats 4000000 in
theorem cell_le (h : x.Ready) (ω : Oracle.Eye) (i) :
    Scan.h ω (x.cells i) ≤ (x.stage.atSlot i).rate ω := by
  -- compare to singleton-duet price
  let c : Stage z := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) × (Bundle.ctx (delta% ρ.2)).I) (fun ρ => Ctx (Catalog.Sym
    (Catalog.tokens (delta% (delta% (delta% (delta% ρ.1).1).1).2).C))) (fun ρ => Bundle.ctx (Bundle.single (Catalog.tokens (delta% (delta% (delta% (delta% ρ.1).1).1).2).C) ((delta% (delta% ρ.1).2).l.slot (delta% ρ.2)))) (Transfer.Prog.push
    ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (fun ρ => (Bundle.ctx (delta% ρ.2)).I) (Stage.idx (stage x)) (Transfer.Prog.push
    ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) x) i) (contexts z) (by
                         (set_option backward.isDefEq.respectTransparency false in
                          have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q29 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
                            (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                            have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :);
                            have q28 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) =>
                            have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
                            have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ q11 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q13
                            (@Rep.reidx _ _ _ a.val q5 q6 q10)) q12) :); have q15 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z)
                            (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run i))⟩) (fun i => Bundle.ctx (q11 i)) q13 q14 :);
                            have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q15 :); have q26 := (fun (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → (Bundle.ctx (q11 (q17.run i))).I) (q19 : Rep q17.stage i q18) =>
                            have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx
                            (Rep.reidx q3 q4) q10) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run (q17.run i))) q20 (@Rep.reidx _ _ _ a.val _
                            (@Rep.reidx _ _ _ a.val q5 q6 q10) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q11 (q17.run i)) q21 (Rep.reidx q12 q17) :);
                            have q23 := (Transfer.Prog.models_push _ (fun ρ => (Bundle.ctx ρ.2).I) (Stage.idx (stage x)) _ i _ q18 q22 q19 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym
                            (Catalog.tokens ρ.2.C))) _ _ q20 :); have q25 := (@Transfer.Prog.fits q17.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × (Bundle.ctx ρ.2).I) (fun ρ => Ctx
                            (Catalog.Sym (Catalog.tokens ρ.1.1.1.2.C))) (fun ρ => Bundle.ctx (Bundle.single (Catalog.tokens ρ.1.1.1.2.C) (ρ.1.2.l.slot ρ.2))) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
                            (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => (Bundle.ctx ρ.2).I) (Stage.idx (stage x)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a)
                            (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) i) (contexts z) (fun i =>
                            ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q17.run i)))⟩, q5 (q10.run (q17.run i))⟩, q11 (q17.run i)⟩, q18 i⟩) q23 q24 :); (Transfer.doneBase q17.stage _ q25 :) :); (Transfer.discharge _ _ (Stage.idx
                            (stage x)) _ _ q16 q26 :) :); (Transfer.discharge _ _ (batches a) _ _ q9 q28 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                            (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q31 :)
                          exact Transfer.doneClose _ _ q33))
  let f : Scan (c.prod c) := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) × (Bundle.ctx (delta% ρ.2)).I) (fun ρ => Shot (Ctx.prod
    (Bundle.ctx (Bundle.single (Catalog.tokens (delta% (delta% (delta% (delta% ρ.1).1).1).2).C) ((delta% (delta% ρ.1).2).l.slot (delta% ρ.2)))) (Bundle.ctx (Bundle.single (Catalog.tokens (delta% (delta% (delta% (delta% ρ.1).1).1).2).C)
    ((delta% (delta% ρ.1).2).l.slot (delta% ρ.2))))).Ω) (fun ρ => { Dest := (delta% (delta% (delta% (delta% ρ.1).1).1).2).g.Rep → ((Catalog.tokens (delta% (delta% (delta% (delta% ρ.1).1).1).2).C).shape ((delta% (delta% ρ.1).2).l.slot
                                                                      (delta% ρ.2))).Sig, fn := fun u j => (delta% u.1) j - (delta% u.2) j }) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle
    (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (fun ρ => (Bundle.ctx (delta% ρ.2)).I) (Stage.idx (stage x)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (Catalog.tokens
    (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty
    (delta% z.2)) (delta% a.1)) x) i) (scans (Stage.prod c c)) (by
                                 (set_option backward.isDefEq.respectTransparency false in
                                  let q15 := contexts z
                                  have q58 := fun (q25 : ShelfModel.Stage) => have q56 := (fun (q26 : ShelfModel.Sample → Frame) (q27 : Rep q25 z.f q26) => have q54 := (fun (q28 : Reidx q25) (q29 : (i : ShelfModel.Sample) → Shape (q26
                                    (q28.run i)).g) (q30 : Rep q28.stage a.val q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q26 (q28.run i)) (@Transfer.Prog.models_empty q28.stage)
                                    (Rep.reidx q27 q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q29 q31 q30 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
                                    (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q32 :); have q53 := (fun (q34 : Reidx q28.stage) (q35 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q26 (q28.run (q34.run i))).C) (q29 (q34.run i)))
                                    (q36 : Rep q34.stage x q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q26 (q28.run (q34.run i))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx
                                    (Rep.reidx q27 q28) q34) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ q35 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q37
                                    (@Rep.reidx _ _ _ a.val q29 q30 q34)) q36) :); have q39 := (@Transfer.Prog.models_push q34.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q15
                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q26 (q28.run (q34.run i))⟩) (fun i => Bundle.ctx (q35 i)) q37 q38 :);
                                    have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q39 :); have q51 := (fun (q41 : Reidx q34.stage) (q42 : (i : ShelfModel.Sample) → (Bundle.ctx (q35 (q41.run i))).I)
                                    (q43 : Rep q41.stage i q42) => have q44 := (Rep.reidx (Rep.reidx (Rep.reidx q27 q28) q34) q41 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q26 (q28.run
                                    (q34.run (q41.run i)))) (@Transfer.Prog.models_empty q41.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q29 (q34.run (q41.run i))) q45
                                    (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q29 q30 q34) q41) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q35
                                    (q41.run i)) q46 (Rep.reidx q36 q41) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => (Bundle.ctx ρ.2).I) (Stage.idx (stage x)) _ i _ q42 q47 q43 :); have q49 := (Transfer.Prog.rep_readType _
                                    (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q45 :); have q50 := (@Transfer.Prog.fits q41.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
                                    (Catalog.tokens ρ.1.2.C) ρ.2) × (Bundle.ctx ρ.2).I) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.1.2.C))) (fun ρ => Bundle.ctx (Bundle.single (Catalog.tokens ρ.1.1.1.2.C) (ρ.1.2.l.slot ρ.2)))
                                    (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => (Bundle.ctx ρ.2).I) (Stage.idx (stage x)) (Transfer.Prog.push
                                    ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z)
                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) i) q15 (fun i => ⟨⟨⟨⟨PUnit.unit, q26 (q28.run (q34.run (q41.run i)))⟩, q29 (q34.run (q41.run i))⟩, q35
                                    (q41.run i)⟩, q42 i⟩) q48 q49 :); (Transfer.doneBase q41.stage _ q50 :) :); (Transfer.discharge _ _ (Stage.idx (stage x)) _ _ q40 q51 :) :); (Transfer.discharge _ _ (batches a) _ _ q33 q53 :) :);
                                    (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q25 _ _ _ _ (@Transfer.Prog.models_push q25 (PUnit.{1}) _ _ _ z.f _ q26 (@Transfer.Prog.models_empty q25) q27)) q54 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 (Type 2) Frame) q56 :)
                                  have q73 := fun (q1 : ShelfModel.Stage) => have q71 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q69 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
                                    (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                    have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :);
                                    have q68 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) =>
                                    have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
                                    have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ q11 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q13
                                    (@Rep.reidx _ _ _ a.val q5 q6 q10)) q12) :); have q16 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q15
                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run i))⟩) (fun i => Bundle.ctx (q11 i)) q13 q14 :);
                                    have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q16 :); have q66 := (fun (q18 : Reidx q10.stage) (q19 : (i : ShelfModel.Sample) → (Bundle.ctx (q11 (q18.run i))).I)
                                    (q20 : Rep q18.stage i q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage)
                                    (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run (q18.run i))) q21
                                    (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q10) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q11
                                    (q18.run i)) q22 (Rep.reidx q12 q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => (Bundle.ctx ρ.2).I) (Stage.idx (stage x)) _ i _ q19 q23 q20 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _
                                    (Transfer.doneClose _ _ q58) _ q24 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q15 _ c _ (fun i => Bundle.ctx (Bundle.single (Catalog.tokens (q2
                                    (q4.run (q10.run (q18.run i)))).C) ((q11 (q18.run i)).l.slot (q19 i)))) q21 q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q15 _ c _ (fun i =>
                                    Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run (q10.run (q18.run i)))).C) ((q11 (q18.run i)).l.slot (q19 i)))) q60 q59 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _
                                    (@Stage.prod._proof_1 z c c) _ q61 :); have q63 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q15
                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Stage.prod c c) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q18.run i)))⟩) (fun i => Ctx.prod (Bundle.ctx
                                    (Bundle.single (Catalog.tokens (q2 (q4.run (q10.run (q18.run i)))).C) ((q11 (q18.run i)).l.slot (q19 i)))) (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run (q10.run (q18.run i)))).C) ((q11
                                    (q18.run i)).l.slot (q19 i))))) q21 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q63 :); have q65 := (@Transfer.Prog.fits q18.stage
                                    ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × (Bundle.ctx ρ.2).I) (fun ρ => Shot (Ctx.prod (Bundle.ctx (Bundle.single (Catalog.tokens ρ.1.1.1.2.C)
                                    (ρ.1.2.l.slot ρ.2))) (Bundle.ctx (Bundle.single (Catalog.tokens ρ.1.1.1.2.C) (ρ.1.2.l.slot ρ.2)))).Ω) (fun ρ =>
                                    { Dest := ρ.1.1.1.2.g.Rep → ((Catalog.tokens ρ.1.1.1.2.C).shape (ρ.1.2.l.slot ρ.2)).Sig, fn := fun u j => u.1 j - u.2 j }) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
                                    (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => (Bundle.ctx ρ.2).I) (Stage.idx (stage x)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2)
                                    (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) i) (scans
                                    (Stage.prod c c)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q18.run i)))⟩, q5 (q10.run (q18.run i))⟩, q11 (q18.run i)⟩, q19 i⟩) q24 q64 :); (Transfer.doneBase q18.stage _ q65 :) :);
                                    (Transfer.discharge _ _ (Stage.idx (stage x)) _ _ q17 q66 :) :); (Transfer.discharge _ _ (batches a) _ _ q9 q68 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                    (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q71 :)
                                  exact Transfer.doneClose _ _ q73))
  have m : Scan.Marginal (x.cells i) f := by
    (suffices q0 : ∀ (F : Frame) (capture : Shape F.g) {x : Bundle (Catalog.tokens F.C) capture} (i : (Bundle.ctx x).toSlotList (α := Catalog.Sym (Catalog.tokens F.C)).I), ∃ (f : (Ctx.prod (α := Catalog.Sym (Catalog.tokens F.C))
       (Bundle.ctx x) (Bundle.ctx x)).Ω (α := Catalog.Sym (Catalog.tokens F.C)) → (Ctx.prod (α := Catalog.Sym (Catalog.tokens F.C)) (Bundle.ctx (Bundle.single (Catalog.tokens F.C) (x.l.slot i))) (Bundle.ctx (Bundle.single
       (Catalog.tokens F.C) (x.l.slot i)))).Ω (α := Catalog.Sym (Catalog.tokens F.C))), Ctx.Project (α := Catalog.Sym (Catalog.tokens F.C)) (Ctx.prod (α := Catalog.Sym (Catalog.tokens F.C)) (Bundle.ctx x) (Bundle.ctx x)) (Ctx.prod
       (α := Catalog.Sym (Catalog.tokens F.C)) (Bundle.ctx (Bundle.single (Catalog.tokens F.C) (x.l.slot i))) (Bundle.ctx (Bundle.single (Catalog.tokens F.C) (x.l.slot i)))) f ∧ ∀ (a b : (Ctx.prod (α := Catalog.Sym (Catalog.tokens F.C))
       (Bundle.ctx x) (Bundle.ctx x)).Ω (α := Catalog.Sym (Catalog.tokens F.C))), Eq (α := Shot.Dest (X := (Ctx.prod (α := Catalog.Sym (Catalog.tokens F.C)) (Bundle.ctx x) (Bundle.ctx x)).Ω (α := Catalog.Sym (Catalog.tokens F.C))) ((fun
       (i : (Bundle.ctx x).toSlotList (α := Catalog.Sym (Catalog.tokens F.C)).I) => ({ Dest := F.g.Rep → Shape.Sig (g := F.g) ((fun (i : x.l.I) => Catalog.shape (Catalog.tokens F.C) (x.l.slot i)) i), fn := fun (u : (Ctx.prod
                                                                                         (α := Catalog.Sym (Catalog.tokens F.C)) (Bundle.ctx x) (Bundle.ctx x)).Ω (α := Catalog.Sym (Catalog.tokens F.C))) (j : F.g.Rep) => DFunLike.coe
                                                                                         (β := fun (x_1 : capture.Sig) => (SlotList.bundle (Catalog.tokens F.C) x.l).Sig) x.coords (u.1 j - u.2 j) i } : Shot ((Ctx.prod (α := Catalog.Sym
       (Catalog.tokens F.C)) (Bundle.ctx x) (Bundle.ctx x)).Ω (α := Catalog.Sym (Catalog.tokens F.C))))) i)) (Shot.fn ((fun (i : (Bundle.ctx x).toSlotList (α := Catalog.Sym (Catalog.tokens F.C)).I) =>
       ({ Dest := F.g.Rep → Shape.Sig (g := F.g) ((fun (i : x.l.I) => Catalog.shape (Catalog.tokens F.C) (x.l.slot i)) i), fn := fun (u : (Ctx.prod (α := Catalog.Sym (Catalog.tokens F.C)) (Bundle.ctx x) (Bundle.ctx x)).Ω (α := Catalog.Sym
            (Catalog.tokens F.C))) (j : F.g.Rep) => DFunLike.coe (β := fun (x_1 : capture.Sig) => (SlotList.bundle (Catalog.tokens F.C) x.l).Sig) x.coords (u.1 j - u.2 j) i } : Shot ((Ctx.prod (α := Catalog.Sym (Catalog.tokens F.C))
       (Bundle.ctx x) (Bundle.ctx x)).Ω (α := Catalog.Sym (Catalog.tokens F.C))))) i) a) (Shot.fn ((fun (i : (Bundle.ctx x).toSlotList (α := Catalog.Sym (Catalog.tokens F.C)).I) =>
       ({ Dest := F.g.Rep → Shape.Sig (g := F.g) ((fun (i : x.l.I) => Catalog.shape (Catalog.tokens F.C) (x.l.slot i)) i), fn := fun (u : (Ctx.prod (α := Catalog.Sym (Catalog.tokens F.C)) (Bundle.ctx x) (Bundle.ctx x)).Ω (α := Catalog.Sym
            (Catalog.tokens F.C))) (j : F.g.Rep) => DFunLike.coe (β := fun (x_1 : capture.Sig) => (SlotList.bundle (Catalog.tokens F.C) x.l).Sig) x.coords (u.1 j - u.2 j) i } : Shot ((Ctx.prod (α := Catalog.Sym (Catalog.tokens F.C))
       (Bundle.ctx x) (Bundle.ctx x)).Ω (α := Catalog.Sym (Catalog.tokens F.C))))) i) b) ↔ Eq (α := Shot.Dest (X := (Ctx.prod (α := Catalog.Sym (Catalog.tokens F.C)) (Bundle.ctx (Bundle.single (Catalog.tokens F.C) (x.l.slot i))) (Bundle.ctx
       (Bundle.single (Catalog.tokens F.C) (x.l.slot i)))).Ω (α := Catalog.Sym
       (Catalog.tokens F.C))) { Dest := F.g.Rep → (Catalog.shape (Catalog.tokens F.C) (x.l.slot i)).Sig, fn := fun (u : (Ctx.prod (α := Catalog.Sym (Catalog.tokens F.C)) (Bundle.ctx (Bundle.single (Catalog.tokens F.C) (x.l.slot i)))
                                  (Bundle.ctx (Bundle.single (Catalog.tokens F.C) (x.l.slot i)))).Ω (α := Catalog.Sym (Catalog.tokens F.C))) (j : F.g.Rep) => u.1 j - u.2 j })
       (Shot.fn { Dest := F.g.Rep → (Catalog.shape (Catalog.tokens F.C) (x.l.slot i)).Sig, fn := fun (u : (Ctx.prod (α := Catalog.Sym (Catalog.tokens F.C)) (Bundle.ctx (Bundle.single (Catalog.tokens F.C) (x.l.slot i))) (Bundle.ctx
                    (Bundle.single (Catalog.tokens F.C) (x.l.slot i)))).Ω (α := Catalog.Sym (Catalog.tokens F.C))) (j : F.g.Rep) => u.1 j - u.2 j } (f a))
       (Shot.fn { Dest := F.g.Rep → (Catalog.shape (Catalog.tokens F.C) (x.l.slot i)).Sig, fn := fun (u : (Ctx.prod (α := Catalog.Sym (Catalog.tokens F.C)) (Bundle.ctx (Bundle.single (Catalog.tokens F.C) (x.l.slot i))) (Bundle.ctx
                    (Bundle.single (Catalog.tokens F.C) (x.l.slot i)))).Ω (α := Catalog.Sym (Catalog.tokens F.C))) (j : F.g.Rep) => u.1 j - u.2 j } (f b)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Frame
        let q16 := batches a
        let q19 := contexts z
        let q20 := stage x
        let q26 := Stage.idx q20
        let q35 := Stage.prod q20 q20
        have q69 := fun (q37 : ShelfModel.Stage) => have q67 := (fun (q38 : ShelfModel.Sample → Frame) (q39 : Rep q37 z.f q38) => have q65 := (fun (q40 : Reidx q37) (q41 : (i : ShelfModel.Sample) → Shape (q38 (q40.run i)).g)
          (q42 : Rep q40.stage a.val q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q38 (q40.run i)) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx q39 q40) :);
          have q44 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q41 q43 q42 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q44 :); have q64 := (fun
          (q46 : Reidx q40.stage) (q47 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q38 (q40.run (q46.run i))).C) (q41 (q46.run i))) (q48 : Rep q46.stage x q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
          (fun i => q38 (q40.run (q46.run i))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx (Rep.reidx q39 q40) q46) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _
          (@Transfer.Prog.models_push _ _ _ q16 _ x _ q47 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q49 (@Rep.reidx _ _ _ a.val q41 q42 q46)) q48) :); have q51 := (@Transfer.Prog.models_push q46.stage ((_ : PUnit.{1}) × Frame)
          (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q19 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q20 (fun i => ⟨PUnit.unit, q38 (q40.run (q46.run i))⟩) (fun i => Bundle.ctx (q47 i)) q49 q50 :);
          have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q51 :); have q63 := (fun (q53 : Reidx q46.stage) (q54 : (i : ShelfModel.Sample) → (Bundle.ctx (q47 (q53.run i))).I) (q55 : Rep q53.stage i q54) =>
          have q56 := (Rep.reidx (Rep.reidx (Rep.reidx q39 q40) q46) q53 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q38 (q40.run (q46.run (q53.run i)))) (@Transfer.Prog.models_empty q53.stage) q56 :);
          have q58 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q41 (q46.run (q53.run i))) q57 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q41 q42 q46) q53) :);
          have q59 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q16 _ x _ (fun i => q47 (q53.run i)) q58 (Rep.reidx q48 q53) :); have q60 := (Transfer.Prog.models_push _ (fun ρ =>
          (Bundle.ctx ρ.2).I) q26 _ i _ q54 q59 q55 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q57 :); have q62 := (@Transfer.Prog.fits q53.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × (Bundle.ctx ρ.2).I) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.1.2.C))) (fun ρ => Bundle.ctx (Bundle.single
          (Catalog.tokens ρ.1.1.1.2.C) (ρ.1.2.l.slot ρ.2))) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => (Bundle.ctx ρ.2).I) q26 (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Frame) q4 Transfer.Prog.empty z.f) a.val) x) i) q19 (fun i => ⟨⟨⟨⟨PUnit.unit, q38 (q40.run (q46.run (q53.run i)))⟩, q41 (q46.run (q53.run i))⟩, q47 (q53.run i)⟩, q54 i⟩) q60 q61 :); (Transfer.doneBase q53.stage _ q62 :) :);
          (Transfer.discharge _ _ q26 _ _ q52 q63 :) :); (Transfer.discharge _ _ q16 _ _ q45 q64 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q37 _ _ _ _ (@Transfer.Prog.models_push q37
          (PUnit.{1}) _ q4 _ z.f _ q38 (@Transfer.Prog.models_empty q37) q39)) q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37 (Type 2) Frame) q67 :)
        let q75 := scans q35
        let q100 := NSA.Arr q26 q75
        have q107 := fun (q76 : ShelfModel.Stage) => have q105 := (fun (q77 : ShelfModel.Sample → Frame) (q78 : Rep q76 z.f q77) => have q103 := (fun (q79 : Reidx q76) (q80 : (i : ShelfModel.Sample) → Shape (q77 (q79.run i)).g)
          (q81 : Rep q79.stage a.val q80) => have q82 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q77 (q79.run i)) (@Transfer.Prog.models_empty q79.stage) (Rep.reidx q78 q79) :);
          have q83 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q80 q82 q81 :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q83 :); have q102 := (fun
          (q85 : Reidx q79.stage) (q86 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q77 (q79.run (q85.run i))).C) (q80 (q85.run i))) (q87 : Rep q85.stage x q86) => have q88 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
          (fun i => q77 (q79.run (q85.run i))) (@Transfer.Prog.models_empty q85.stage) (Rep.reidx (Rep.reidx q78 q79) q85) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q80
          (q85.run i)) q88 (@Rep.reidx _ _ _ a.val q80 q81 q85) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q16 _ x _ q86 q89 q87 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _
          (@stage._proof_1 z a x) _ q90 :); have q92 := (@Transfer.Prog.models_push q85.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q19 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Frame) q4 Transfer.Prog.empty z.f) q20 (fun i => ⟨PUnit.unit, q77 (q79.run (q85.run i))⟩) (fun i => Bundle.ctx (q86 i)) q88 q91 :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q92 :);
          have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q26 _ (fun i => (Bundle.ctx (q86 i)).I) (@Transfer.Prog.models_empty q85.stage) q93 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Stage.prod._proof_1 z q20 q20) _ (@Transfer.Prog.models_push _ _ _ q19 _ q20 _ _ q92 q91) :); have q96 := (@Transfer.Prog.models_push q85.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q19
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q35 (fun i => ⟨PUnit.unit, q77 (q79.run (q85.run i))⟩) (fun i => Ctx.prod (Bundle.ctx (q86 i)) (Bundle.ctx (q86 i))) q88 q95 :);
          have q97 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q75 _ (fun i => Shot (Ctx.prod (Bundle.ctx (q86 i)) (Bundle.ctx
          (q86 i))).Ω) q94 q97 :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q98 :); have q101 := (@Transfer.Prog.fits q85.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => (Bundle.ctx ρ.2).I → Shot (Ctx.prod (Bundle.ctx ρ.2) (Bundle.ctx ρ.2)).Ω) (fun ρ i =>
          { Dest := ρ.1.1.2.g.Rep → ((Catalog.tokens ρ.1.1.2.C).shape (ρ.2.l.slot i)).Sig, fn := fun u j => DFunLike.coe ρ.2.coords (u.1 j - u.2 j) i }) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) x) q100 (fun i =>
          ⟨⟨⟨PUnit.unit, q77 (q79.run (q85.run i))⟩, q80 (q85.run i)⟩, q86 i⟩) q90 q99 :); (Transfer.doneBase q85.stage _ q101 :) :); (Transfer.discharge _ _ q16 _ _ q84 q102 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _
          (@Transfer.Prog.rep_readType q76 _ _ _ _ (@Transfer.Prog.models_push q76 (PUnit.{1}) _ q4 _ z.f _ q77 (@Transfer.Prog.models_empty q76) q78)) q103 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76 (Type 2) Frame) q105 :)
        have q150 := fun (q116 : ShelfModel.Stage) => have q148 := (fun (q117 : ShelfModel.Sample → Frame) (q118 : Rep q116 z.f q117) => have q146 := (fun (q119 : Reidx q116) (q120 : (i : ShelfModel.Sample) → Shape (q117 (q119.run i)).g)
          (q121 : Rep q119.stage a.val q120) => have q122 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q117 (q119.run i)) (@Transfer.Prog.models_empty q119.stage) (Rep.reidx q118 q119) :);
          have q123 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q120 q122 q121 :); have q124 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q123 :);
          have q145 := (fun (q125 : Reidx q119.stage) (q126 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q117 (q119.run (q125.run i))).C) (q120 (q125.run i))) (q127 : Rep q125.stage x q126) =>
          have q128 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q117 (q119.run (q125.run i))) (@Transfer.Prog.models_empty q125.stage) (Rep.reidx (Rep.reidx q118 q119) q125) :);
          have q129 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ (@Transfer.Prog.models_push _ _ _ q16 _ x _ q126 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q128 (@Rep.reidx _ _ _ a.val q120 q121 q125)) q127) :);
          have q130 := (@Transfer.Prog.models_push q125.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q19 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q20 (fun i =>
          ⟨PUnit.unit, q117 (q119.run (q125.run i))⟩) (fun i => Bundle.ctx (q126 i)) q128 q129 :); have q131 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q130 :); have q144 := (fun (q132 : Reidx q125.stage)
          (q133 : (i : ShelfModel.Sample) → (Bundle.ctx (q126 (q132.run i))).I) (q134 : Rep q132.stage i q133) => have q135 := (Rep.reidx (Rep.reidx (Rep.reidx q118 q119) q125) q132 :); have q136 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame) q4 _ z.f _ (fun i => q117 (q119.run (q125.run (q132.run i)))) (@Transfer.Prog.models_empty q132.stage) q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q120
          (q125.run (q132.run i))) q136 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q120 q121 q125) q132) :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q16 _ x _ (fun i => q126
          (q132.run i)) q137 (Rep.reidx q127 q132) :); have q139 := (Transfer.Prog.models_push _ (fun ρ => (Bundle.ctx ρ.2).I) q26 _ i _ q133 q138 q134 :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.prod._proof_1 z c c) _
          (@Transfer.Prog.models_push _ _ _ q19 _ c _ _ (@Transfer.Prog.models_push _ _ _ q19 _ c _ _ q136 (@Transfer.Prog.rep_read _ _ _ _ _ q19 (Transfer.doneClose _ _ q69) _ q139)) (@Transfer.Prog.rep_read _ _ _ _ _ q19
          (Transfer.doneClose _ _ q69) _ q139)) :); have q141 := (@Transfer.Prog.models_push q132.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q19 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Frame) q4 Transfer.Prog.empty z.f) (Stage.prod c c) (fun i => ⟨PUnit.unit, q117 (q119.run (q125.run (q132.run i)))⟩) (fun i => Ctx.prod (Bundle.ctx (Bundle.single (Catalog.tokens (q117 (q119.run (q125.run (q132.run i)))).C) ((q126
          (q132.run i)).l.slot (q133 i)))) (Bundle.ctx (Bundle.single (Catalog.tokens (q117 (q119.run (q125.run (q132.run i)))).C) ((q126 (q132.run i)).l.slot (q133 i))))) q136 q140 :); have q142 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Shot ρ.2.Ω) _ _ q141 :); have q143 := (@Transfer.Prog.fits q132.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × (Bundle.ctx ρ.2).I) (fun ρ => Shot (Ctx.prod (Bundle.ctx
          (Bundle.single (Catalog.tokens ρ.1.1.1.2.C) (ρ.1.2.l.slot ρ.2))) (Bundle.ctx (Bundle.single (Catalog.tokens ρ.1.1.1.2.C) (ρ.1.2.l.slot ρ.2)))).Ω) (fun ρ =>
          { Dest := ρ.1.1.1.2.g.Rep → ((Catalog.tokens ρ.1.1.1.2.C).shape (ρ.1.2.l.slot ρ.2)).Sig, fn := fun u j => u.1 j - u.2 j }) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => (Bundle.ctx ρ.2).I) q26 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
          (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) x) i) (scans (Stage.prod c c)) (fun i => ⟨⟨⟨⟨PUnit.unit, q117 (q119.run (q125.run (q132.run i)))⟩, q120
          (q125.run (q132.run i))⟩, q126 (q132.run i)⟩, q133 i⟩) q139 q142 :); (Transfer.doneBase q132.stage _ q143 :) :); (Transfer.discharge _ _ q26 _ _ q131 q144 :) :); (Transfer.discharge _ _ q16 _ _ q124 q145 :) :);
          (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q116 _ _ _ _ (@Transfer.Prog.models_push q116 (PUnit.{1}) _ q4 _ z.f _ q117 (@Transfer.Prog.models_empty q116) q118)) q146 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q116 (Type 2) Frame) q148 :)
        have q166 := fun (q1 : ShelfModel.Stage) => have q164 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q162 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
          have q160 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q7.run i))).g) (q9 : Rep q7.stage a.val q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run
          (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q8 q10 q9 :);
          have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q11 :); have q159 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q5.run (q7.run
          (q13.run i)))).C) (q8 (q13.run i))) (q15 : Rep q13.stage x q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q5) q7) q13) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ (@Transfer.Prog.models_push _ _ _ q16 _ x _ q14 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q17
          (@Rep.reidx _ _ _ a.val q8 q9 q13)) q15) :); have q21 := (@Transfer.Prog.models_push q13.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q19 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Frame) q4 Transfer.Prog.empty z.f) q20 (fun i => ⟨PUnit.unit, q2 (q5.run (q7.run (q13.run i)))⟩) (fun i => Bundle.ctx (q14 i)) q17 q18 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q21 :); have q158 := (fun
          (q23 : Reidx q13.stage) (q24 : (i : ShelfModel.Sample) → (Bundle.ctx (q14 (q23.run i))).I) (q25 : Rep q23.stage i q24) => have q27 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q13) q23 :);
          have q28 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q13.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q8 (q13.run (q23.run i))) q28 (Rep.reidx (@Rep.reidx _ _ _ a.val q8 q9 q13) q23) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) q16 _ x _ (fun i => q14 (q23.run i)) q29 (Rep.reidx q15 q23) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ q30 :); have q32 := (@Transfer.Prog.models_push q23.stage
          ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q19 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q20 (fun i => ⟨PUnit.unit, q2 (q5.run (q7.run (q13.run (q23.run i))))⟩)
          (fun i => Bundle.ctx (q14 (q23.run i))) q28 q31 :); have q33 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q19 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q20) q20 (fun i =>
          ⟨⟨PUnit.unit, q2 (q5.run (q7.run (q13.run (q23.run i))))⟩, Bundle.ctx (q14 (q23.run i))⟩) (fun i => Bundle.ctx (q14 (q23.run i))) q32 q31 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.prod._proof_1 z q20 q20) _ q33 :);
          have q36 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q19 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q35 (fun i =>
          ⟨PUnit.unit, q2 (q5.run (q7.run (q13.run (q23.run i))))⟩) (fun i => Ctx.prod (Bundle.ctx (q14 (q23.run i))) (Bundle.ctx (q14 (q23.run i)))) q28 q34 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q69) _
          (@Transfer.Prog.models_push _ _ _ q26 _ i _ q24 q30 q25) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q19 _ c _ (fun i => Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q5.run
          (q7.run (q13.run (q23.run i))))).C) ((q14 (q23.run i)).l.slot (q24 i)))) q28 q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q19 _ c _ (fun i => Bundle.ctx (Bundle.single
          (Catalog.tokens (q2 (q5.run (q7.run (q13.run (q23.run i))))).C) ((q14 (q23.run i)).l.slot (q24 i)))) q71 q70 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.prod._proof_1 z c c) _ q72 :);
          have q74 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
          (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q19 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q35) (Stage.prod c c) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q7.run (q13.run (q23.run i))))⟩, Ctx.prod
          (Bundle.ctx (q14 (q23.run i))) (Bundle.ctx (q14 (q23.run i)))⟩) (fun i => Ctx.prod (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q5.run (q7.run (q13.run (q23.run i))))).C) ((q14 (q23.run i)).l.slot (q24 i)))) (Bundle.ctx
          (Bundle.single (Catalog.tokens (q2 (q5.run (q7.run (q13.run (q23.run i))))).C) ((q14 (q23.run i)).l.slot (q24 i))))) q36 q73 :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q107) _ q30 :);
          have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q26 _ (fun i => (Bundle.ctx (q14 (q23.run i))).I) (@Transfer.Prog.models_empty q23.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q32) :);
          have q110 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q36 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q75 _ (fun i => Shot (Ctx.prod (Bundle.ctx (q14 (q23.run i)))
          (Bundle.ctx (q14 (q23.run i)))).Ω) q109 q110 :); have q112 := (@Transfer.Prog.models_push q23.stage ((_ : (_ : PUnit.{1}) × Type) × Type 1) (fun ρ => ρ.1.2 → ρ.2) q100 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type 1)
          (GermKit.U.standard (Type 1)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q26) q75) (cells x) (fun i => ⟨⟨PUnit.unit, (Bundle.ctx (q14 (q23.run i))).I⟩, Shot (Ctx.prod (Bundle.ctx
          (q14 (q23.run i))) (Bundle.ctx (q14 (q23.run i)))).Ω⟩) (fun i i_1 => { Dest := (q2 (q5.run (q7.run (q13.run (q23.run i))))).g.Rep → ((Catalog.tokens (q2 (q5.run (q7.run (q13.run (q23.run i))))).C).shape ((q14
                                                                                   (q23.run i)).l.slot i_1)).Sig, fn := fun u j => DFunLike.coe (q14 (q23.run i)).coords (u.1 j - u.2 j) i_1 }) q111 q108 :);
          have q113 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q26 _ i _ q24 q112 q25 :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q26 q75 (cells x) i) _ q113 :);
          have q115 := (@Transfer.Prog.models_push q23.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Shot ρ.1.2.Ω) q75 (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) q19 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q35) (Stage.prod c c)) (ieval (cells x) i) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q13.run (q23.run i))))⟩, Ctx.prod
          (Bundle.ctx (q14 (q23.run i))) (Bundle.ctx (q14 (q23.run i)))⟩, Ctx.prod (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q5.run (q7.run (q13.run (q23.run i))))).C) ((q14 (q23.run i)).l.slot (q24 i)))) (Bundle.ctx (Bundle.single
          (Catalog.tokens (q2 (q5.run (q7.run (q13.run (q23.run i))))).C) ((q14 (q23.run i)).l.slot (q24 i))))⟩) (fun i =>
          { Dest := (q2 (q5.run (q7.run (q13.run (q23.run i))))).g.Rep → ((Catalog.tokens (q2 (q5.run (q7.run (q13.run (q23.run i))))).C).shape ((q14 (q23.run i)).l.slot (q24 i))).Sig, fn := fun u j => DFunLike.coe (q14 (q23.run i)).coords
              (u.1 j - u.2 j) (q24 i) }) q74 q114 :); have q151 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q150) _ (@Transfer.Prog.models_push _ _ _ q26 _ i _ q24 q30 q25) :); have q152 := (Transfer.Prog.models_push _
          (fun ρ => Shot ρ.1.2.Ω) (scans (Stage.prod c c)) _ f _ (fun i => { Dest := (q2 (q5.run (q7.run (q13.run (q23.run i))))).g.Rep → ((Catalog.tokens (q2 (q5.run (q7.run (q13.run (q23.run i))))).C).shape ((q14 (q23.run i)).l.slot
                                                                               (q24 i))).Sig, fn := fun u j => u.1 j - u.2 j }) q115 q151 :); have q153 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ∃ f, Ctx.Project ρ.1.1.1.2 ρ.1.1.2 f ∧ ∀ (a b : ρ.1.1.1.2.Ω), ρ.1.2.fn a = ρ.1.2.fn b ↔ ρ.2.fn (f a) = ρ.2.fn (f b)) _ _ q152 :); have q156 := (fun (q154 : ShelfModel.Sample) => @q0 (q2 (q5.run (q7.run (q13.run (q23.run q154)))))
          (q8 (q13.run (q23.run q154))) (q14 (q23.run q154)) (q24 q154) :); have q157 := (Transfer.finish (Scan.Marginal (ieval (cells x) i) f) _ q153 q156 :); (Transfer.doneBase q23.stage _ q157 :) :);
          (Transfer.discharge _ _ q26 _ _ q22 q158 :) :); (Transfer.discharge _ _ q16 _ _ q12 q159 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q160 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q162 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q164 :)
        exact Transfer.doneClose _ _ q166); clear x cell_le h i c f; intro F capture x i)
    let y := Bundle.single F.C.tokens (x.l.slot i)
    have p : Ctx.Project x.ctx y.ctx (fun u j => x.coords (u j) i) :=
      ⟨⟨fun _ => i,fun _ _ _ => rfl⟩,fun _ => rfl,fun _ _ => rfl⟩
    refine ⟨_,p.prod p,?_⟩
    simp
  rw [Scan.marginal _ _ _ (Stage.Sound.prod h h) m, x.at_eq]
  have k : (c.prod c).Sound := (Stage.Sound.prod h h).project (by
    (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) {x : Bundle (Catalog.tokens capture.C) capture_1} (i : (Bundle.ctx x).toSlotList (α := Catalog.Sym (Catalog.tokens capture.C)).I), (∃ (f : (Ctx.prod (α := Catalog.Sym
       (Catalog.tokens capture.C)) (Bundle.ctx x) (Bundle.ctx x)).Ω (α := Catalog.Sym (Catalog.tokens capture.C)) → (Ctx.prod (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx (Bundle.single (Catalog.tokens capture.C) (x.l.slot i)))
       (Bundle.ctx (Bundle.single (Catalog.tokens capture.C) (x.l.slot i)))).Ω (α := Catalog.Sym (Catalog.tokens capture.C))), Ctx.Project (α := Catalog.Sym (Catalog.tokens capture.C)) (Ctx.prod (α := Catalog.Sym (Catalog.tokens capture.C))
       (Bundle.ctx x) (Bundle.ctx x)) (Ctx.prod (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx (Bundle.single (Catalog.tokens capture.C) (x.l.slot i))) (Bundle.ctx (Bundle.single (Catalog.tokens capture.C)
       (x.l.slot i)))) f ∧ ∀ (a b : (Ctx.prod (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx x) (Bundle.ctx x)).Ω (α := Catalog.Sym (Catalog.tokens capture.C))), Eq (α := Shot.Dest (X := (Ctx.prod (α := Catalog.Sym
       (Catalog.tokens capture.C)) (Bundle.ctx x) (Bundle.ctx x)).Ω (α := Catalog.Sym (Catalog.tokens capture.C))) ((fun (i : (Bundle.ctx x).toSlotList (α := Catalog.Sym (Catalog.tokens capture.C)).I) =>
       ({ Dest := capture.g.Rep → Shape.Sig (g := capture.g) ((fun (i : x.l.I) => Catalog.shape (Catalog.tokens capture.C) (x.l.slot i)) i), fn := fun (u : (Ctx.prod (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx x)
            (Bundle.ctx x)).Ω (α := Catalog.Sym (Catalog.tokens capture.C))) (j : capture.g.Rep) => DFunLike.coe (β := fun (x_1 : capture_1.Sig) => (SlotList.bundle (Catalog.tokens capture.C) x.l).Sig) x.coords (u.1 j - u.2 j) i } : Shot
       ((Ctx.prod (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx x) (Bundle.ctx x)).Ω (α := Catalog.Sym (Catalog.tokens capture.C))))) i)) (Shot.fn ((fun (i : (Bundle.ctx x).toSlotList (α := Catalog.Sym
       (Catalog.tokens capture.C)).I) => ({ Dest := capture.g.Rep → Shape.Sig (g := capture.g) ((fun (i : x.l.I) => Catalog.shape (Catalog.tokens capture.C) (x.l.slot i)) i), fn := fun (u : (Ctx.prod (α := Catalog.Sym
                                              (Catalog.tokens capture.C)) (Bundle.ctx x) (Bundle.ctx x)).Ω (α := Catalog.Sym (Catalog.tokens capture.C))) (j : capture.g.Rep) => DFunLike.coe (β := fun (x_1 : capture_1.Sig) =>
                                              (SlotList.bundle (Catalog.tokens capture.C) x.l).Sig) x.coords (u.1 j - u.2 j) i } : Shot ((Ctx.prod (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx x) (Bundle.ctx x)).Ω
       (α := Catalog.Sym (Catalog.tokens capture.C))))) i) a) (Shot.fn ((fun (i : (Bundle.ctx x).toSlotList (α := Catalog.Sym (Catalog.tokens capture.C)).I) =>
       ({ Dest := capture.g.Rep → Shape.Sig (g := capture.g) ((fun (i : x.l.I) => Catalog.shape (Catalog.tokens capture.C) (x.l.slot i)) i), fn := fun (u : (Ctx.prod (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx x)
            (Bundle.ctx x)).Ω (α := Catalog.Sym (Catalog.tokens capture.C))) (j : capture.g.Rep) => DFunLike.coe (β := fun (x_1 : capture_1.Sig) => (SlotList.bundle (Catalog.tokens capture.C) x.l).Sig) x.coords (u.1 j - u.2 j) i } : Shot
       ((Ctx.prod (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx x) (Bundle.ctx x)).Ω (α := Catalog.Sym (Catalog.tokens capture.C))))) i) b) ↔ Eq (α := Shot.Dest (X := (Ctx.prod (α := Catalog.Sym (Catalog.tokens capture.C))
       (Bundle.ctx (Bundle.single (Catalog.tokens capture.C) (x.l.slot i))) (Bundle.ctx (Bundle.single (Catalog.tokens capture.C) (x.l.slot i)))).Ω (α := Catalog.Sym
       (Catalog.tokens capture.C))) { Dest := capture.g.Rep → (Catalog.shape (Catalog.tokens capture.C) (x.l.slot i)).Sig, fn := fun (u : (Ctx.prod (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx (Bundle.single
                                        (Catalog.tokens capture.C) (x.l.slot i))) (Bundle.ctx (Bundle.single (Catalog.tokens capture.C) (x.l.slot i)))).Ω (α := Catalog.Sym (Catalog.tokens capture.C))) (j : capture.g.Rep) => u.1 j - u.2 j })
       (Shot.fn { Dest := capture.g.Rep → (Catalog.shape (Catalog.tokens capture.C) (x.l.slot i)).Sig, fn := fun (u : (Ctx.prod (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx (Bundle.single (Catalog.tokens capture.C)
                    (x.l.slot i))) (Bundle.ctx (Bundle.single (Catalog.tokens capture.C) (x.l.slot i)))).Ω (α := Catalog.Sym (Catalog.tokens capture.C))) (j : capture.g.Rep) => u.1 j - u.2 j } (f a))
       (Shot.fn { Dest := capture.g.Rep → (Catalog.shape (Catalog.tokens capture.C) (x.l.slot i)).Sig, fn := fun (u : (Ctx.prod (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx (Bundle.single (Catalog.tokens capture.C)
                    (x.l.slot i))) (Bundle.ctx (Bundle.single (Catalog.tokens capture.C) (x.l.slot i)))).Ω (α := Catalog.Sym (Catalog.tokens capture.C))) (j : capture.g.Rep) => u.1 j - u.2 j } (f b))) → ∃ (f : (Ctx.prod (α := Catalog.Sym
       (Catalog.tokens capture.C)) (Bundle.ctx x) (Bundle.ctx x)).Ω (α := Catalog.Sym (Catalog.tokens capture.C)) → (Ctx.prod (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx (Bundle.single (Catalog.tokens capture.C) (x.l.slot i)))
       (Bundle.ctx (Bundle.single (Catalog.tokens capture.C) (x.l.slot i)))).Ω (α := Catalog.Sym (Catalog.tokens capture.C))), Ctx.Project (α := Catalog.Sym (Catalog.tokens capture.C)) (Ctx.prod (α := Catalog.Sym (Catalog.tokens capture.C))
       (Bundle.ctx x) (Bundle.ctx x)) (Ctx.prod (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx (Bundle.single (Catalog.tokens capture.C) (x.l.slot i))) (Bundle.ctx (Bundle.single (Catalog.tokens capture.C) (x.l.slot i)))) f from
       (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Frame
        let q14 := batches a
        let q17 := contexts z
        let q18 := stage x
        let q24 := Stage.idx q18
        let q32 := Stage.prod q18 q18
        have q66 := fun (q34 : ShelfModel.Stage) => have q64 := (fun (q35 : ShelfModel.Sample → Frame) (q36 : Rep q34 z.f q35) => have q62 := (fun (q37 : Reidx q34) (q38 : (i : ShelfModel.Sample) → Shape (q35 (q37.run i)).g)
          (q39 : Rep q37.stage a.val q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q35 (q37.run i)) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q36 q37) :);
          have q41 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q38 q40 q39 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q41 :); have q61 := (fun
          (q43 : Reidx q37.stage) (q44 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q35 (q37.run (q43.run i))).C) (q38 (q43.run i))) (q45 : Rep q43.stage x q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
          (fun i => q35 (q37.run (q43.run i))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx q36 q37) q43) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _
          (@Transfer.Prog.models_push _ _ _ q14 _ x _ q44 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q46 (@Rep.reidx _ _ _ a.val q38 q39 q43)) q45) :); have q48 := (@Transfer.Prog.models_push q43.stage ((_ : PUnit.{1}) × Frame)
          (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q18 (fun i => ⟨PUnit.unit, q35 (q37.run (q43.run i))⟩) (fun i => Bundle.ctx (q44 i)) q46 q47 :);
          have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q48 :); have q60 := (fun (q50 : Reidx q43.stage) (q51 : (i : ShelfModel.Sample) → (Bundle.ctx (q44 (q50.run i))).I) (q52 : Rep q50.stage i q51) =>
          have q53 := (Rep.reidx (Rep.reidx (Rep.reidx q36 q37) q43) q50 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q35 (q37.run (q43.run (q50.run i)))) (@Transfer.Prog.models_empty q50.stage) q53 :);
          have q55 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q38 (q43.run (q50.run i))) q54 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q38 q39 q43) q50) :);
          have q56 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q14 _ x _ (fun i => q44 (q50.run i)) q55 (Rep.reidx q45 q50) :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
          (Bundle.ctx ρ.2).I) q24 _ i _ q51 q56 q52 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q54 :); have q59 := (@Transfer.Prog.fits q50.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × (Bundle.ctx ρ.2).I) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.1.2.C))) (fun ρ => Bundle.ctx (Bundle.single
          (Catalog.tokens ρ.1.1.1.2.C) (ρ.1.2.l.slot ρ.2))) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => (Bundle.ctx ρ.2).I) q24 (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Frame) q4 Transfer.Prog.empty z.f) a.val) x) i) q17 (fun i => ⟨⟨⟨⟨PUnit.unit, q35 (q37.run (q43.run (q50.run i)))⟩, q38 (q43.run (q50.run i))⟩, q44 (q50.run i)⟩, q51 i⟩) q57 q58 :); (Transfer.doneBase q50.stage _ q59 :) :);
          (Transfer.discharge _ _ q24 _ _ q49 q60 :) :); (Transfer.discharge _ _ q14 _ _ q42 q61 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q34 _ _ _ _ (@Transfer.Prog.models_push q34
          (PUnit.{1}) _ q4 _ z.f _ q35 (@Transfer.Prog.models_empty q34) q36)) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 (Type 2) Frame) q64 :)
        let q72 := scans q32
        let q97 := NSA.Arr q24 q72
        have q104 := fun (q73 : ShelfModel.Stage) => have q102 := (fun (q74 : ShelfModel.Sample → Frame) (q75 : Rep q73 z.f q74) => have q100 := (fun (q76 : Reidx q73) (q77 : (i : ShelfModel.Sample) → Shape (q74 (q76.run i)).g)
          (q78 : Rep q76.stage a.val q77) => have q79 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q74 (q76.run i)) (@Transfer.Prog.models_empty q76.stage) (Rep.reidx q75 q76) :);
          have q80 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q77 q79 q78 :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q80 :); have q99 := (fun
          (q82 : Reidx q76.stage) (q83 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q74 (q76.run (q82.run i))).C) (q77 (q82.run i))) (q84 : Rep q82.stage x q83) => have q85 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
          (fun i => q74 (q76.run (q82.run i))) (@Transfer.Prog.models_empty q82.stage) (Rep.reidx (Rep.reidx q75 q76) q82) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q77
          (q82.run i)) q85 (@Rep.reidx _ _ _ a.val q77 q78 q82) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q14 _ x _ q83 q86 q84 :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _
          (@stage._proof_1 z a x) _ q87 :); have q89 := (@Transfer.Prog.models_push q82.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q17 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Frame) q4 Transfer.Prog.empty z.f) q18 (fun i => ⟨PUnit.unit, q74 (q76.run (q82.run i))⟩) (fun i => Bundle.ctx (q83 i)) q85 q88 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q89 :);
          have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q24 _ (fun i => (Bundle.ctx (q83 i)).I) (@Transfer.Prog.models_empty q82.stage) q90 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Stage.prod._proof_1 z q18 q18) _ (@Transfer.Prog.models_push _ _ _ q17 _ q18 _ _ q89 q88) :); have q93 := (@Transfer.Prog.models_push q82.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q17
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q32 (fun i => ⟨PUnit.unit, q74 (q76.run (q82.run i))⟩) (fun i => Ctx.prod (Bundle.ctx (q83 i)) (Bundle.ctx (q83 i))) q85 q92 :);
          have q94 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q72 _ (fun i => Shot (Ctx.prod (Bundle.ctx (q83 i)) (Bundle.ctx
          (q83 i))).Ω) q91 q94 :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q95 :); have q98 := (@Transfer.Prog.fits q82.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => (Bundle.ctx ρ.2).I → Shot (Ctx.prod (Bundle.ctx ρ.2) (Bundle.ctx ρ.2)).Ω) (fun ρ i =>
          { Dest := ρ.1.1.2.g.Rep → ((Catalog.tokens ρ.1.1.2.C).shape (ρ.2.l.slot i)).Sig, fn := fun u j => DFunLike.coe ρ.2.coords (u.1 j - u.2 j) i }) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) x) q97 (fun i =>
          ⟨⟨⟨PUnit.unit, q74 (q76.run (q82.run i))⟩, q77 (q82.run i)⟩, q83 i⟩) q87 q96 :); (Transfer.doneBase q82.stage _ q98 :) :); (Transfer.discharge _ _ q14 _ _ q81 q99 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _
          (@Transfer.Prog.rep_readType q73 _ _ _ _ (@Transfer.Prog.models_push q73 (PUnit.{1}) _ q4 _ z.f _ q74 (@Transfer.Prog.models_empty q73) q75)) q100 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 (Type 2) Frame) q102 :)
        have q147 := fun (q113 : ShelfModel.Stage) => have q145 := (fun (q114 : ShelfModel.Sample → Frame) (q115 : Rep q113 z.f q114) => have q143 := (fun (q116 : Reidx q113) (q117 : (i : ShelfModel.Sample) → Shape (q114 (q116.run i)).g)
          (q118 : Rep q116.stage a.val q117) => have q119 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q114 (q116.run i)) (@Transfer.Prog.models_empty q116.stage) (Rep.reidx q115 q116) :);
          have q120 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q117 q119 q118 :); have q121 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q120 :);
          have q142 := (fun (q122 : Reidx q116.stage) (q123 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q114 (q116.run (q122.run i))).C) (q117 (q122.run i))) (q124 : Rep q122.stage x q123) =>
          have q125 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q114 (q116.run (q122.run i))) (@Transfer.Prog.models_empty q122.stage) (Rep.reidx (Rep.reidx q115 q116) q122) :);
          have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ (@Transfer.Prog.models_push _ _ _ q14 _ x _ q123 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q125 (@Rep.reidx _ _ _ a.val q117 q118 q122)) q124) :);
          have q127 := (@Transfer.Prog.models_push q122.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q18 (fun i =>
          ⟨PUnit.unit, q114 (q116.run (q122.run i))⟩) (fun i => Bundle.ctx (q123 i)) q125 q126 :); have q128 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q127 :); have q141 := (fun (q129 : Reidx q122.stage)
          (q130 : (i : ShelfModel.Sample) → (Bundle.ctx (q123 (q129.run i))).I) (q131 : Rep q129.stage i q130) => have q132 := (Rep.reidx (Rep.reidx (Rep.reidx q115 q116) q122) q129 :); have q133 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame) q4 _ z.f _ (fun i => q114 (q116.run (q122.run (q129.run i)))) (@Transfer.Prog.models_empty q129.stage) q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q117
          (q122.run (q129.run i))) q133 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q117 q118 q122) q129) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q14 _ x _ (fun i => q123
          (q129.run i)) q134 (Rep.reidx q124 q129) :); have q136 := (Transfer.Prog.models_push _ (fun ρ => (Bundle.ctx ρ.2).I) q24 _ i _ q130 q135 q131 :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.prod._proof_1 z c c) _
          (@Transfer.Prog.models_push _ _ _ q17 _ c _ _ (@Transfer.Prog.models_push _ _ _ q17 _ c _ _ q133 (@Transfer.Prog.rep_read _ _ _ _ _ q17 (Transfer.doneClose _ _ q66) _ q136)) (@Transfer.Prog.rep_read _ _ _ _ _ q17
          (Transfer.doneClose _ _ q66) _ q136)) :); have q138 := (@Transfer.Prog.models_push q129.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q17 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Frame) q4 Transfer.Prog.empty z.f) (Stage.prod c c) (fun i => ⟨PUnit.unit, q114 (q116.run (q122.run (q129.run i)))⟩) (fun i => Ctx.prod (Bundle.ctx (Bundle.single (Catalog.tokens (q114 (q116.run (q122.run (q129.run i)))).C) ((q123
          (q129.run i)).l.slot (q130 i)))) (Bundle.ctx (Bundle.single (Catalog.tokens (q114 (q116.run (q122.run (q129.run i)))).C) ((q123 (q129.run i)).l.slot (q130 i))))) q133 q137 :); have q139 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Shot ρ.2.Ω) _ _ q138 :); have q140 := (@Transfer.Prog.fits q129.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × (Bundle.ctx ρ.2).I) (fun ρ => Shot (Ctx.prod (Bundle.ctx
          (Bundle.single (Catalog.tokens ρ.1.1.1.2.C) (ρ.1.2.l.slot ρ.2))) (Bundle.ctx (Bundle.single (Catalog.tokens ρ.1.1.1.2.C) (ρ.1.2.l.slot ρ.2)))).Ω) (fun ρ =>
          { Dest := ρ.1.1.1.2.g.Rep → ((Catalog.tokens ρ.1.1.1.2.C).shape (ρ.1.2.l.slot ρ.2)).Sig, fn := fun u j => u.1 j - u.2 j }) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => (Bundle.ctx ρ.2).I) q24 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
          (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) x) i) (scans (Stage.prod c c)) (fun i => ⟨⟨⟨⟨PUnit.unit, q114 (q116.run (q122.run (q129.run i)))⟩, q117
          (q122.run (q129.run i))⟩, q123 (q129.run i)⟩, q130 i⟩) q136 q139 :); (Transfer.doneBase q129.stage _ q140 :) :); (Transfer.discharge _ _ q24 _ _ q128 q141 :) :); (Transfer.discharge _ _ q14 _ _ q121 q142 :) :);
          (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q113 _ _ _ _ (@Transfer.Prog.models_push q113 (PUnit.{1}) _ q4 _ z.f _ q114 (@Transfer.Prog.models_empty q113) q115)) q143 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q113 (Type 2) Frame) q145 :)
        have q178 := fun (q1 : ShelfModel.Stage) => have q176 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q174 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Shape (q2 (q5.run i)).g)
          (q7 : Rep q5.stage a.val q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.models_push _
          (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q6 q8 q7 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q9 :); have q173 := (fun (q11 : Reidx q5.stage)
          (q12 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q5.run (q11.run i))).C) (q6 (q11.run i))) (q13 : Rep q11.stage x q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run
          (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q5) q11) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ (@Transfer.Prog.models_push _ _ _ q14 _ x _ q12
          (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q15 (@Rep.reidx _ _ _ a.val q6 q7 q11)) q13) :); have q19 := (@Transfer.Prog.models_push q11.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q17
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q18 (fun i => ⟨PUnit.unit, q2 (q5.run (q11.run i))⟩) (fun i => Bundle.ctx (q12 i)) q15 q16 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.2.I) _ _ q19 :); have q172 := (fun (q21 : Reidx q11.stage) (q22 : (i : ShelfModel.Sample) → (Bundle.ctx (q12 (q21.run i))).I) (q23 : Rep q21.stage i q22) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
          (fun i => q2 (q5.run (q11.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _
          (fun i => q6 (q11.run (q21.run i))) q25 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q6 q7 q11) q21) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q14 _ x _ (fun i => q12
          (q21.run i)) q26 (Rep.reidx q13 q21) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ q27 :); have q29 := (@Transfer.Prog.models_push q21.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q18 (fun i => ⟨PUnit.unit, q2 (q5.run (q11.run (q21.run i)))⟩) (fun i => Bundle.ctx (q12 (q21.run i))) q25 q28 :);
          have q30 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
          (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q18) q18 (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q11.run (q21.run i)))⟩, Bundle.ctx (q12 (q21.run i))⟩)
          (fun i => Bundle.ctx (q12 (q21.run i))) q29 q28 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.prod._proof_1 z q18 q18) _ q30 :); have q33 := (@Transfer.Prog.models_push q21.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx
          (Catalog.Sym (Catalog.tokens ρ.2.C))) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q32 (fun i => ⟨PUnit.unit, q2 (q5.run (q11.run (q21.run i)))⟩) (fun i => Ctx.prod (Bundle.ctx (q12 (q21.run i)))
          (Bundle.ctx (q12 (q21.run i)))) q25 q31 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q66) _ (@Transfer.Prog.models_push _ _ _ q24 _ i _ q22 q27 q23) :); have q68 := (Transfer.Prog.models_push _
          (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q17 _ c _ (fun i => Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q5.run (q11.run (q21.run i)))).C) ((q12 (q21.run i)).l.slot (q22 i)))) q25 q67 :);
          have q69 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q17 _ c _ (fun i => Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q5.run (q11.run (q21.run i)))).C) ((q12 (q21.run i)).l.slot
          (q22 i)))) q68 q67 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.prod._proof_1 z c c) _ q69 :); have q71 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q17 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Frame) q4 Transfer.Prog.empty z.f) q32) (Stage.prod c c) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q11.run (q21.run i)))⟩, Ctx.prod (Bundle.ctx (q12 (q21.run i))) (Bundle.ctx (q12 (q21.run i)))⟩) (fun i => Ctx.prod (Bundle.ctx
          (Bundle.single (Catalog.tokens (q2 (q5.run (q11.run (q21.run i)))).C) ((q12 (q21.run i)).l.slot (q22 i)))) (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q5.run (q11.run (q21.run i)))).C) ((q12 (q21.run i)).l.slot
          (q22 i))))) q33 q70 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q104) _ q27 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q24 _ (fun i => (Bundle.ctx (q12
          (q21.run i))).I) (@Transfer.Prog.models_empty q21.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q29) :); have q107 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q33 :); have q108 := (Transfer.Prog.models_push _
          (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q72 _ (fun i => Shot (Ctx.prod (Bundle.ctx (q12 (q21.run i))) (Bundle.ctx (q12 (q21.run i)))).Ω) q106 q107 :); have q109 := (@Transfer.Prog.models_push q21.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type 1) (fun ρ => ρ.1.2 → ρ.2) q97 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type 1) (GermKit.U.standard (Type 1)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty q24) q72) (cells x) (fun i => ⟨⟨PUnit.unit, (Bundle.ctx (q12 (q21.run i))).I⟩, Shot (Ctx.prod (Bundle.ctx (q12 (q21.run i))) (Bundle.ctx (q12 (q21.run i)))).Ω⟩) (fun i i_1 =>
          { Dest := (q2 (q5.run (q11.run (q21.run i)))).g.Rep → ((Catalog.tokens (q2 (q5.run (q11.run (q21.run i)))).C).shape ((q12 (q21.run i)).l.slot i_1)).Sig, fn := fun u j => DFunLike.coe (q12 (q21.run i)).coords
              (u.1 j - u.2 j) i_1 }) q108 q105 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q24 _ i _ q22 q109 q23 :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q24 q72 (cells x) i) _ q110 :);
          have q112 := (@Transfer.Prog.models_push q21.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Shot ρ.1.2.Ω) q72 (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q32) (Stage.prod c c)) (ieval (cells x) i) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q11.run (q21.run i)))⟩, Ctx.prod (Bundle.ctx
          (q12 (q21.run i))) (Bundle.ctx (q12 (q21.run i)))⟩, Ctx.prod (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q5.run (q11.run (q21.run i)))).C) ((q12 (q21.run i)).l.slot (q22 i)))) (Bundle.ctx (Bundle.single (Catalog.tokens (q2
          (q5.run (q11.run (q21.run i)))).C) ((q12 (q21.run i)).l.slot (q22 i))))⟩) (fun i => { Dest := (q2 (q5.run (q11.run (q21.run i)))).g.Rep → ((Catalog.tokens (q2 (q5.run (q11.run (q21.run i)))).C).shape ((q12 (q21.run i)).l.slot
                                                                                                  (q22 i))).Sig, fn := fun u j => DFunLike.coe (q12 (q21.run i)).coords (u.1 j - u.2 j) (q22 i) }) q71 q111 :);
          have q148 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q147) _ (@Transfer.Prog.models_push _ _ _ q24 _ i _ q22 q27 q23) :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) (scans
          (Stage.prod c c)) _ f _ (fun i => { Dest := (q2 (q5.run (q11.run (q21.run i)))).g.Rep → ((Catalog.tokens (q2 (q5.run (q11.run (q21.run i)))).C).shape ((q12 (q21.run i)).l.slot (q22 i))).Sig, fn := fun u j =>
                                                u.1 j - u.2 j }) q112 q148 :); have q150 := (Transfer.Prog.tr_readProp _ (fun ρ => ∃ f, Ctx.Project ρ.1.1.1.2 ρ.1.1.2 f ∧ ∀ (a b : ρ.1.1.1.2.Ω), ρ.1.2.fn a = ρ.1.2.fn b ↔ ρ.2.fn (f a) = ρ.2.fn
          (f b)) _ _ q149 :); have q171 := (fun (q151 : Reidx q21.stage) (q152 : ∀ (i : ShelfModel.Sample), ∃ (f : Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C)) (Ctx.prod (α := Catalog.Sym
          (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C)) (Bundle.ctx (q12 (q21.run (q151.run i)))) (Bundle.ctx (q12 (q21.run (q151.run i))))) → Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q5.run (q11.run (q21.run
          (q151.run i))))).C)) (Ctx.prod (α := Catalog.Sym (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C)) (Bundle.ctx (α := Catalog.shape (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C) (SlotList.slot
          (Bundle.l (q12 (q21.run (q151.run i)))) (q22 (q151.run i)))) (Bundle.single (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C) (SlotList.slot (Bundle.l (q12 (q21.run (q151.run i)))) (q22 (q151.run i))))) (Bundle.ctx
          (α := Catalog.shape (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C) (SlotList.slot (Bundle.l (q12 (q21.run (q151.run i)))) (q22 (q151.run i)))) (Bundle.single (Catalog.tokens (q2 (q5.run (q11.run (q21.run
          (q151.run i))))).C) (SlotList.slot (Bundle.l (q12 (q21.run (q151.run i)))) (q22 (q151.run i))))))), Ctx.Project (α := Catalog.Sym (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C)) (Ctx.prod (α := Catalog.Sym
          (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C)) (Bundle.ctx (q12 (q21.run (q151.run i)))) (Bundle.ctx (q12 (q21.run (q151.run i))))) (Ctx.prod (α := Catalog.Sym (Catalog.tokens (q2 (q5.run (q11.run (q21.run
          (q151.run i))))).C)) (Bundle.ctx (α := Catalog.shape (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C) (SlotList.slot (Bundle.l (q12 (q21.run (q151.run i)))) (q22 (q151.run i)))) (Bundle.single (Catalog.tokens (q2
          (q5.run (q11.run (q21.run (q151.run i))))).C) (SlotList.slot (Bundle.l (q12 (q21.run (q151.run i)))) (q22 (q151.run i))))) (Bundle.ctx (α := Catalog.shape (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C)
          (SlotList.slot (Bundle.l (q12 (q21.run (q151.run i)))) (q22 (q151.run i)))) (Bundle.single (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C) (SlotList.slot (Bundle.l (q12 (q21.run (q151.run i)))) (q22
          (q151.run i)))))) f ∧ ∀ (a b : Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C)) (Ctx.prod (α := Catalog.Sym (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C)) (Bundle.ctx
          (q12 (q21.run (q151.run i)))) (Bundle.ctx (q12 (q21.run (q151.run i)))))), Eq (α := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C)) (Ctx.prod (α := Catalog.Sym
          (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C)) (Bundle.ctx (q12 (q21.run (q151.run i)))) (Bundle.ctx (q12 (q21.run
          (q151.run i)))))) { Dest := (q2 (q5.run (q11.run (q21.run (q151.run i))))).g.Rep → Shape.Sig (g := (q2 (q5.run (q11.run (q21.run (q151.run i))))).g) (Catalog.shape (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C)
                                (SlotList.slot (Bundle.l (q12 (q21.run (q151.run i)))) (q22 (q151.run i)))), fn := fun (u : Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C)) (Ctx.prod
                                (α := Catalog.Sym (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C)) (Bundle.ctx (q12 (q21.run (q151.run i)))) (Bundle.ctx (q12 (q21.run (q151.run i)))))) (j : (q2 (q5.run (q11.run (q21.run
                                (q151.run i))))).g.Rep) => DFunLike.coe (F := Shape.Iso (g := (q2 (q5.run (q11.run (q21.run (q151.run i))))).g) (q6 (q11.run (q21.run (q151.run i)))) (SlotList.bundle (Catalog.tokens (q2 (q5.run (q11.run
                                (q21.run (q151.run i))))).C) (Bundle.l (q12 (q21.run (q151.run i)))))) (β := fun (x : Shape.Sig (g := (q2 (q5.run (q11.run (q21.run (q151.run i))))).g) (q6 (q11.run (q21.run (q151.run i))))) => Shape.Sig
                                (g := (q2 (q5.run (q11.run (q21.run (q151.run i))))).g) (SlotList.bundle (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C) (Bundle.l (q12 (q21.run (q151.run i)))))) (Bundle.coords (q12
                                (q21.run (q151.run i)))) (u.1 j - u.2 j) (q22 (q151.run i)) })
          (Shot.fn { Dest := (q2 (q5.run (q11.run (q21.run (q151.run i))))).g.Rep → Shape.Sig (g := (q2 (q5.run (q11.run (q21.run (q151.run i))))).g) (Catalog.shape (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C)
                       (SlotList.slot (Bundle.l (q12 (q21.run (q151.run i)))) (q22 (q151.run i)))), fn := fun (u : Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C)) (Ctx.prod (α := Catalog.Sym
                       (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C)) (Bundle.ctx (q12 (q21.run (q151.run i)))) (Bundle.ctx (q12 (q21.run (q151.run i)))))) (j : (q2 (q5.run (q11.run (q21.run (q151.run i))))).g.Rep) =>
                       DFunLike.coe (F := Shape.Iso (g := (q2 (q5.run (q11.run (q21.run (q151.run i))))).g) (q6 (q11.run (q21.run (q151.run i)))) (SlotList.bundle (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C) (Bundle.l
                       (q12 (q21.run (q151.run i)))))) (β := fun (x : Shape.Sig (g := (q2 (q5.run (q11.run (q21.run (q151.run i))))).g) (q6 (q11.run (q21.run (q151.run i))))) => Shape.Sig (g := (q2 (q5.run (q11.run (q21.run
                       (q151.run i))))).g) (SlotList.bundle (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C) (Bundle.l (q12 (q21.run (q151.run i)))))) (Bundle.coords (q12 (q21.run (q151.run i)))) (u.1 j - u.2 j) (q22
          (q151.run i)) } a) (Shot.fn { Dest := (q2 (q5.run (q11.run (q21.run (q151.run i))))).g.Rep → Shape.Sig (g := (q2 (q5.run (q11.run (q21.run (q151.run i))))).g) (Catalog.shape (Catalog.tokens (q2 (q5.run (q11.run (q21.run
                                          (q151.run i))))).C) (SlotList.slot (Bundle.l (q12 (q21.run (q151.run i)))) (q22 (q151.run i)))), fn := fun (u : Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q5.run (q11.run (q21.run
                                          (q151.run i))))).C)) (Ctx.prod (α := Catalog.Sym (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C)) (Bundle.ctx (q12 (q21.run (q151.run i)))) (Bundle.ctx (q12 (q21.run
                                          (q151.run i)))))) (j : (q2 (q5.run (q11.run (q21.run (q151.run i))))).g.Rep) => DFunLike.coe (F := Shape.Iso (g := (q2 (q5.run (q11.run (q21.run (q151.run i))))).g) (q6 (q11.run (q21.run
                                          (q151.run i)))) (SlotList.bundle (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C) (Bundle.l (q12 (q21.run (q151.run i)))))) (β := fun (x : Shape.Sig (g := (q2 (q5.run (q11.run
                                          (q21.run (q151.run i))))).g) (q6 (q11.run (q21.run (q151.run i))))) => Shape.Sig (g := (q2 (q5.run (q11.run (q21.run (q151.run i))))).g) (SlotList.bundle (Catalog.tokens (q2 (q5.run (q11.run
                                          (q21.run (q151.run i))))).C) (Bundle.l (q12 (q21.run (q151.run i)))))) (Bundle.coords (q12 (q21.run (q151.run i)))) (u.1 j - u.2 j) (q22 (q151.run i)) } b) ↔ Eq (α := Shot.Dest (X := Ctx.Ω
          (α := Catalog.Sym (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C)) (Ctx.prod (α := Catalog.Sym (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C)) (Bundle.ctx (α := Catalog.shape (Catalog.tokens
          (q2 (q5.run (q11.run (q21.run (q151.run i))))).C) (SlotList.slot (Bundle.l (q12 (q21.run (q151.run i)))) (q22 (q151.run i)))) (Bundle.single (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C) (SlotList.slot
          (Bundle.l (q12 (q21.run (q151.run i)))) (q22 (q151.run i))))) (Bundle.ctx (α := Catalog.shape (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C) (SlotList.slot (Bundle.l (q12 (q21.run (q151.run i)))) (q22
          (q151.run i)))) (Bundle.single (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C) (SlotList.slot (Bundle.l (q12 (q21.run (q151.run i)))) (q22
          (q151.run i))))))) { Dest := (q2 (q5.run (q11.run (q21.run (q151.run i))))).g.Rep → Shape.Sig (g := (q2 (q5.run (q11.run (q21.run (q151.run i))))).g) (Catalog.shape (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C)
                                 (SlotList.slot (Bundle.l (q12 (q21.run (q151.run i)))) (q22 (q151.run i)))), fn := fun (u : Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C)) (Ctx.prod
                                 (α := Catalog.Sym (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C)) (Bundle.ctx (α := Catalog.shape (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C) (SlotList.slot (Bundle.l
                                 (q12 (q21.run (q151.run i)))) (q22 (q151.run i)))) (Bundle.single (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C) (SlotList.slot (Bundle.l (q12 (q21.run (q151.run i)))) (q22
                                 (q151.run i))))) (Bundle.ctx (α := Catalog.shape (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C) (SlotList.slot (Bundle.l (q12 (q21.run (q151.run i)))) (q22 (q151.run i)))) (Bundle.single
                                 (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C) (SlotList.slot (Bundle.l (q12 (q21.run (q151.run i)))) (q22 (q151.run i))))))) (j : (q2 (q5.run (q11.run (q21.run (q151.run i))))).g.Rep) =>
                                 u.1 j - u.2 j }) (Shot.fn { Dest := (q2 (q5.run (q11.run (q21.run (q151.run i))))).g.Rep → Shape.Sig (g := (q2 (q5.run (q11.run (q21.run (q151.run i))))).g) (Catalog.shape (Catalog.tokens (q2 (q5.run
                                                               (q11.run (q21.run (q151.run i))))).C) (SlotList.slot (Bundle.l (q12 (q21.run (q151.run i)))) (q22 (q151.run i)))), fn := fun (u : Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2
                                                               (q5.run (q11.run (q21.run (q151.run i))))).C)) (Ctx.prod (α := Catalog.Sym (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C)) (Bundle.ctx (α := Catalog.shape
                                                               (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C) (SlotList.slot (Bundle.l (q12 (q21.run (q151.run i)))) (q22 (q151.run i)))) (Bundle.single (Catalog.tokens (q2
                                                               (q5.run (q11.run (q21.run (q151.run i))))).C) (SlotList.slot (Bundle.l (q12 (q21.run (q151.run i)))) (q22 (q151.run i))))) (Bundle.ctx (α := Catalog.shape (Catalog.tokens (q2
                                                               (q5.run (q11.run (q21.run (q151.run i))))).C) (SlotList.slot (Bundle.l (q12 (q21.run (q151.run i)))) (q22 (q151.run i)))) (Bundle.single (Catalog.tokens (q2 (q5.run (q11.run
                                                               (q21.run (q151.run i))))).C) (SlotList.slot (Bundle.l (q12 (q21.run (q151.run i)))) (q22 (q151.run i))))))) (j : (q2 (q5.run (q11.run (q21.run (q151.run i))))).g.Rep) =>
                                                               u.1 j - u.2 j } (f a)) (Shot.fn { Dest := (q2 (q5.run (q11.run (q21.run (q151.run i))))).g.Rep → Shape.Sig (g := (q2 (q5.run (q11.run (q21.run (q151.run i))))).g) (Catalog.shape
                                                                                                   (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C) (SlotList.slot (Bundle.l (q12 (q21.run (q151.run i)))) (q22
                                                                                                   (q151.run i)))), fn := fun (u : Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C)) (Ctx.prod
                                                                                                   (α := Catalog.Sym (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C)) (Bundle.ctx (α := Catalog.shape (Catalog.tokens (q2
                                                                                                   (q5.run (q11.run (q21.run (q151.run i))))).C) (SlotList.slot (Bundle.l (q12 (q21.run (q151.run i)))) (q22 (q151.run i)))) (Bundle.single
                                                                                                   (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C) (SlotList.slot (Bundle.l (q12 (q21.run (q151.run i)))) (q22
                                                                                                   (q151.run i))))) (Bundle.ctx (α := Catalog.shape (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C) (SlotList.slot (Bundle.l
                                                                                                   (q12 (q21.run (q151.run i)))) (q22 (q151.run i)))) (Bundle.single (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C)
                                                                                                   (SlotList.slot (Bundle.l (q12 (q21.run (q151.run i)))) (q22 (q151.run i))))))) (j : (q2 (q5.run (q11.run (q21.run (q151.run i))))).g.Rep) =>
                                                                                                   u.1 j - u.2 j } (f b))) => have q153 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q21) q151 :);
          have q154 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q11.run (q21.run (q151.run i))))) (@Transfer.Prog.models_empty q151.stage) q153 :); have q155 := (Rep.reidx (@Rep.reidx _ _ _ a.val _
          (@Rep.reidx _ _ _ a.val q6 q7 q11) q21) q151 :); have q156 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q6 (q11.run (q21.run (q151.run i)))) q154 q155 :);
          have q157 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q14 _ x _ (fun i => q12 (q21.run (q151.run i))) q156 (@Rep.reidx _ q14 _ x _ (Rep.reidx q13 q21) q151) :);
          have q158 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ q157 :); have q159 := (@Transfer.Prog.models_push q151.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q17
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q18 (fun i => ⟨PUnit.unit, q2 (q5.run (q11.run (q21.run (q151.run i))))⟩) (fun i => Bundle.ctx (q12 (q21.run (q151.run i)))) q154 q158 :);
          have q160 := (@Transfer.Prog.models_push q151.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
          (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q18) q18 (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q11.run (q21.run (q151.run i))))⟩, Bundle.ctx (q12
          (q21.run (q151.run i)))⟩) (fun i => Bundle.ctx (q12 (q21.run (q151.run i)))) q159 q158 :); have q161 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.prod._proof_1 z q18 q18) _ q160 :);
          have q162 := (@Transfer.Prog.models_push q151.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q32 (fun i =>
          ⟨PUnit.unit, q2 (q5.run (q11.run (q21.run (q151.run i))))⟩) (fun i => Ctx.prod (Bundle.ctx (q12 (q21.run (q151.run i)))) (Bundle.ctx (q12 (q21.run (q151.run i))))) q154 q161 :); have q163 := (Transfer.Prog.models_push _ (fun ρ =>
          Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q17 _ c _ (fun i => Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C) ((q12 (q21.run (q151.run i))).l.slot (q22 (q151.run i))))) q154
          (@Transfer.Prog.rep_read _ _ _ _ _ q17 (Transfer.doneClose _ _ q66) _ (@Transfer.Prog.models_push _ _ _ q24 _ i _ _ q157 (@Rep.reidx _ q24 _ i q22 q23 q151))) :); have q164 := (Transfer.Prog.models_push _ (fun ρ => Ctx
          (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q17 _ c _ (fun i => Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C) ((q12 (q21.run (q151.run i))).l.slot (q22 (q151.run i))))) q163
          (@Transfer.Prog.rep_read _ _ _ _ _ q17 (Transfer.doneClose _ _ q66) _ (@Transfer.Prog.models_push _ _ _ q24 _ i _ _ q157 (@Rep.reidx _ q24 _ i q22 q23 q151))) :); have q165 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Stage.prod._proof_1 z c c) _ q164 :); have q166 := (@Transfer.Prog.models_push q151.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q17
          (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q32) (Stage.prod c c) (fun i => ⟨⟨PUnit.unit, q2
          (q5.run (q11.run (q21.run (q151.run i))))⟩, Ctx.prod (Bundle.ctx (q12 (q21.run (q151.run i)))) (Bundle.ctx (q12 (q21.run (q151.run i))))⟩) (fun i => Ctx.prod (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q5.run (q11.run (q21.run
          (q151.run i))))).C) ((q12 (q21.run (q151.run i))).l.slot (q22 (q151.run i))))) (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q5.run (q11.run (q21.run (q151.run i))))).C) ((q12 (q21.run (q151.run i))).l.slot (q22
          (q151.run i)))))) q162 q165 :); have q167 := (Transfer.Prog.tr_readProp _ (fun ρ => ∃ f, Ctx.Project ρ.1.2 ρ.2 f) _ _ q166 :); have q169 := (fun (q168 : ShelfModel.Sample) => q0 _ _ _ (q152 q168) :);
          (Transfer.doneBase q151.stage _ (Transfer.finish _ _ q167 q169) :) :); (Transfer.dischargeProof _ _ _ m _ q150 q171 :) :); (Transfer.discharge _ _ q24 _ _ q20 q172 :) :); (Transfer.discharge _ _ q14 _ _ q10 q173 :) :);
          (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q174 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q176 :)
        exact Transfer.doneClose _ _ q178); clear x cell_le h i c f m; intro capture capture x i m); obtain ⟨_,p,_⟩ := m; exact ⟨_,p⟩)
  refine (f.recOne ω k).reads.ale ((h.active i).awake.reads ω) h.on ?_
  intro w hw
  have : f.one.reader w ≤ (x.tok i).slot.reader w +
      (z.M⁻¹ + (x.tok i).size / z.Gbig) := by
    (suffices q0 : ∀ (F : Frame) (capture : Shape F.g) {x : Bundle (Catalog.tokens F.C) capture} (w : Oracle.World), Window F (Bundle.ctx x) w → ∀ (i : (Bundle.ctx x).toSlotList (α := Catalog.Sym (Catalog.tokens F.C)).I), (fun
       (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens F.C)) (F.reader.table (E := F.extra) (book := F.book) w) none (Tape.tap (α := Catalog.Sym (Catalog.tokens F.C)) (Ctx.prod (α := Catalog.Sym (Catalog.tokens F.C))
       (Bundle.ctx (Bundle.single (Catalog.tokens F.C) (x.l.slot i))) (Bundle.ctx (Bundle.single (Catalog.tokens F.C) (x.l.slot i)))) (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := (Ctx.prod (α := Catalog.Sym (Catalog.tokens F.C))
       (Bundle.ctx (Bundle.single (Catalog.tokens F.C) (x.l.slot i))) (Bundle.ctx (Bundle.single (Catalog.tokens F.C) (x.l.slot i)))).Ω (α := Catalog.Sym
       (Catalog.tokens F.C))) { Dest := F.g.Rep → (Catalog.shape (Catalog.tokens F.C) (x.l.slot i)).Sig, fn := fun (u : (Ctx.prod (α := Catalog.Sym (Catalog.tokens F.C)) (Bundle.ctx (Bundle.single (Catalog.tokens F.C) (x.l.slot i)))
                                  (Bundle.ctx (Bundle.single (Catalog.tokens F.C) (x.l.slot i)))).Ω (α := Catalog.Sym (Catalog.tokens F.C))) (j : F.g.Rep) => u.1 j - u.2 j })
       (Shot.fn { Dest := F.g.Rep → (Catalog.shape (Catalog.tokens F.C) (x.l.slot i)).Sig, fn := fun (u : (Ctx.prod (α := Catalog.Sym (Catalog.tokens F.C)) (Bundle.ctx (Bundle.single (Catalog.tokens F.C) (x.l.slot i))) (Bundle.ctx
                    (Bundle.single (Catalog.tokens F.C) (x.l.slot i)))).Ω (α := Catalog.Sym (Catalog.tokens F.C))) (j : F.g.Rep) => u.1 j - u.2 j }))) w ≤ (fun (w : Oracle.World) => Db.rate (α := Catalog.Sym (Catalog.tokens F.C))
       (F.reader.table (E := F.extra) (book := F.book) w) (Catalog.Slot.key (x.l.slot i))) w + ((Nat.cast F.s.M)⁻¹ + Shape.vol (Catalog.Tok.shape (x.l.slot i)) / Nat.cast F.s.G) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q15 := batches a
        let q20 := contexts z
        let q36 := Stage.idx (stage x)
        let q37 := fixed ℝ
        let q38 := Stage.prod c c
        have q39 := @ieval._proof_1 Oracle.Worlds q37 (Reel.reader (Scan.one f)) w
        have q40 := @Reel.reader._proof_1 z q38 (cold z) (Scan.one f)
        have q73 := fun (q41 : ShelfModel.Stage) => have q71 := (fun (q42 : ShelfModel.Sample → Frame) (q43 : Rep q41 z.f q42) => have q69 := (fun (q44 : Reidx q41) (q45 : (i : ShelfModel.Sample) → Shape (q42 (q44.run i)).g)
          (q46 : Rep q44.stage a.val q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q42 (q44.run i)) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx q43 q44) :);
          have q48 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q45 q47 q46 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q48 :); have q68 := (fun
          (q50 : Reidx q44.stage) (q51 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q42 (q44.run (q50.run i))).C) (q45 (q50.run i))) (q52 : Rep q50.stage x q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q42 (q44.run (q50.run i))) (@Transfer.Prog.models_empty q50.stage) (Rep.reidx (Rep.reidx q43 q44) q50) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _
          (@Transfer.Prog.models_push _ _ _ q15 _ x _ q51 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q53 (@Rep.reidx _ _ _ a.val q45 q46 q50)) q52) :); have q55 := (@Transfer.Prog.models_push q50.stage ((_ : PUnit.{1}) × Frame)
          (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q42 (q44.run (q50.run i))⟩) (fun i => Bundle.ctx
          (q51 i)) q53 q54 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q55 :); have q67 := (fun (q57 : Reidx q50.stage) (q58 : (i : ShelfModel.Sample) → (Bundle.ctx (q51 (q57.run i))).I) (q59 : Rep q57.stage i q58) =>
          have q60 := (Rep.reidx (Rep.reidx (Rep.reidx q43 q44) q50) q57 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q42 (q44.run (q50.run (q57.run i))))
          (@Transfer.Prog.models_empty q57.stage) q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q45 (q50.run (q57.run i))) q61 (@Rep.reidx _ _ _ a.val _
          (@Rep.reidx _ _ _ a.val q45 q46 q50) q57) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q15 _ x _ (fun i => q51 (q57.run i)) q62 (Rep.reidx q52 q57) :);
          have q64 := (Transfer.Prog.models_push _ (fun ρ => (Bundle.ctx ρ.2).I) q36 _ i _ q58 q63 q59 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q61 :);
          have q66 := (@Transfer.Prog.fits q57.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × (Bundle.ctx ρ.2).I) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.1.2.C))) (fun ρ =>
          Bundle.ctx (Bundle.single (Catalog.tokens ρ.1.1.1.2.C) (ρ.1.2.l.slot ρ.2))) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => (Bundle.ctx ρ.2).I) q36
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) i) q20 (fun i => ⟨⟨⟨⟨PUnit.unit, q42 (q44.run (q50.run (q57.run i)))⟩, q45 (q50.run (q57.run i))⟩, q51
          (q57.run i)⟩, q58 i⟩) q64 q65 :); (Transfer.doneBase q57.stage _ q66 :) :); (Transfer.discharge _ _ q36 _ _ q56 q67 :) :); (Transfer.discharge _ _ q15 _ _ q49 q68 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _
          (@Transfer.Prog.rep_readType q41 _ _ _ _ (@Transfer.Prog.models_push q41 (PUnit.{1}) _ _ _ z.f _ q42 (@Transfer.Prog.models_empty q41) q43)) q69 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 (Type 2) Frame) q71 :)
        have q120 := fun (q86 : ShelfModel.Stage) => have q118 := (fun (q87 : ShelfModel.Sample → Frame) (q88 : Rep q86 z.f q87) => have q116 := (fun (q89 : Reidx q86) (q90 : (i : ShelfModel.Sample) → Shape (q87 (q89.run i)).g)
          (q91 : Rep q89.stage a.val q90) => have q92 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q87 (q89.run i)) (@Transfer.Prog.models_empty q89.stage) (Rep.reidx q88 q89) :);
          have q93 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q90 q92 q91 :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q93 :); have q115 := (fun
          (q95 : Reidx q89.stage) (q96 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q87 (q89.run (q95.run i))).C) (q90 (q95.run i))) (q97 : Rep q95.stage x q96) => have q98 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q87 (q89.run (q95.run i))) (@Transfer.Prog.models_empty q95.stage) (Rep.reidx (Rep.reidx q88 q89) q95) :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _
          (@Transfer.Prog.models_push _ _ _ q15 _ x _ q96 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q98 (@Rep.reidx _ _ _ a.val q90 q91 q95)) q97) :); have q100 := (@Transfer.Prog.models_push q95.stage ((_ : PUnit.{1}) × Frame)
          (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q87 (q89.run (q95.run i))⟩) (fun i => Bundle.ctx
          (q96 i)) q98 q99 :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q100 :); have q114 := (fun (q102 : Reidx q95.stage) (q103 : (i : ShelfModel.Sample) → (Bundle.ctx (q96 (q102.run i))).I)
          (q104 : Rep q102.stage i q103) => have q105 := (Rep.reidx (Rep.reidx (Rep.reidx q88 q89) q95) q102 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q87 (q89.run (q95.run
          (q102.run i)))) (@Transfer.Prog.models_empty q102.stage) q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q90 (q95.run (q102.run i))) q106 (@Rep.reidx _ _ _ a.val _
          (@Rep.reidx _ _ _ a.val q90 q91 q95) q102) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q15 _ x _ (fun i => q96 (q102.run i)) q107 (Rep.reidx q97 q102) :);
          have q109 := (Transfer.Prog.models_push _ (fun ρ => (Bundle.ctx ρ.2).I) q36 _ i _ q103 q108 q104 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.prod._proof_1 z c c) _ (@Transfer.Prog.models_push _ _ _ q20 _ c _ _
          (@Transfer.Prog.models_push _ _ _ q20 _ c _ _ q106 (@Transfer.Prog.rep_read _ _ _ _ _ q20 (Transfer.doneClose _ _ q73) _ q109)) (@Transfer.Prog.rep_read _ _ _ _ _ q20 (Transfer.doneClose _ _ q73) _ q109)) :);
          have q111 := (@Transfer.Prog.models_push q102.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q38
          (fun i => ⟨PUnit.unit, q87 (q89.run (q95.run (q102.run i)))⟩) (fun i => Ctx.prod (Bundle.ctx (Bundle.single (Catalog.tokens (q87 (q89.run (q95.run (q102.run i)))).C) ((q96 (q102.run i)).l.slot (q103 i)))) (Bundle.ctx
          (Bundle.single (Catalog.tokens (q87 (q89.run (q95.run (q102.run i)))).C) ((q96 (q102.run i)).l.slot (q103 i))))) q106 q110 :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q111 :);
          have q113 := (@Transfer.Prog.fits q102.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × (Bundle.ctx ρ.2).I) (fun ρ => Shot (Ctx.prod (Bundle.ctx (Bundle.single
          (Catalog.tokens ρ.1.1.1.2.C) (ρ.1.2.l.slot ρ.2))) (Bundle.ctx (Bundle.single (Catalog.tokens ρ.1.1.1.2.C) (ρ.1.2.l.slot ρ.2)))).Ω) (fun ρ =>
          { Dest := ρ.1.1.1.2.g.Rep → ((Catalog.tokens ρ.1.1.1.2.C).shape (ρ.1.2.l.slot ρ.2)).Sig, fn := fun u j => u.1 j - u.2 j }) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => (Bundle.ctx ρ.2).I) q36 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
          (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) i) (scans q38) (fun i => ⟨⟨⟨⟨PUnit.unit, q87 (q89.run (q95.run (q102.run i)))⟩, q90 (q95.run
          (q102.run i))⟩, q96 (q102.run i)⟩, q103 i⟩) q109 q112 :); (Transfer.doneBase q102.stage _ q113 :) :); (Transfer.discharge _ _ q36 _ _ q101 q114 :) :); (Transfer.discharge _ _ q15 _ _ q94 q115 :) :); (Transfer.discharge _ _
          (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q86 _ _ _ _ (@Transfer.Prog.models_push q86 (PUnit.{1}) _ _ _ z.f _ q87 (@Transfer.Prog.models_empty q86) q88)) q116 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q86 (Type 2) Frame) q118 :)
        let q133 := tok x i
        let q134 := Slot.reader (Tok.slot q133)
        let q135 := ieval q134 w
        let q136 := Tok.size q133 / Input.Gbig z
        let q137 := (Input.M z)⁻¹ + q136
        have q147 := @instAddHy._proof_1 ℝ Real.instAdd ((Input.M z)⁻¹) q136
        have q152 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (Tok.size q133) (Input.Gbig z)
        have q176 := fun (q1 : ShelfModel.Stage) => have q174 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q172 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q170 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q6.run i))).g) (q8 : Rep q6.stage a.val q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
          (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q7 q9 q8 :);
          have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q10 :); have q169 := (fun (q12 : Reidx q6.stage) (q13 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q6.run
          (q12.run i)))).C) (q7 (q12.run i))) (q14 : Rep q12.stage x q13) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage)
          (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q12) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ (@Transfer.Prog.models_push _ _ _ q15 _ x _ q13 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q18
          (@Rep.reidx _ _ _ a.val q7 q8 q12)) q14) :); have q21 := (@Transfer.Prog.models_push q12.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run (q6.run (q12.run i)))⟩) (fun i => Bundle.ctx (q13 i)) q18 q19 :); have q167 := (fun (q16 : ShelfModel.Sample → Oracle.World)
          (q17 : Rep q12.stage w q16) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ w _ q16 q21 q17 :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => Window ρ.1.1.2 ρ.1.2 ρ.2) _ _ q22 :);
          have q166 := (fun (q24 : Reidx q12.stage) (q25 : ∀ (i : ShelfModel.Sample), Window (q2 (q4.run (q6.run (q12.run (q24.run i))))) (Bundle.ctx (q13 (q24.run i))) (q16 (q24.run i))) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q6) q12) q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q12.run (q24.run i))))) (@Transfer.Prog.models_empty q24.stage) q26 :);
          have q28 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q7 (q12.run (q24.run i))) q27 (Rep.reidx (@Rep.reidx _ _ _ a.val q7 q8 q12) q24) :); have q29 := (Transfer.Prog.models_push _
          (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q15 _ x _ (fun i => q13 (q24.run i)) q28 (Rep.reidx q14 q24) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ q29 :);
          have q31 := (@Transfer.Prog.models_push q24.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x)
          (fun i => ⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q24.run i))))⟩) (fun i => Bundle.ctx (q13 (q24.run i))) q27 q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q31 :); have q165 := (fun
          (q33 : Reidx q24.stage) (q34 : (i : ShelfModel.Sample) → (Bundle.ctx (q13 (q24.run (q33.run i)))).I) (q35 : Rep q33.stage i q34) => have q74 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
          (q4.run (q6.run (q12.run (q24.run (q33.run i)))))) (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ z.f _ q26 q33) :); have q75 := (Rep.reidx (Rep.reidx (@Rep.reidx _ _ _ a.val q7 q8 q12) q24) q33 :);
          have q76 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q7 (q12.run (q24.run (q33.run i)))) q74 q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) q15 _ x _ (fun i => q13 (q24.run (q33.run i))) q76 (Rep.reidx (Rep.reidx q14 q24) q33) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => (Bundle.ctx ρ.2).I) q36 _ i _ q34 q77 q35 :);
          have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q73) _ q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q20 _ c _ (fun i => Bundle.ctx (Bundle.single
          (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) ((q13 (q24.run (q33.run i))).l.slot (q34 i)))) q74 q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) q20 _ c _ (fun i => Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) ((q13 (q24.run (q33.run i))).l.slot (q34 i)))) q80 q79 :);
          have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.prod._proof_1 z c c) _ q81 :); have q83 := (@Transfer.Prog.models_push q33.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q20
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q38 (fun i => ⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))⟩) (fun i => Ctx.prod (Bundle.ctx (Bundle.single (Catalog.tokens
          (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) ((q13 (q24.run (q33.run i))).l.slot (q34 i)))) (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) ((q13 (q24.run
          (q33.run i))).l.slot (q34 i))))) q74 q82 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (cold._proof_1 z) _ q74 :); have q85 := (@Transfer.Prog.models_push q33.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) q38) (cold z) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))⟩, Ctx.prod (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run
          (q33.run i)))))).C) ((q13 (q24.run (q33.run i))).l.slot (q34 i)))) (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) ((q13 (q24.run (q33.run i))).l.slot (q34 i))))⟩) (fun i =>
          none) q83 q84 :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q120) _ q78 :); have q122 := (@Transfer.Prog.models_push q33.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (cold z) (fun i => ⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))⟩) (fun i => none) q74 q84 :);
          have q123 := (@Transfer.Prog.models_push q33.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q20 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V)
          (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (cold z)) q38 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))⟩, none⟩) (fun i => Ctx.prod (Bundle.ctx
          (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) ((q13 (q24.run (q33.run i))).l.slot (q34 i)))) (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run
          (q33.run i)))))).C) ((q13 (q24.run (q33.run i))).l.slot (q34 i))))) q122 q82 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q37 _ 1 _ (fun i => 1) q123 (@Transfer.tr_std q33.stage ℝ 1) :);
          have q125 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) (scans q38) _ f _ (fun i =>
          { Dest := (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).g.Rep → ((Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C).shape ((q13 (q24.run (q33.run i))).l.slot (q34 i))).Sig, fn := fun u j =>
              u.1 j - u.2 j }) q124 q121 :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@Scan.tap._proof_1 z q38 f (cold z) 1) _ q125 :); have q127 := (@Transfer.Prog.models_push q33.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx
          (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes q38 (cold z)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
          (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q38)
          (cold z)) (Scan.one f) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))⟩, Ctx.prod (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) ((q13 (q24.run
          (q33.run i))).l.slot (q34 i)))) (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) ((q13 (q24.run (q33.run i))).l.slot (q34 i))))⟩, none⟩) (fun (i : ShelfModel.Sample) => Tape.tap
          (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C)) (Ctx.prod (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C)) (Bundle.ctx (Bundle.single
          (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13 (q24.run (q33.run i)))) (q34 i)))) (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run
          (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13 (q24.run (q33.run i)))) (q34 i))))) (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := (Ctx.prod (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run
          (q33.run i)))))).C)) (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13 (q24.run (q33.run i)))) (q34 i)))) (Bundle.ctx (Bundle.single (Catalog.tokens
          (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13 (q24.run (q33.run i)))) (q34 i))))).Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run
          (q33.run i)))))).C))) { Dest := (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).g.Rep → (Catalog.shape (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13 (q24.run
                                    (q33.run i)))) (q34 i))).Sig, fn := fun (u : (Ctx.prod (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C)) (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run
                                    (q6.run (q12.run (q24.run (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13 (q24.run (q33.run i)))) (q34 i)))) (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run
                                    (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13 (q24.run (q33.run i)))) (q34 i))))).Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C))) (j : (q2 (q4.run
                                    (q6.run (q12.run (q24.run (q33.run i)))))).g.Rep) => u.1 j - u.2 j })
          (Shot.fn { Dest := (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).g.Rep → (Catalog.shape (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13 (q24.run (q33.run i))))
                       (q34 i))).Sig, fn := fun (u : (Ctx.prod (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C)) (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run
                       (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13 (q24.run (q33.run i)))) (q34 i)))) (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13
                       (q24.run (q33.run i)))) (q34 i))))).Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C))) (j : (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).g.Rep) =>
                       u.1 j - u.2 j })) q85 q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q33.stage)
          (@Transfer.tr_std q33.stage Type Oracle.World) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q37 _ (fun i => ℝ) q128 (@Transfer.tr_std q33.stage Type ℝ) :);
          have q130 := (@Transfer.Prog.models_push q33.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr Oracle.Worlds q37) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q37) (Reel.reader (Scan.one f)) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun (i : ShelfModel.Sample)
          (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C)) (Reader.table (E := (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).extra) (book := (q2 (q4.run
          (q6.run (q12.run (q24.run (q33.run i)))))).book) (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).reader w) none (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C))
          (Ctx.prod (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C)) (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) (SlotList.slot (Bundle.l
          (q13 (q24.run (q33.run i)))) (q34 i)))) (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13 (q24.run (q33.run i)))) (q34 i))))) (OfNat.ofNat
          (nat_lit 1)) (X := Shot.Dest (X := (Ctx.prod (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C)) (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run
          (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13 (q24.run (q33.run i)))) (q34 i)))) (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13 (q24.run
          (q33.run i)))) (q34 i))))).Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run
          (q33.run i)))))).C))) { Dest := (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).g.Rep → (Catalog.shape (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13 (q24.run
                                    (q33.run i)))) (q34 i))).Sig, fn := fun (u : (Ctx.prod (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C)) (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run
                                    (q6.run (q12.run (q24.run (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13 (q24.run (q33.run i)))) (q34 i)))) (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run
                                    (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13 (q24.run (q33.run i)))) (q34 i))))).Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C))) (j : (q2 (q4.run
                                    (q6.run (q12.run (q24.run (q33.run i)))))).g.Rep) => u.1 j - u.2 j })
          (Shot.fn { Dest := (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).g.Rep → (Catalog.shape (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13 (q24.run (q33.run i))))
                       (q34 i))).Sig, fn := fun (u : (Ctx.prod (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C)) (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run
                       (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13 (q24.run (q33.run i)))) (q34 i)))) (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13
                       (q24.run (q33.run i)))) (q34 i))))).Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C))) (j : (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).g.Rep) =>
                       u.1 j - u.2 j }))) q129 (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q127) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ w _ (fun i => q16 (q24.run (q33.run i))) q130 (Rep.reidx
          (Rep.reidx q17 q24) q33) :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q37 _ (ieval (Reel.reader (Scan.one f)) w) _ (fun (i : ShelfModel.Sample) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run
          (q12.run (q24.run (q33.run i)))))).C)) (Reader.table (E := (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).extra) (book := (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).book) (q2 (q4.run (q6.run (q12.run (q24.run
          (q33.run i)))))).reader (q16 (q24.run (q33.run i)))) none (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C)) (Ctx.prod (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run
          (q12.run (q24.run (q33.run i)))))).C)) (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13 (q24.run (q33.run i)))) (q34 i)))) (Bundle.ctx
          (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13 (q24.run (q33.run i)))) (q34 i))))) (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := (Ctx.prod (α := Catalog.Sym
          (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C)) (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13 (q24.run (q33.run i))))
          (q34 i)))) (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13 (q24.run (q33.run i)))) (q34 i))))).Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run
          (q6.run (q12.run (q24.run (q33.run i)))))).C))) { Dest := (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).g.Rep → (Catalog.shape (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) (SlotList.slot
                                                              (Bundle.l (q13 (q24.run (q33.run i)))) (q34 i))).Sig, fn := fun (u : (Ctx.prod (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C))
                                                              (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13 (q24.run (q33.run i)))) (q34 i)))) (Bundle.ctx
                                                              (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13 (q24.run (q33.run i)))) (q34 i))))).Ω (α := Catalog.Sym
                                                              (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C))) (j : (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).g.Rep) => u.1 j - u.2 j })
          (Shot.fn { Dest := (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).g.Rep → (Catalog.shape (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13 (q24.run (q33.run i))))
                       (q34 i))).Sig, fn := fun (u : (Ctx.prod (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C)) (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run
                       (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13 (q24.run (q33.run i)))) (q34 i)))) (Bundle.ctx (Bundle.single (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C) (SlotList.slot (Bundle.l (q13
                       (q24.run (q33.run i)))) (q34 i))))).Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).C))) (j : (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).g.Rep) =>
                       u.1 j - u.2 j }))) (@Transfer.Prog.models_empty q33.stage) (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q131) :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (@tok._proof_1 z a x i) _ q78 :);
          have q139 := (@Transfer.Prog.models_push q33.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Catalog.Tok ρ.2.C) (toks z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q133 (fun i =>
          ⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))⟩) (fun i => (q13 (q24.run (q33.run i))).l.slot (q34 i)) q74 q138 :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (@Tok.slot._proof_1 z q133) _ q139 :);
          have q141 := (@Transfer.Prog.models_push q33.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Catalog.Slot (Catalog.tokens ρ.2.C)) (slots z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f)
          (Tok.slot q133) (fun i => ⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))⟩) (fun i => Catalog.Slot.key ((q13 (q24.run (q33.run i))).l.slot (q34 i))) q74 q140 :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Slot.reader._proof_1 z (Tok.slot q133)) _ q141 :); have q143 := (@Transfer.Prog.models_push q33.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr Oracle.Worlds q37) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q37) q134 (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩)
          (fun i w => Db.rate ((q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).reader.table w) (Catalog.Slot.key ((q13 (q24.run (q33.run i))).l.slot (q34 i)))) q129 q142 :); have q144 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) Oracle.Worlds _ w _ (fun i => q16 (q24.run (q33.run i))) q143 (Rep.reidx (Rep.reidx q17 q24) q33) :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds q37 q134 w) _ q144 :);
          have q146 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q37 _ q135 _ (fun i => Db.rate ((q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).reader.table (q16 (q24.run (q33.run i)))) (Catalog.Slot.key ((q13 (q24.run
          (q33.run i))).l.slot (q34 i)))) (@Transfer.Prog.models_empty q33.stage) q145 :); have q148 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.M._proof_1 z) _ q74 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q37 _
          (Input.M z) _ (fun i => Nat.cast (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).s.M) (@Transfer.Prog.models_empty q33.stage) q148 :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv
          (Input.M z)) _ q149 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q37 _ ((Input.M z)⁻¹) _ (fun i => (Nat.cast (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).s.M)⁻¹)
          (@Transfer.Prog.models_empty q33.stage) q150 :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _ (@Tok.size._proof_1 z q133) _ q139 :); have q154 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q37 _ (Tok.size q133) _ (fun i =>
          Shape.vol (Catalog.Tok.shape ((q13 (q24.run (q33.run i))).l.slot (q34 i)))) (@Transfer.Prog.models_empty q33.stage) q153 :); have q155 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.Gbig._proof_1 z) _ q74 :);
          have q156 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q37 _ (Input.Gbig z) _ (fun i => Nat.cast (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).s.G) q154 q155 :); have q157 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q37 _ q136 _ (fun i => Shape.vol (Catalog.Tok.shape ((q13 (q24.run (q33.run i))).l.slot (q34 i))) / Nat.cast (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).s.G) q151 (Transfer.Prog.rep_read _ _ _ _ _ q152 _ q156) :);
          have q158 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q37 _ q137 _ (fun i => (Nat.cast (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).s.M)⁻¹ + Shape.vol (Catalog.Tok.shape ((q13 (q24.run (q33.run i))).l.slot
          (q34 i))) / Nat.cast (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).s.G) q146 (Transfer.Prog.rep_read _ _ _ _ _ q147 _ q157) :); have q159 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℝ Real.instAdd q135 q137) _ q158 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q37 _ (q135 + q137) _ (fun i => Db.rate ((q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).reader.table (q16
          (q24.run (q33.run i)))) (Catalog.Slot.key ((q13 (q24.run (q33.run i))).l.slot (q34 i))) + ((Nat.cast (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).s.M)⁻¹ + Shape.vol (Catalog.Tok.shape ((q13 (q24.run (q33.run i))).l.slot
          (q34 i))) / Nat.cast (q2 (q4.run (q6.run (q12.run (q24.run (q33.run i)))))).s.G)) q132 q159 :); have q161 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q160 :); have q163 := (fun (q162 : ShelfModel.Sample) => q0 _ _ _
          (q25 (q33.run q162)) (q34 q162) :); (Transfer.doneBase q33.stage _ (Transfer.finish _ _ q161 q163) :) :); (Transfer.discharge _ _ q36 _ _ q32 q165 :) :); (Transfer.dischargeProof _ _ _ hw _ q23 q166 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type Oracle.World) q167 :) :); (Transfer.discharge _ _ q15 _ _ q11 q169 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q170 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q172 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q174 :)
        exact Transfer.doneClose _ _ q176); clear x cell_le h i c f m k w hw; intro F capture x w hw i)
    obtain ⟨_,p,_,k⟩ := hw
    obtain ⟨_,t,e⟩ := k i
    replace e := Catalog.Slot.key.inj e; subst_vars
    let y := Bundle.single F.C.tokens (x.l.slot i)
    exact le_trans (le_of_eq ((Bundle.diff_tap y y).cost (v:=none)
      (F.reader.blanket w).toInvariant).symm) (p.abs_self _ t)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.v z.G
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Input.Gbig z
   let q6 := Tropic.Step.one q4
   have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q2 q5 q6) (@Iff.refl _) (And.left (@And.right _ _ (@Input.g_size z)))
   have q10 := fun (q8 : Tropic.Good q4 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
   let q12 := ieval (Reel.reader (Scan.one f)) w - ieval (Slot.reader (Tok.slot (tok x i))) w
   let q13 := max q12 0
   let q15 := Tok.size (tok x i)
   let q16 := Tropic.Op.inv q4 q5
   let q17 := Tropic.Op.sub q4 q13 (Tropic.Step.zero q4)
   let q18 : (Tropic.Basis q4) := { base := 25, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => q13) fun h => q15)) (Tropic.fork q4 5 (Tropic.fork q4 4
                                      (fun h => q16) fun h => q15 / q5) (Tropic.fork q4 6 (fun h => q17) (Tropic.fork q4 7 (fun h => q12) fun h => ieval (Slot.reader (Tok.slot (tok x i))) w)))) (Tropic.fork q4 12 (Tropic.fork q4 10
     (Tropic.fork q4 9 (fun h => ieval (Reel.reader (Scan.one f)) w) fun h => Tropic.Op.sub q4 q13 q12) (Tropic.fork q4 11 (fun h => Tropic.Step.zero q4) fun h => (Input.M z)⁻¹)) (Tropic.fork q4 14 (Tropic.fork q4 13 (fun h =>
     (Input.M z)⁻¹ + q15 / q5) fun h => ieval (Slot.reader (Tok.slot (tok x i))) w + ((Input.M z)⁻¹ + q15 / q5)) (Tropic.fork q4 15 (fun h => Tropic.Op.sub q4 (ieval (Reel.reader (Scan.one f)) w) (ieval (Slot.reader (Tok.slot
     (tok x i))) w + ((Input.M z)⁻¹ + q15 / q5))) (Tropic.fork q4 16 (fun h => Input.M z) fun h => Tropic.Op.sub q4 q5 (Input.M z))))) }
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q18 _ _ (@Tropic.spot_intro q4 q18 10 _ 25 rfl rfl) q12 _ (@Tropic.spot_intro q4 q18 7 q12 25 rfl rfl) q13 _ (Tropic.spot_intro q4 q18 2 q13 25 rfl rfl)
     (@Tropic.Op.subRow q4 q13 q12)) _ (@Tropic.Lin.rzNeg q4 q18 _ (@Tropic.Lin.radd q4 q18 q17 _ (Tropic.spot_intro q4 q18 6 q17 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q18 11 _ 25 rfl rfl) q13 _ (Tropic.spot_intro q4 q18 2 q13 25 rfl rfl)
     (@Tropic.Op.subRow q4 q13 _)))
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q18 _ (@Tropic.Lin.radd q4 q18 q12 _ (@Tropic.spot_intro q4 q18 7 q12 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q18 8 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q18 9 _ 25 rfl rfl)
     (@Tropic.Op.subRow q4 _ _))) _ q22
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q18 _ _ (@Tropic.spot_intro q4 q18 12 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q18 5 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q18 13 _ 25 rfl rfl) rfl) _
     (@Tropic.Lin.rzPlus q4 q18 _ (@Tropic.Lin.radd q4 q18 _ _ (@Tropic.spot_intro q4 q18 8 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q18 13 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q18 14 _ 25 rfl rfl) rfl) _ (@Tropic.Lin.radd q4 q18 _ _
     (@Tropic.spot_intro q4 q18 15 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q18 14 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q18 9 _ 25 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
   have q25 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q24)
   have q26 := Tropic.spot_intro q4 q18 11 (Tropic.Step.zero q4) 25 rfl rfl
   have q27 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
   have q28 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ q26 (Tropic.Step.of_zero _ _ false q27)
   let q31 := Tropic.Step.two q4
   have q32 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q4 q18 _ (@Tropic.Lin.radd q4 q18 q17 _ (Tropic.spot_intro q4 q18 6 q17 25 rfl rfl) _ _ q26 q13 _ (Tropic.spot_intro q4 q18 2 q13 25 rfl rfl) (@Tropic.Op.subRow q4 q13 _)))
   have q33 := Tropic.Lin.ofGood _ _ false q13 false _ _ q26 rfl
   have q45 := Tropic.spot_intro q4 q18 12 ((Input.M z)⁻¹) 25 rfl rfl
   have q47 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q18 0 q6 25 rfl rfl)
   have q48 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q2 _ q47) 2
   have q49 := Tropic.spot_intro q4 q18 16 (Input.M z) 25 rfl rfl
   have q51 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q5 (Input.M z))) (Tropic.Op.leSub q4 q5 (Input.M z)) (And.right (@And.right _ _ (@Input.g_size z)))
   have q52 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro q4 q18 17 _ 25 rfl rfl) q51
   have q56 := Iff.mpr (Tropic.Step.inv_good q4 q5 q16 rfl true false) (@And.left _ _ (@Input.g_size z))
   have q59 := fun (q55 : Tropic.Good q4 true true q5) => have q57 := (Iff.mpr (Tropic.Step.inv_good q4 q5 q16 rfl true true) q55 :); have q58 := (Iff.mp (Tropic.Step.inv_good q4 q5 q16 rfl false false)
     (Tropic.Step.sign_zero _ _ q56 q57) :); (Tropic.Step.cmp_z _ _ _ _ q7 q58 :)
   have q61 := fun (q50 : ¬Tropic.Promo q4 true q5 (Input.M z)) => have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q49 q50) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 17))) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q18 _ q5 _ (@Tropic.Lin.radd q4 q18 _ _ (@Tropic.spot_intro q4 q18 17 _ 25 rfl rfl) _ _ q49 q5 _ (Tropic.spot_intro q4 q18 1 q5 25 rfl rfl)
     (@Tropic.Op.subRow q4 q5 _))) _ q53 :); (Tropic.Lin.finish q4 q18 true q5 true (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.spot_intro q4 q18 1 q5 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                (Nat.pow 25 17)) (Tropic.Pack.spot (Nat.pow 25 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 17))))) q54 0 (@Tropic.checked q4 q18 _ 25 rfl rfl) q59 :)
   have q62 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q61)
   have q63 := Tropic.Step.cmp_link _ q31 _ _ q62 (Tropic.Step.cmp_z _ _ _ _ q7)
   have q64 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q49 _ _ q45 rfl q63)
   have q65 := Tropic.Mag.ofUnit _ _ q2 _ q64
   have q67 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q4 q18 1 q5 25 rfl rfl) _ _ q49 q62 (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q4 q2)
   have q72 := Tropic.spot_intro q4 q18 15 (Tropic.Op.sub q4 (ieval (Reel.reader (Scan.one f)) w) (ieval (Slot.reader (Tok.slot (tok x i))) w + ((Input.M z)⁻¹ + q15 / q5))) 25 rfl rfl
   have q73 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (ieval (Reel.reader (Scan.one f)) w) (ieval (Slot.reader (Tok.slot (tok x i))) w + ((Input.M z)⁻¹ + q15 / q5)))) (@Tropic.Op.leSub q4 _ _) this
   have q89 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q18 1 q5 25 rfl rfl) _ _ (Tropic.spot_intro q4 q18 4 q16 25 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q7)
   have q90 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q89)
   have q93 := Tropic.checked q4 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot
     (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 25 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))))))) 25 rfl rfl
   have q95 := fun (q1 : ¬AlmostLE q2 (ieval (Reel.reader (Scan.one f)) w) (ieval (Slot.reader (Tok.slot (tok x i))) w)) => have q14 := (fun (q11 : ¬Tropic.Cmp q4 q2 q6 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q11) :);
     have q19 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q6 25 rfl rfl) _ _ (Tropic.spot_intro q4 q18 2 q13 25 rfl rfl) (Classical.byContradiction q14) q10 (Tropic.Mag.rootMark q4 q2) :);
     have q36 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) q10 :); have q38 := (fun (q30 : ¬Tropic.Cmp q4 q31 q13 q17) => have q34 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q4 q18 6 q17 25 rfl rfl) q30 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 11)) q33 (Tropic.Pack.spot (Nat.pow 25 6)) q34 :); (Tropic.Lin.finish q4 q18 false q13 false (Tropic.Pack.spot
     (Nat.pow 25 2)) (Tropic.spot_intro q4 q18 2 q13 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q35) 0 (@Tropic.checked q4 q18 _ 25 rfl rfl) q36 :) :); have q41 := (fun
     (q29 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q13 q12)) => have q39 := (Tropic.Op.maxComp q4 q12 (Tropic.Step.zero q4) q29 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q36 q39 :) :);
     have q42 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q41) :); have q43 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q4 q18 10 _ 25 rfl rfl) q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 25 11)) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) q43 :); have q66 := (Tropic.Mag.plus _ _ _ _ q48 _ (Tropic.Mag.plus _ _ _ _ q19 _ q65) :); have q70 := (fun (q46 : Tropic.Cmp q4 q31 q17 (Input.M z)⁻¹) =>
     have q68 := (Tropic.Mag.plus _ _ _ _ q67 _ (@Tropic.Mag.plus q4 q18 q2 _ (@Tropic.Mag.weak q4 q18 q2 q31 q13 _ (Tropic.spot_intro q4 q18 2 q13 25 rfl rfl) q17 _ (Tropic.spot_intro q4 q18 6 q17 25 rfl rfl)
     (Classical.byContradiction q38) q36 (Tropic.Mag.twoMark q4 q2)) _ (@Tropic.Mag.weak q4 q18 q2 q31 q17 _ (Tropic.spot_intro q4 q18 6 q17 25 rfl rfl) _ _ q45 q46 (@Tropic.Step.cmp_link q4 q31 q13 q17 (Classical.byContradiction q38) q36)
     (Tropic.Mag.twoMark q4 q2))) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q6 25 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q5 25 rfl rfl) q7 q10 _ (Tropic.Mag.plus _ _ _ _ q66 _ q68)
     (@Tropic.checked q4 q18 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q69 :) :); have q80 := (fun (q77 : Tropic.Good q4 true true q17) => have q78 := (Tropic.Step.sign_zero _ q17 (Tropic.Op.maxY q4 q12 (Tropic.Step.zero q4)) q77 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q36 q78 :) :); have q82 := (fun (q21 : ¬Tropic.Promo q4 true q17 (q15 / q5)) => have q71 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q18 5
     (q15 / q5) 25 rfl rfl) q21 :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) q71 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q72 q73) :);
     have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q45 q70) _ q74 :); have q76 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q25 _ q44) _ q75 :); (Tropic.Lin.finish q4 q18 true q17 true (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.spot_intro q4 q18 6 q17 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6))
     (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15)))))) q76 0
     (@Tropic.checked q4 q18 _ 25 rfl rfl) q80 :) :); have q83 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q82) :); have q84 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q36 :); have q86 := (fun
     (q20 : Tropic.Good q4 false false q15) => have q85 := (Tropic.Step.prod_left q4 q15 q16 (q15 / q5) (Tropic.Op.divRow q4 q15 q5) q20 :); (Tropic.Step.cmp_link _ q31 _ _ q83 q84 q85 :) :); have q87 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q18 3 q15 25 rfl rfl) _ _ (Tropic.spot_intro q4 q18 0 q6 25 rfl rfl) (Tok.Active.size (Ready.active h i)) q86 (Tropic.Mag.rootMark q4 q2) :); have q88 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q2 _
     (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q6 25 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q19 _ q87) :); have q91 := (Tropic.Mag.plus _ _ _ _ q90 _ (@Tropic.Mag.ofUnit q4 q18 q2 _ (@Tropic.Mag.ofMul q4 q18 q15 _
     (Tropic.spot_intro q4 q18 3 q15 25 rfl rfl) q16 _ (Tropic.spot_intro q4 q18 4 q16 25 rfl rfl) _ _ (Tropic.spot_intro q4 q18 5 (q15 / q5) 25 rfl rfl) (Tropic.Op.divRow q4 q15 q5) (@Tropic.Step.cmp_link q4 q31 q17 _ q83 q84))) :);
     have q92 := (Tropic.Mag.plus _ _ _ _ q91 _ (@Tropic.Mag.plus q4 q18 q2 _ (@Tropic.Mag.weak q4 q18 q2 q31 q13 _ (Tropic.spot_intro q4 q18 2 q13 25 rfl rfl) q17 _ (Tropic.spot_intro q4 q18 6 q17 25 rfl rfl)
     (Classical.byContradiction q38) q36 (Tropic.Mag.twoMark q4 q2)) _ (@Tropic.Mag.weak q4 q18 q2 q31 q17 _ (Tropic.spot_intro q4 q18 6 q17 25 rfl rfl) _ _ (Tropic.spot_intro q4 q18 5 (q15 / q5) 25 rfl rfl) q83 q84
     (Tropic.Mag.twoMark q4 q2))) :); have q94 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q6 25 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q5 25 rfl rfl) q7 q10 _ (Tropic.Mag.plus _ _ _ _ q88 _ q92) q93 :);
     (Tropic.Mag.finish _ _ q94 :)
   exact Classical.byContradiction q95)

/-- Plain voice works: entropy subadditivity, singleton absorption. -/
theorem Ready.clear (h : x.Ready) : x.Clear (plain a) := by
  have := h.small
  let c := Stage.Sound.prod h h
  refine ⟨h,fun ω => (Scan.many_le ω _ x.cells c ?_).trans ?_⟩
  · (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) {x : Bundle (Catalog.tokens capture.C) capture_1} (a b : (Ctx.prod (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx x) (Bundle.ctx x)).Ω (α := Catalog.Sym
       (Catalog.tokens capture.C))), (∀ (i : (Bundle.ctx x).toSlotList (α := Catalog.Sym (Catalog.tokens capture.C)).I), Eq (α := Shot.Dest (X := (Ctx.prod (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx x) (Bundle.ctx x)).Ω
       (α := Catalog.Sym (Catalog.tokens capture.C))) ((fun (i : (Bundle.ctx x).toSlotList (α := Catalog.Sym (Catalog.tokens capture.C)).I) =>
       ({ Dest := capture.g.Rep → Shape.Sig (g := capture.g) ((fun (i : x.l.I) => Catalog.shape (Catalog.tokens capture.C) (x.l.slot i)) i), fn := fun (u : (Ctx.prod (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx x)
            (Bundle.ctx x)).Ω (α := Catalog.Sym (Catalog.tokens capture.C))) (j : capture.g.Rep) => DFunLike.coe (β := fun (x_1 : capture_1.Sig) => (SlotList.bundle (Catalog.tokens capture.C) x.l).Sig) x.coords (u.1 j - u.2 j) i } : Shot
       ((Ctx.prod (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx x) (Bundle.ctx x)).Ω (α := Catalog.Sym (Catalog.tokens capture.C))))) i)) (Shot.fn ((fun (i : (Bundle.ctx x).toSlotList (α := Catalog.Sym
       (Catalog.tokens capture.C)).I) => ({ Dest := capture.g.Rep → Shape.Sig (g := capture.g) ((fun (i : x.l.I) => Catalog.shape (Catalog.tokens capture.C) (x.l.slot i)) i), fn := fun (u : (Ctx.prod (α := Catalog.Sym
                                              (Catalog.tokens capture.C)) (Bundle.ctx x) (Bundle.ctx x)).Ω (α := Catalog.Sym (Catalog.tokens capture.C))) (j : capture.g.Rep) => DFunLike.coe (β := fun (x_1 : capture_1.Sig) =>
                                              (SlotList.bundle (Catalog.tokens capture.C) x.l).Sig) x.coords (u.1 j - u.2 j) i } : Shot ((Ctx.prod (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx x) (Bundle.ctx x)).Ω
       (α := Catalog.Sym (Catalog.tokens capture.C))))) i) a) (Shot.fn ((fun (i : (Bundle.ctx x).toSlotList (α := Catalog.Sym (Catalog.tokens capture.C)).I) =>
       ({ Dest := capture.g.Rep → Shape.Sig (g := capture.g) ((fun (i : x.l.I) => Catalog.shape (Catalog.tokens capture.C) (x.l.slot i)) i), fn := fun (u : (Ctx.prod (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx x)
            (Bundle.ctx x)).Ω (α := Catalog.Sym (Catalog.tokens capture.C))) (j : capture.g.Rep) => DFunLike.coe (β := fun (x_1 : capture_1.Sig) => (SlotList.bundle (Catalog.tokens capture.C) x.l).Sig) x.coords (u.1 j - u.2 j) i } : Shot
       ((Ctx.prod (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx x) (Bundle.ctx x)).Ω (α := Catalog.Sym (Catalog.tokens capture.C))))) i) b)) → Eq (α := Shot.Dest (X := (Ctx.prod (α := Catalog.Sym (Catalog.tokens capture.C))
       (Bundle.ctx x) (Bundle.ctx x)).Ω (α := Catalog.Sym (Catalog.tokens capture.C))) { Dest := (Voice.std capture_1).Band, fn := fun (u : (Ctx.prod (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx x) (Bundle.ctx x)).Ω
                                                                                           (α := Catalog.Sym (Catalog.tokens capture.C))) => (Voice.std capture_1).code u.1 - (Voice.std capture_1).code u.2 })
       (Shot.fn { Dest := (Voice.std capture_1).Band, fn := fun (u : (Ctx.prod (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx x) (Bundle.ctx x)).Ω (α := Catalog.Sym (Catalog.tokens capture.C))) =>
                    (Voice.std capture_1).code u.1 - (Voice.std capture_1).code u.2 } a) (Shot.fn { Dest := (Voice.std capture_1).Band, fn := fun (u : (Ctx.prod (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx x) (Bundle.ctx x)).Ω
                                                                                                      (α := Catalog.Sym (Catalog.tokens capture.C))) => (Voice.std capture_1).code u.1 - (Voice.std capture_1).code u.2 } b) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q14 := stage x
        let q19 := Stage.prod q14 q14
        let q44 := scans q19
        let q47 := NSA.Arr (Stage.idx q14) q44
        have q54 := fun (q22 : ShelfModel.Stage) => have q52 := (fun (q23 : ShelfModel.Sample → Frame) (q24 : Rep q22 z.f q23) => have q50 := (fun (q25 : Reidx q22) (q26 : (i : ShelfModel.Sample) → Shape (q23 (q25.run i)).g)
          (q27 : Rep q25.stage a.val q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q23 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q24 q25) :);
          have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q26 q28 q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q29 :); have q49 := (fun
          (q31 : Reidx q25.stage) (q32 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q23 (q25.run (q31.run i))).C) (q26 (q31.run i))) (q33 : Rep q31.stage x q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q23 (q25.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q24 q25) q31) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _
          (fun i => q26 (q31.run i)) q34 (@Rep.reidx _ _ _ a.val q26 q27 q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ q32 q35 q33 :);
          have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ q36 :); have q38 := (@Transfer.Prog.models_push q31.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q14 (fun i => ⟨PUnit.unit, q23 (q25.run (q31.run i))⟩) (fun i => Bundle.ctx (q32 i)) q34 q37 :); have q39 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.2.I) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Stage.idx q14) _ (fun i => (Bundle.ctx (q32 i)).I) (@Transfer.Prog.models_empty q31.stage) q39 :);
          have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.prod._proof_1 z q14 q14) _ (@Transfer.Prog.models_push _ _ _ _ _ q14 _ _ q38 q37) :); have q42 := (@Transfer.Prog.models_push q31.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx
          (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q19 (fun i => ⟨PUnit.unit, q23 (q25.run (q31.run i))⟩) (fun i => Ctx.prod (Bundle.ctx
          (q32 i)) (Bundle.ctx (q32 i))) q34 q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q42 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q44 _ (fun i => Shot
          (Ctx.prod (Bundle.ctx (q32 i)) (Bundle.ctx (q32 i))).Ω) q40 q43 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q45 :); have q48 := (@Transfer.Prog.fits q31.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => (Bundle.ctx ρ.2).I → Shot (Ctx.prod (Bundle.ctx ρ.2) (Bundle.ctx ρ.2)).Ω) (fun ρ i =>
          { Dest := ρ.1.1.2.g.Rep → ((Catalog.tokens ρ.1.1.2.C).shape (ρ.2.l.slot i)).Sig, fn := fun u j => DFunLike.coe ρ.2.coords (u.1 j - u.2 j) i }) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) q47
          (fun i => ⟨⟨⟨PUnit.unit, q23 (q25.run (q31.run i))⟩, q26 (q31.run i)⟩, q32 i⟩) q36 q46 :); (Transfer.doneBase q31.stage _ q48 :) :); (Transfer.discharge _ _ (batches a) _ _ q30 q49 :) :); (Transfer.discharge _ _
          (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q22 _ _ _ _ (@Transfer.Prog.models_push q22 (PUnit.{1}) _ _ _ z.f _ q23 (@Transfer.Prog.models_empty q22) q24)) q50 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 2) Frame) q52 :)
        have q91 := fun (q57 : ShelfModel.Stage) => have q89 := (fun (q58 : ShelfModel.Sample → Frame) (q59 : Rep q57 z.f q58) => have q87 := (fun (q60 : Reidx q57) (q61 : (i : ShelfModel.Sample) → Shape (q58 (q60.run i)).g)
          (q62 : Rep q60.stage a.val q61) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q58 (q60.run i)) (@Transfer.Prog.models_empty q60.stage) (Rep.reidx q59 q60) :);
          have q64 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q61 q63 q62 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q64 :); have q85 := (fun (q66 : Reidx q60.stage)
          (q67 : (i : ShelfModel.Sample) → Voice (q61 (q66.run i))) (q68 : Rep q66.stage (plain a) q67) => have q69 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q58 (q60.run (q66.run i)))
          (@Transfer.Prog.models_empty q66.stage) (Rep.reidx (Rep.reidx q59 q60) q66) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q61 (q66.run i)) q69
          (@Rep.reidx _ _ _ a.val q61 q62 q66) :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q70 :); have q84 := (fun (q72 : Reidx q66.stage) (q73 : (i : ShelfModel.Sample) → Bundle
          (Catalog.tokens (q58 (q60.run (q66.run (q72.run i)))).C) (q61 (q66.run (q72.run i)))) (q74 : Rep q72.stage x q73) => have q75 := (Rep.reidx (Rep.reidx (Rep.reidx q59 q60) q66) q72 :); have q76 := (Transfer.Prog.models_push _
          (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q58 (q60.run (q66.run (q72.run i)))) (@Transfer.Prog.models_empty q72.stage) q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _
          (fun i => q61 (q66.run (q72.run i))) q76 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q61 q62 q66) q72) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2)
          (batches a) _ x _ q73 q77 q74 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Input.Voices z a) _ (plain a) _ (fun i => q67 (q72.run i)) q78 (Rep.reidx q68 q72) :);
          have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.prod._proof_1 z q14 q14) _ (@Transfer.Prog.models_push _ _ _ _ _ q14 _ _ (@Transfer.Prog.models_push _ _ _ _ _ q14 _ _ q76 (@Transfer.Prog.rep_read _ _ _ _ _ _
          (@stage._proof_1 z a x) _ q78)) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@stage._proof_1 z a x) _ q78)) :); have q81 := (@Transfer.Prog.models_push q72.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q19 (fun i => ⟨PUnit.unit, q58 (q60.run (q66.run (q72.run i)))⟩) (fun i => Ctx.prod (Bundle.ctx (q73 i))
          (Bundle.ctx (q73 i))) q76 q80 :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q81 :); have q83 := (@Transfer.Prog.fits q72.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) × Voice ρ.1.2) (fun ρ => Shot (Ctx.prod (Bundle.ctx ρ.1.2) (Bundle.ctx ρ.1.2)).Ω) (fun ρ => { Dest := ρ.2.Band, fn := fun u => ρ.2.code u.1 - ρ.2.code u.2 }) (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Voice ρ.1.2) (Input.Voices z a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x)
          (plain a)) q44 (fun i => ⟨⟨⟨⟨PUnit.unit, q58 (q60.run (q66.run (q72.run i)))⟩, q61 (q66.run (q72.run i))⟩, q73 i⟩, q67 (q72.run i)⟩) q79 q82 :); (Transfer.doneBase q72.stage _ q83 :) :); (Transfer.discharge _ _
          (batches a) _ _ q71 q84 :) :); (Transfer.discharge _ _ (Input.Voices z a) _ _ q65 q85 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q57 _ _ _ _ (@Transfer.Prog.models_push q57
          (PUnit.{1}) _ _ _ z.f _ q58 (@Transfer.Prog.models_empty q57) q59)) q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q57 (Type 2) Frame) q89 :)
        have q106 := fun (q92 : ShelfModel.Stage) => have q104 := (fun (q93 : ShelfModel.Sample → Frame) (q94 : Rep q92 z.f q93) => have q102 := (fun (q95 : Reidx q92) (q96 : (i : ShelfModel.Sample) → Shape (q93 (q95.run i)).g)
          (q97 : Rep q95.stage a.val q96) => have q98 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q93 (q95.run i)) (@Transfer.Prog.models_empty q95.stage) (Rep.reidx q94 q95) :);
          have q99 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q96 q98 q97 :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q99 :); have q101 := (@Transfer.Prog.fits q95.stage
          ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) (fun ρ => Voice.std ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) a.val) (Input.Voices z a) (fun i => ⟨⟨PUnit.unit, q93 (q95.run i)⟩, q96 i⟩) q99 q100 :); (Transfer.doneBase q95.stage _ q101 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _
          (@Transfer.Prog.rep_readType q92 _ _ _ _ (@Transfer.Prog.models_push q92 (PUnit.{1}) _ _ _ z.f _ q93 (@Transfer.Prog.models_empty q92) q94)) q102 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 (Type 2) Frame) q104 :)
        have q123 := fun (q1 : ShelfModel.Stage) => have q121 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q119 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
          (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
          have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :); have q118 := (fun
          (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _
          (@Transfer.Prog.models_push _ _ _ _ _ x _ q11 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q13 (@Rep.reidx _ _ _ a.val q5 q6 q10)) q12) :); have q16 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Frame) (fun ρ =>
          Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q14 (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run i))⟩) (fun i => Bundle.ctx
          (q11 i)) q13 q15 :); have q17 := (@Transfer.Prog.models_push q10.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q14) q14 (fun i =>
          ⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, Bundle.ctx (q11 i)⟩) (fun i => Bundle.ctx (q11 i)) q16 q15 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.prod._proof_1 z q14 q14) _ q17 :);
          have q20 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q19
          (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run i))⟩) (fun i => Ctx.prod (Bundle.ctx (q11 i)) (Bundle.ctx (q11 i))) q13 q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Stage.idx q14) _
          (fun i => (Bundle.ctx (q11 i)).I) q20 (@Transfer.Prog.rep_readType _ _ _ _ _ q16) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ q11
          (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q13 (@Rep.reidx _ _ _ a.val q5 q6 q10)) q12) :); have q56 := (@Transfer.Prog.models_push q10.stage ((_ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) × Type) (fun ρ => ρ.2 → Shot ρ.1.2.Ω) q47 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q19) (Stage.idx q14)) (cells x) (fun i =>
          ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, Ctx.prod (Bundle.ctx (q11 i)) (Bundle.ctx (q11 i))⟩, (Bundle.ctx (q11 i)).I⟩) (fun i i_1 =>
          { Dest := (q2 (q4.run (q10.run i))).g.Rep → ((Catalog.tokens (q2 (q4.run (q10.run i))).C).shape ((q11 i).l.slot i_1)).Sig, fn := fun u j => DFunLike.coe (q11 i).coords (u.1 j - u.2 j) i_1 }) q21 q55 :);
          have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q106) _ (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q13 (@Rep.reidx _ _ _ a.val q5 q6 q10)) :); have q108 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run i)) q13 (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2)
          (batches a) _ x _ q11 q108 q12 :); have q110 := (@Transfer.Prog.models_push q10.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Voice ρ.1.2) (Input.Voices z a)
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) (plain a) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, q5 (q10.run i)⟩, q11 i⟩) (fun i => Voice.std (q5
          (q10.run i))) q109 q107 :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q91) _ q110 :); have q112 := (@Transfer.Prog.models_push q10.stage ((ρ : (_ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) × Type) × (ρ.2 → Shot ρ.1.2.Ω)) (fun ρ => Shot ρ.1.1.2.Ω) q44 (Transfer.Prog.push ((_ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Type) (fun ρ => ρ.2 → Shot ρ.1.2.Ω) q47
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q19) (Stage.idx q14)) (cells x)) (duet x (plain a)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run
          (q10.run i))⟩, Ctx.prod (Bundle.ctx (q11 i)) (Bundle.ctx (q11 i))⟩, (Bundle.ctx (q11 i)).I⟩, fun i_1 =>
          { Dest := (q2 (q4.run (q10.run i))).g.Rep → ((Catalog.tokens (q2 (q4.run (q10.run i))).C).shape ((q11 i).l.slot i_1)).Sig, fn := fun u j => DFunLike.coe (q11 i).coords (u.1 j - u.2 j) i_1 }⟩) (fun i =>
          { Dest := (Voice.std (q5 (q10.run i))).Band, fn := fun u => (Voice.std (q5 (q10.run i))).code u.1 - (Voice.std (q5 (q10.run i))).code u.2 }) q56 q111 :); have q113 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ∀ (a b : ρ.1.1.1.2.Ω), (∀ (i : ρ.1.1.2), (ρ.1.2 i).fn a = (ρ.1.2 i).fn b) → ρ.2.fn a = ρ.2.fn b) _ _ q112 :); have q116 := (fun (q114 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run q114))) (q5 (q10.run q114)) (q11 q114) :);
          (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q113 q116) :) :); (Transfer.discharge _ _ (batches a) _ _ q9 q118 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q119 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q121 :)
        exact Transfer.doneClose _ _ q123); clear x clear h this c; intro capture capture x)
    intro s t k
    exact funext fun j => x.coords.injective (funext fun i => congrFun (k i) j)
  · rw [rate,Stage.rate,(h.sum_reads ω).score_eq]
    refine Scale.sum_mono ?_ ?_ (cell_le h ω)
    · change Legal fun i => Scan.hs ω (x.cells i) c; exact fun I => plot_fun fun J r x_1 a_1 => Plot.app (Plot.app (Plot.app (Scan.legal_h ω J) (legal_auto (Stage.prod (stage x) (stage x)) J)) (Plot.app (legal_ieval_const
        (cells x) J) ‹Plot x_1›)) (plot_proof fun i => c)
    · (suffices p4h : ∀ (I : Probe) (x_1 : Obj.El ↑I → Obj.El (Stage.idx (stage x))), Plot x_1 → Plot fun i => Slot.rate ω (Stage.atSlot (stage x) (x_1 i)) from fun I => plot_fun fun J r x_1 a_1 => p4h J x_1 ‹Plot x_1›; refine fun P i hi =>
         (?_ : Plot fun i_1 => Slot.rate ω (Stage.atSlot (stage x) (i i_1))))
      exact plot_reads (r := fun p => (x.stage.atSlot (i p)).reader) (by exact Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Frame) × Catalog.Slot (Catalog.tokens ρ.2.C)) (fun ρ => Oracle.World → ℝ) (fun ρ w => Db.rate
                                                                           (ρ.1.2.reader.table w) ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Catalog.Slot (Catalog.tokens ρ.2.C)) (legal_auto
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) P) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × ρ.2.I) (fun ρ => Catalog.Slot
        (Catalog.tokens ρ.1.1.2.C)) (fun ρ => ρ.1.2.slot ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => ρ.2.I) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
        (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) (stage x)) P) hi))))
        fun p => (h.awake _).reads ω

theorem Ready.sings (h : x.Ready) : x.Sings (plain a) := h.clear.sings
