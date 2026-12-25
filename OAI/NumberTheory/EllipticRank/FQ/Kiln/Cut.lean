-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Pick

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

namespace Batch
variable (x : Batch (prod a b))

def low : Stamp a := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C) (Shape.prod (delta% (delta% ρ.1).2)
  (delta% ρ.2))) (fun ρ => Coin (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Pick.k (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C) (Shape.prod (delta% (delta% ρ.1).2) (delta% ρ.2))) (batches (prod a b))
  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (delta% b.1)) x) (stamps a) (by
                         (set_option backward.isDefEq.respectTransparency false in
                          have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q29 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
                            (q6 : Rep q4.stage a.val q5) => have q27 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q7.run i))).g) (q9 : Rep q7.stage b.val q8) => have q10 := (Transfer.Prog.models_push _
                            (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
                            (Input.shapes z) _ a.val _ (fun i => q5 (q7.run i)) q10 (@Rep.reidx _ _ _ a.val q5 q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes z) _ b.val _ q8 q11 q9 :);
                            have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ ((prod a b).val) _ (fun i =>
                            Shape.prod (q5 (q7.run i)) (q8 i)) q10 q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q14 :); have q25 := (fun (q16 : Reidx q7.stage)
                            (q17 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q7.run (q16.run i)))).C) (Shape.prod (q5 (q7.run (q16.run i))) (q8 (q16.run i)))) (q18 : Rep q16.stage x q17) =>
                            have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx
                            (Rep.reidx q3 q4) q7) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q7.run (q16.run i))) q19 (@Rep.reidx _ _ _ a.val _
                            (@Rep.reidx _ _ _ a.val q5 q6 q7) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes z) _ b.val _ (fun i => q8 (q16.run i)) q20 (Rep.reidx q9 q16) :);
                            have q22 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) (batches (prod a b)) _ x _ q17 q21 q18 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ =>
                            Coin ρ.1.2 ρ.2) _ _ q20 :); have q24 := (@Transfer.Prog.fits q16.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2))
                            (fun ρ => Coin ρ.1.1.1.2 ρ.1.1.2) (fun ρ => Pick.k ρ.1.1.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C)
                            (Shape.prod ρ.1.2 ρ.2)) (batches (prod a b)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
                            Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) b.val) x) (stamps a) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q16.run i)))⟩, q5
                            (q7.run (q16.run i))⟩, q8 (q16.run i)⟩, q17 i⟩) q22 q23 :); (Transfer.doneBase q16.stage _ q24 :) :); (Transfer.discharge _ _ (batches (prod a b)) _ _ q15 q25 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _
                            (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q27 :) :); (Transfer.discharge _ _
                            (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q29 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q31 :)
                          exact Transfer.doneClose _ _ q33))
def high : Stamp b := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C) (Shape.prod (delta% (delta% ρ.1).2)
  (delta% ρ.2))) (fun ρ => Coin (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2)) (fun ρ => Pick.i (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C) (Shape.prod (delta% (delta% ρ.1).2) (delta% ρ.2))) (batches (prod a b))
  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (delta% b.1)) x) (stamps b) (by
                          (set_option backward.isDefEq.respectTransparency false in
                           have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q30 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
                             (q6 : Rep q4.stage a.val q5) => have q28 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q7.run i))).g) (q9 : Rep q7.stage b.val q8) => have q10 := (Transfer.Prog.models_push _
                             (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                             Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q7.run i)) q10 (@Rep.reidx _ _ _ a.val q5 q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g)
                             (Input.shapes z) _ b.val _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
                             (Input.shapes z) _ ((prod a b).val) _ (fun i => Shape.prod (q5 (q7.run i)) (q8 i)) q10 q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q14 :);
                             have q26 := (fun (q16 : Reidx q7.stage) (q17 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q7.run (q16.run i)))).C) (Shape.prod (q5 (q7.run (q16.run i))) (q8 (q16.run i))))
                             (q18 : Rep q16.stage x q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx
                             (Rep.reidx (Rep.reidx q3 q4) q7) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q7.run (q16.run i))) q19 (@Rep.reidx _ _ _ a.val _
                             (@Rep.reidx _ _ _ a.val q5 q6 q7) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes z) _ b.val _ (fun i => q8 (q16.run i)) q20 (Rep.reidx q9 q16) :);
                             have q22 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) (batches (prod a b)) _ x _ q17 q21 q18 :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
                             Shape ρ.2.g) (Input.shapes z) _ b.val _ (fun i => q8 (q16.run i)) q19 (Rep.reidx q9 q16) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ q23 :);
                             have q25 := (@Transfer.Prog.fits q16.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) (fun ρ => Coin ρ.1.1.1.2 ρ.1.2)
                             (fun ρ => Pick.i ρ.1.1.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) (batches (prod a b))
                             (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z)
                             (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) b.val) x) (stamps b) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q16.run i)))⟩, q5 (q7.run (q16.run i))⟩, q8
                             (q16.run i)⟩, q17 i⟩) q22 q24 :); (Transfer.doneBase q16.stage _ q25 :) :); (Transfer.discharge _ _ (batches (prod a b)) _ _ q15 q26 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _
                             (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q28 :) :); (Transfer.discharge _ _
                             (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q30 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q32 :)
                           exact Transfer.doneClose _ _ q34))

@[simp] theorem depth_low : x.low.depth = x.depth + 1 := by
  (suffices q0 : ∀ (F : Frame) (capture capture_1 : Shape F.g) (x : Bundle (Catalog.tokens F.C) (Shape.prod capture capture_1)), dmax F (Coin.batch (Pick.k F x)).l = dmax F x.l + 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q9 := Input.shapes z
      let q24 := batches (prod a b)
      have q57 := fun (q25 : ShelfModel.Stage) => have q55 := (fun (q26 : ShelfModel.Sample → Frame) (q27 : Rep q25 z.f q26) => have q53 := (fun (q28 : Reidx q25) (q29 : (i : ShelfModel.Sample) → Shape (q26 (q28.run i)).g)
        (q30 : Rep q28.stage a.val q29) => have q51 := (fun (q31 : Reidx q28.stage) (q32 : (i : ShelfModel.Sample) → Shape (q26 (q28.run (q31.run i))).g) (q33 : Rep q31.stage b.val q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) (fixed Frame) _ z.f _ (fun i => q26 (q28.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q27 q28) q31) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i =>
        q29 (q31.run i)) q34 (@Rep.reidx _ q9 _ a.val q29 q30 q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q9 _ b.val _ q32 q35 q33 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
        (Input.pairShape._proof_1 z a.val b.val) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ ((prod a b).val) _ (fun i => Shape.prod (q29 (q31.run i)) (q32 i)) q34 q37 :);
        have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q38 :); have q50 := (fun (q40 : Reidx q31.stage) (q41 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q26 (q28.run (q31.run
        (q40.run i)))).C) (Shape.prod (q29 (q31.run (q40.run i))) (q32 (q40.run i)))) (q42 : Rep q40.stage x q41) => have q43 := (Rep.reidx (Rep.reidx (Rep.reidx q27 q28) q31) q40 :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) (fixed Frame) _ z.f _ (fun i => q26 (q28.run (q31.run (q40.run i)))) (@Transfer.Prog.models_empty q40.stage) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q29 (q31.run
        (q40.run i))) q44 (@Rep.reidx _ q9 _ a.val _ (@Rep.reidx _ q9 _ a.val q29 q30 q31) q40) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q9 _ b.val _ (fun i => q32 (q40.run i)) q45 (Rep.reidx q33 q40) :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q24 _ x _ q41 q46 q42 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ q45 :);
        have q49 := (@Transfer.Prog.fits q40.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) (fun ρ => Coin ρ.1.1.1.2 ρ.1.1.2) (fun ρ =>
        Pick.k ρ.1.1.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q24 (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q9 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
        (fixed Frame) Transfer.Prog.empty z.f) a.val) b.val) x) (stamps a) (fun i => ⟨⟨⟨⟨PUnit.unit, q26 (q28.run (q31.run (q40.run i)))⟩, q29 (q31.run (q40.run i))⟩, q32 (q40.run i)⟩, q41 i⟩) q47 q48 :);
        (Transfer.doneBase q40.stage _ q49 :) :); (Transfer.discharge _ _ q24 _ _ q39 q50 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q25 _ _ z.f q26 q27 q28))) q51 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType q25 _ _ _ _ (@Transfer.Prog.models_push q25 (PUnit.{1}) _ _ _ z.f _ q26
        (@Transfer.Prog.models_empty q25) q27)) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 (Type 2) Frame) q55 :)
      have q88 := fun (q1 : ShelfModel.Stage) => have q86 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q84 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q82 := (fun
        (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q6.run i))).g) (q8 : Rep q6.stage a.val q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
        (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q10 :); have q81 := (fun (q12 : Reidx q6.stage)
        (q13 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q6.run (q12.run i)))).g) (q14 : Rep q12.stage b.val q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run
        (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q7 (q12.run i)) q15
        (@Rep.reidx _ q9 _ a.val q7 q8 q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q9 _ b.val _ q13 q16 q14 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q17 :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ ((prod a b).val) _ (fun i => Shape.prod (q7 (q12.run i)) (q13 i)) q15 q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q19 :); have q80 := (fun (q21 : Reidx q12.stage) (q22 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q21.run i))))).C) (Shape.prod (q7 (q12.run (q21.run i))) (q13
        (q21.run i)))) (q23 : Rep q21.stage x q22) => have q58 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q12) q21 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
        (q6.run (q12.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q58 :); have q60 := (Rep.reidx (@Rep.reidx _ q9 _ a.val q7 q8 q12) q21 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _
        (fun i => q7 (q12.run (q21.run i))) q59 q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q9 _ b.val _ (fun i => q13 (q21.run i)) q61 (Rep.reidx q14 q21) :); have q63 := (Transfer.Prog.models_push _ (fun ρ =>
        Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q24 _ x _ q22 q62 q23 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q63 :); have q65 := (@Transfer.Prog.models_push q21.stage
        ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (stamps a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
        (fixed Frame) Transfer.Prog.empty z.f) a.val) (low x) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q21.run i))))⟩, q7 (q12.run (q21.run i))⟩) (fun i => Pick.k (q2 (q4.run (q6.run (q12.run (q21.run i))))) (q22 i)) q61 q64 :);
        have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stamp.batch._proof_1 z a (low x)) _ q65 :); have q67 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) (Stamp.batch (low x))
        (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q21.run i))))⟩, q7 (q12.run (q21.run i))⟩) (fun i => Coin.batch (Pick.k (q2 (q4.run (q6.run (q12.run (q21.run i))))) (q22 i))) q61 q66 :);
        have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@depth._proof_1 z a (Stamp.batch (low x))) _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ ((prod a b).val) _ (fun i => Shape.prod (q7 (q12.run
        (q21.run i))) (q13 (q21.run i))) q59 (@Transfer.Prog.rep_read _ _ _ _ _ q9 (Input.pairShape._proof_1 z a.val b.val) _ (@Transfer.Prog.models_push _ _ _ q9 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q9 _ _ _ _ q59 q60)
        (Rep.reidx q14 q21))) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q24 _ x _ q22 q69 q23 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@depth._proof_1 z (prod a b) x) _ q70 :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (depth x) _ (fun i => dmax (q2 (q4.run (q6.run (q12.run (q21.run i))))) (q22 i).l) (@Transfer.Prog.models_empty q21.stage) q71 :);
        have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q72 (@Transfer.tr_std q21.stage ℝ 1) :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (depth x) 1) _ q73 :);
        have q75 := (Transfer.tr_eq _ _ (Stamp.depth (low x)) _ _ _ q68 q74 :); have q78 := (fun (q76 : ShelfModel.Sample) => q0 (q2 (q4.run (q6.run (q12.run (q21.run q76))))) (q7 (q12.run (q21.run q76))) (q13 (q21.run q76)) (q22 q76) :);
        (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q75 q78) :) :); (Transfer.discharge _ _ q24 _ _ q20 q80 :) :); (Transfer.discharge _ _ q9 _ _ q11 q81 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q82 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q84 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q86 :)
      exact Transfer.doneClose _ _ q88); clear x depth_low; intro F capture capture x); rw [Coin.depth]; exact Pick.depth F x

@[simp] theorem depth_high : x.high.depth = x.depth + 1 := by
  (suffices q0 : ∀ (F : Frame) (capture capture_1 : Shape F.g) (x : Bundle (Catalog.tokens F.C) (Shape.prod capture_1 capture)), dmax F (Coin.batch (Pick.i F x)).l = dmax F x.l + 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q9 := Input.shapes z
      let q24 := batches (prod a b)
      have q58 := fun (q25 : ShelfModel.Stage) => have q56 := (fun (q26 : ShelfModel.Sample → Frame) (q27 : Rep q25 z.f q26) => have q54 := (fun (q28 : Reidx q25) (q29 : (i : ShelfModel.Sample) → Shape (q26 (q28.run i)).g)
        (q30 : Rep q28.stage a.val q29) => have q52 := (fun (q31 : Reidx q28.stage) (q32 : (i : ShelfModel.Sample) → Shape (q26 (q28.run (q31.run i))).g) (q33 : Rep q31.stage b.val q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) (fixed Frame) _ z.f _ (fun i => q26 (q28.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q27 q28) q31) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i =>
        q29 (q31.run i)) q34 (@Rep.reidx _ q9 _ a.val q29 q30 q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q9 _ b.val _ q32 q35 q33 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
        (Input.pairShape._proof_1 z a.val b.val) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ ((prod a b).val) _ (fun i => Shape.prod (q29 (q31.run i)) (q32 i)) q34 q37 :);
        have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q38 :); have q51 := (fun (q40 : Reidx q31.stage) (q41 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q26 (q28.run (q31.run
        (q40.run i)))).C) (Shape.prod (q29 (q31.run (q40.run i))) (q32 (q40.run i)))) (q42 : Rep q40.stage x q41) => have q43 := (Rep.reidx (Rep.reidx (Rep.reidx q27 q28) q31) q40 :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) (fixed Frame) _ z.f _ (fun i => q26 (q28.run (q31.run (q40.run i)))) (@Transfer.Prog.models_empty q40.stage) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q29 (q31.run
        (q40.run i))) q44 (@Rep.reidx _ q9 _ a.val _ (@Rep.reidx _ q9 _ a.val q29 q30 q31) q40) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q9 _ b.val _ (fun i => q32 (q40.run i)) q45 (Rep.reidx q33 q40) :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q24 _ x _ q41 q46 q42 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ b.val _ (fun i => q32
        (q40.run i)) q44 (Rep.reidx q33 q40) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ q48 :); have q50 := (@Transfer.Prog.fits q40.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) (fun ρ => Coin ρ.1.1.1.2 ρ.1.2) (fun ρ => Pick.i ρ.1.1.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q24 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
        Shape ρ.1.2.g) q9 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) b.val) x) (stamps b) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q26 (q28.run (q31.run (q40.run i)))⟩, q29 (q31.run (q40.run i))⟩, q32 (q40.run i)⟩, q41 i⟩) q47 q49 :); (Transfer.doneBase q40.stage _ q50 :) :); (Transfer.discharge _ _ q24 _ _ q39 q51 :) :);
        (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q25 _ _ z.f q26 q27 q28))) q52 :) :);
        (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType q25 _ _ _ _ (@Transfer.Prog.models_push q25 (PUnit.{1}) _ _ _ z.f _ q26 (@Transfer.Prog.models_empty q25) q27)) q54 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 (Type 2) Frame) q56 :)
      have q89 := fun (q1 : ShelfModel.Stage) => have q87 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q85 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q83 := (fun
        (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q6.run i))).g) (q8 : Rep q6.stage b.val q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
        (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q10 :); have q82 := (fun (q12 : Reidx q6.stage)
        (q13 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q6.run (q12.run i)))).g) (q14 : Rep q12.stage a.val q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run
        (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ q13 q15 q14 :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q9 _ b.val _ (fun i => q7 (q12.run i)) q16 (Rep.reidx q8 q12) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q17 :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ ((prod a b).val) _ (fun i => Shape.prod (q13 i) (q7 (q12.run i))) q15 q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q19 :); have q81 := (fun (q21 : Reidx q12.stage) (q22 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q21.run i))))).C) (Shape.prod (q13 (q21.run i)) (q7 (q12.run
        (q21.run i))))) (q23 : Rep q21.stage x q22) => have q59 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q12) q21 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
        (q6.run (q12.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q13 (q21.run i)) q60 (Rep.reidx q14 q21) :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q9 _ b.val _ (fun i => q7 (q12.run (q21.run i))) q61 (Rep.reidx (Rep.reidx q8 q12) q21) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Bundle
        (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q24 _ x _ q22 q62 q23 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q9 _ b.val _ (fun i => q7 (q12.run (q21.run i))) q60 (Rep.reidx (Rep.reidx q8 q12) q21) :); have q66 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2)
        (stamps b) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) b.val) (high x) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q6.run
        (q12.run (q21.run i))))⟩, q7 (q12.run (q21.run i))⟩) (fun i => Pick.i (q2 (q4.run (q6.run (q12.run (q21.run i))))) (q22 i)) q65 q64 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stamp.batch._proof_1 z b (high x)) _ q66 :);
        have q68 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches b) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q9
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) b.val) (Stamp.batch (high x)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q21.run i))))⟩, q7 (q12.run (q21.run i))⟩) (fun i => Coin.batch
        (Pick.i (q2 (q4.run (q6.run (q12.run (q21.run i))))) (q22 i))) q65 q67 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@depth._proof_1 z b (Stamp.batch (high x))) _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q9 _ ((prod a b).val) _ (fun i => Shape.prod (q13 (q21.run i)) (q7 (q12.run (q21.run i)))) q60 (@Transfer.Prog.rep_read _ _ _ _ _ q9 (Input.pairShape._proof_1 z a.val b.val) _
        (@Transfer.Prog.models_push _ _ _ q9 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q9 _ _ _ _ q60 (Rep.reidx q14 q21)) (Rep.reidx (Rep.reidx q8 q12) q21))) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) q24 _ x _ q22 q70 q23 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@depth._proof_1 z (prod a b) x) _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (depth x) _ (fun i =>
        dmax (q2 (q4.run (q6.run (q12.run (q21.run i))))) (q22 i).l) (@Transfer.Prog.models_empty q21.stage) q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q73 (@Transfer.tr_std q21.stage ℝ 1) :);
        have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (depth x) 1) _ q74 :); have q76 := (Transfer.tr_eq _ _ (Stamp.depth (high x)) _ _ _ q69 q75 :); have q79 := (fun (q77 : ShelfModel.Sample) => q0 (q2
        (q4.run (q6.run (q12.run (q21.run q77))))) (q7 (q12.run (q21.run q77))) (q13 (q21.run q77)) (q22 q77) :); (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q76 q79) :) :); (Transfer.discharge _ _ q24 _ _ q20 q81 :) :);
        (Transfer.discharge _ _ q9 _ _ q11 q82 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q83 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q87 :)
      exact Transfer.doneClose _ _ q89); clear x depth_high; intro F capture capture x); rw [Coin.depth]; exact Pick.depth F x

variable {x}
namespace Ready

theorem goodPick (h : x.Ready) :
    (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C) (Shape.prod (delta% (delta% ρ.1).2)
       (delta% ρ.2))) (fun ρ => Inv.Palette.GoodFork (delta% (delta% (delta% (delta% ρ.1).1).1).2).toPalette (Pick.fork (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% ρ.2))) (Transfer.Prog.push
      ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C) (Shape.prod (delta% (delta% ρ.1).2) (delta% ρ.2))) (batches
      (prod a b)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g)
      (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (delta% b.1)) x)) := by
  have m : z.sz (prod a b) ≤ z.M := by (set_option backward.isDefEq.respectTransparency false in
                                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                        let q4 := Input.Gbig z
                                        let q5 := Tropic.Step.one q3
                                        have q6 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v z.G) q4 q5) (@Iff.refl _) (And.left (@And.right _ _ (@Input.g_size z)))
                                        have q9 := fun (q7 : Tropic.Good q3 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                                        have q11 := Tropic.Op.subRow q3 (Input.sz z (prod a b)) (Input.M z)
                                        have q12 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => Input.sz z (prod a b))) (Tropic.fork q3 3 (fun h =>
                                          Tropic.Op.sub q3 (Input.sz z (prod a b)) (Input.M z)) (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) 3 (Tropic.Op.sub q3 (Input.sz z (prod a b))
                                          (Input.M z)) 11 rfl rfl
                                        have q13 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => Input.sz z (prod a b))) (Tropic.fork q3 3 (fun h =>
                                          Tropic.Op.sub q3 (Input.sz z (prod a b)) (Input.M z)) (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) 4 (Input.M z) 11 rfl rfl
                                        have q14 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => Input.sz z (prod a b))) (Tropic.fork q3 3 (fun h =>
                                          Tropic.Op.sub q3 (Input.sz z (prod a b)) (Input.M z)) (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) 2 (Input.sz z (prod a b)) 11 rfl rfl
                                        have q15 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 q11)
                                        have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 5 _ 11 rfl rfl) _ _ q13 _ _ (@Tropic.spot_intro q3 _ 1 q4 11 rfl rfl) (Tropic.Op.subRow q3 q4 (Input.M z))
                                        have q17 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
                                        have q23 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 q4 (Input.M z))) (Tropic.Op.leSub q3 q4 (Input.M z)) (And.right (@And.right _ _ (@Input.g_size z)))
                                        have q24 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => Input.sz z (prod a b))) (Tropic.fork q3 3 (fun h =>
                                          Tropic.Op.sub q3 (Input.sz z (prod a b)) (Input.M z)) (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) 5 (Tropic.Op.sub q3 q4 (Input.M z)) 11 rfl rfl
                                        have q28 := fun (q26 : Tropic.Good q3 true true q4) => have q27 := (Tropic.Step.sign_zero q3 q4 (@And.left _ _ (@Input.g_size z)) q26 :); (Tropic.Step.cmp_z _ _ _ _ q6 q27 :)
                                        have q32 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => Input.sz z (prod a b))) (Tropic.fork q3 3 (fun h =>
                                          Tropic.Op.sub q3 (Input.sz z (prod a b)) (Input.M z)) (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) 0 q5 11 rfl rfl
                                        have q35 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => Input.sz z (prod a b))) (Tropic.fork q3 3 (fun h =>
                                          Tropic.Op.sub q3 (Input.sz z (prod a b)) (Input.M z)) (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) 1 q4 11 rfl rfl
                                        have q36 := Tropic.checked q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => Input.sz z (prod a b))) (Tropic.fork q3 3 (fun h =>
                                          Tropic.Op.sub q3 (Input.sz z (prod a b)) (Input.M z)) (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                                        have q38 := fun (q1 : ¬Input.sz z (prod a b) ≤ Input.M z) => have q21 := (fun (q19 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (Input.sz z (prod a b)) (Input.M z))) => q1 (@Iff.mpr _ _
                                          (@Tropic.Op.leSub q3 _ _) (@Tropic.Step.sign_cover q3 _ q19)) :); have q22 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q12 (Classical.byContradiction q21) :); have q25 := (Tropic.Lin.plus _ _ _ _
                                          (Tropic.Pack.spot (Nat.pow 11 3)) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q24 q23) :); have q30 := (fun (q10 : ¬Tropic.Cmp q3
                                          (Tropic.Step.two q3) q4 (Input.sz z (prod a b))) => have q18 := (Tropic.Lin.plus _ _ _ _ _ q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                          (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q10) :); (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => Input.sz z
                                                                                                                          (prod a b))) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Input.sz z (prod a b)) (Input.M z)) (Tropic.fork q3 4
                                          (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q3 _ 1 q4 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q25) 0
                                          (@Tropic.checked q3 _ _ 11 rfl rfl) q28 :) :); have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q6) :);
                                          have q33 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q32 (And.right (Input.sz_mod z (prod a b))) q31 (Tropic.Mag.rootMark q3 (Scale.v z.G)) :); have q34 := (Tropic.Mag.plus _ _ _ _ q33 _
                                          (@Tropic.Mag.weak q3 _ _ _ q4 _ (@Tropic.spot_intro q3 _ 1 q4 11 rfl rfl) _ _ q14 (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q6) (@Tropic.Mag.twoMark q3 _)) :);
                                          have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q35 q6 q9 _ q34 q36 :); (Tropic.Mag.finish _ _ q37 :)
                                        exact Classical.byContradiction q38)
  have d : x.depth + 1 ≤ z.J := by (set_option backward.isDefEq.respectTransparency false in
                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                    let q5 := Tropic.Step.two q4
                                    have q6 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => z.A) (Tropic.fork q4 1 (fun h => Input.J z) fun h => Batch.depth x)) (Tropic.fork q4 3 (fun h =>
                                      Tropic.Step.one q4) (Tropic.fork q4 4 (fun h => Batch.depth x + 1) fun h => Tropic.Op.sub q4 (Batch.depth x + 1) (Input.J z))) }) 2 (Batch.depth x) 11 rfl rfl
                                    have q7 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => z.A) (Tropic.fork q4 1 (fun h => Input.J z) fun h => Batch.depth x)) (Tropic.fork q4 3 (fun h =>
                                      Tropic.Step.one q4) (Tropic.fork q4 4 (fun h => Batch.depth x + 1) fun h => Tropic.Op.sub q4 (Batch.depth x + 1) (Input.J z))) }) 3 (Tropic.Step.one q4) 11 rfl rfl
                                    have q8 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => z.A) (Tropic.fork q4 1 (fun h => Input.J z) fun h => Batch.depth x)) (Tropic.fork q4 3 (fun h =>
                                      Tropic.Step.one q4) (Tropic.fork q4 4 (fun h => Batch.depth x + 1) fun h => Tropic.Op.sub q4 (Batch.depth x + 1) (Input.J z))) }) 4 (Batch.depth x + 1) 11 rfl rfl
                                    have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (@Eq.refl (Obj.El (fixed ℝ)) (Batch.depth x + 1))
                                    have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 1 _ 11 rfl rfl) _ _ q8 (@Tropic.Op.subRow q4 _ _))
                                    have q11 := Tropic.Lin.ofZero _ _ true (Input.J z) _ (Tropic.Lin.rzPlus _ _ _ q9 _ q10)
                                    have q12 := Tropic.Lin.ofSmall _ _ true _ true _ _ q7 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Input.j_size z)))
                                    have q13 := Tropic.Lin.plus _ _ _ _ _ q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q12
                                    have q17 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => z.A) (Tropic.fork q4 1 (fun h => Input.J z) fun h => Batch.depth x)) (Tropic.fork q4 3 (fun h =>
                                      Tropic.Step.one q4) (Tropic.fork q4 4 (fun h => Batch.depth x + 1) fun h => Tropic.Op.sub q4 (Batch.depth x + 1) (Input.J z))) }) 5 (Tropic.Op.sub q4 (Batch.depth x + 1) (Input.J z)) 11 rfl rfl
                                    have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    have q23 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Input.J z) (Tropic.Step.one q4)) (Iff.refl (¬Grow 2 (Input.J z) 1)) (@And.left _ _ (@Input.j_size z))
                                    have q24 := fun (q20 : Tropic.Good q4 true true (Input.J z)) => have q21 := (Tropic.Step.sign_zero q4 (Input.J z) (@And.left _ _ (@And.right _ _ (@Input.j_size z))) q20 :);
                                      (Tropic.Step.cmp_z _ _ _ _ q23 q21 :)
                                    have q29 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => z.A) (Tropic.fork q4 1 (fun h => Input.J z) fun h => Batch.depth x)) (Tropic.fork q4 3 (fun h =>
                                      Tropic.Step.one q4) (Tropic.fork q4 4 (fun h => Batch.depth x + 1) fun h => Tropic.Op.sub q4 (Batch.depth x + 1) (Input.J z))) }) 0 z.A 11 rfl rfl
                                    have q30 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => z.A) (Tropic.fork q4 1 (fun h => Input.J z) fun h => Batch.depth x)) (Tropic.fork q4 3 (fun h =>
                                      Tropic.Step.one q4) (Tropic.fork q4 4 (fun h => Batch.depth x + 1) fun h => Tropic.Op.sub q4 (Batch.depth x + 1) (Input.J z))) }) 1 (Input.J z) 11 rfl rfl
                                    have q31 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Input.J z) z.A) (Iff.refl (¬Grow 2 (Input.J z) z.A)) (And.right (Input.age_size z))
                                    have q33 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => z.A) (Tropic.fork q4 1 (fun h => Input.J z) fun h => Batch.depth x)) (Tropic.fork q4 3 (fun h =>
                                      Tropic.Step.one q4) (Tropic.fork q4 4 (fun h => Batch.depth x + 1) fun h => Tropic.Op.sub q4 (Batch.depth x + 1) (Input.J z))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                                    have q35 := fun (q1 : ¬Batch.depth x + 1 ≤ Input.J z) => have q16 := (fun (q14 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (Batch.depth x + 1) (Input.J z))) => q1 (@Iff.mpr _ _
                                      (@Tropic.Op.leSub q4 _ _) (@Tropic.Step.sign_cover q4 _ q14)) :); have q18 := (Tropic.Lin.ofGood _ _ _ (Input.J z) _ _ _ q17 (Classical.byContradiction q16) :); have q26 := (fun (q2 : ¬Tropic.Cmp q4 q5
                                      (Input.J z) (Batch.depth x)) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q6 q2) (Tropic.Pack.spot
                                      (Nat.pow 11 5)) q18 :); (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => z.A) (Tropic.fork q4 1 (fun h => Input.J z) fun h => Batch.depth x)) (Tropic.fork q4 3
                                      (fun h => Tropic.Step.one q4) (Tropic.fork q4 4 (fun h => Batch.depth x + 1) fun h => Tropic.Op.sub q4 (Batch.depth x + 1) (Input.J z))) }) true (Input.J z) true (Tropic.Pack.spot (Nat.pow 11 1))
                                      (@Tropic.spot_intro q4 _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot (Nat.pow 11 5))))
                                      (Tropic.Lin.plus _ _ _ _ _ q13 _ q19) 0 (@Tropic.checked q4 _ _ 11 rfl rfl) q24 :) :); have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q23) :);
                                      have q28 := (Tropic.Step.cmp_link q4 q5 (Batch.depth x) z.A (depth h) q27 :); have q32 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ q5 q5 _ _ q6 _ _ q29 (depth h) q27
                                      (@Tropic.Mag.rootMark q4 q5)) _ (@Tropic.Mag.weak q4 _ q5 q5 _ _ q30 _ _ q6 (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q23) (@Tropic.Mag.rootMark q4 q5)) :);
                                      have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q30 q31 q28 _ q32 q33 :); (Tropic.Mag.finish _ _ q34 :)
                                    exact Classical.byContradiction q35)
  (suffices q0 : ∀ (F : Frame) (capture capture_1 : Shape F.g) {x : Bundle (Catalog.tokens F.C) (Shape.prod capture capture_1)}, SlotList.All x.l (Catalog.Tok.Fits F.s.M) → Inv.Palette.GoodLot F.toPalette x.l → Shape.vol
     (Shape.prod capture capture_1) ≤ Nat.cast F.s.M → dmax F x.l + 1 ≤ Nat.cast F.s.J → Inv.Palette.GoodFork F.toPalette (Pick.fork F x) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q9 := Input.shapes z
      let q24 := batches (prod a b)
      have q57 := @instAddHy._proof_1 ℝ Real.instAdd (Batch.depth x) 1
      have q94 := fun (q1 : ShelfModel.Stage) => have q92 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q90 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q88 := (fun
        (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q6.run i))).g) (q8 : Rep q6.stage a.val q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
        (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q10 :); have q87 := (fun (q12 : Reidx q6.stage)
        (q13 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q6.run (q12.run i)))).g) (q14 : Rep q12.stage b.val q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run
        (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q7 (q12.run i)) q15
        (@Rep.reidx _ q9 _ a.val q7 q8 q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q9 _ b.val _ q13 q16 q14 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q17 :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ ((prod a b).val) _ (fun i => Shape.prod (q7 (q12.run i)) (q13 i)) q15 q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q19 :); have q86 := (fun (q21 : Reidx q12.stage) (q22 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q21.run i))))).C) (Shape.prod (q7 (q12.run (q21.run i))) (q13
        (q21.run i)))) (q23 : Rep q21.stage x q22) => have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q12) q21 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
        (q6.run (q12.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q25 :); have q27 := (Rep.reidx (@Rep.reidx _ q9 _ a.val q7 q8 q12) q21 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _
        (fun i => q7 (q12.run (q21.run i))) q26 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q9 _ b.val _ (fun i => q13 (q21.run i)) q28 (Rep.reidx q14 q21) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
        (Input.pairShape._proof_1 z a.val b.val) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ ((prod a b).val) _ (fun i => Shape.prod (q7 (q12.run (q21.run i))) (q13 (q21.run i))) q26 q30 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q24 _ x _ q22 q31 q23 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => SlotList.All ρ.2.l (Catalog.Tok.Fits ρ.1.1.2.s.M)) _ _ q32 :);
        have q85 := (fun (q34 : Reidx q21.stage) (q35 : ∀ (i : ShelfModel.Sample), SlotList.All (q22 (q34.run i)).l (Catalog.Tok.Fits (q2 (q4.run (q6.run (q12.run (q21.run (q34.run i)))))).s.M)) => have q36 := (Transfer.Prog.models_push _
        (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q12.run (q21.run (q34.run i)))))) (@Transfer.Prog.models_empty q34.stage) (@Rep.reidx _ _ _ z.f _ q25 q34) :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q9 _ a.val _ (fun i => q7 (q12.run (q21.run (q34.run i)))) q36 (Rep.reidx q27 q34) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q9 _ b.val _ (fun i => q13 (q21.run (q34.run i))) q37 (Rep.reidx
        (Rep.reidx q14 q21) q34) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ ((prod a b).val) _ (fun i =>
        Shape.prod (q7 (q12.run (q21.run (q34.run i)))) (q13 (q21.run (q34.run i)))) q36 q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q24 _ x _ (fun i => q22 (q34.run i)) q40
        (@Rep.reidx _ q24 _ x q22 q23 q34) :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => Inv.Palette.GoodLot ρ.1.1.2.toPalette ρ.2.l) _ _ q41 :); have q84 := (fun (q43 : Reidx q34.stage)
        (q44 : ∀ (i : ShelfModel.Sample), Inv.Palette.GoodLot (q2 (q4.run (q6.run (q12.run (q21.run (q34.run (q43.run i))))))).toPalette (q22 (q34.run (q43.run i))).l) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q12.run (q21.run (q34.run (q43.run i))))))) (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q25 q34) q43) :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q7 (q12.run (q21.run (q34.run (q43.run i))))) q45 (Rep.reidx (Rep.reidx q27 q34) q43) :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.2.g) q9 _ b.val _ (fun i => q13 (q21.run (q34.run (q43.run i)))) q46 (@Rep.reidx _ q9 _ b.val _ (Rep.reidx (Rep.reidx q14 q21) q34) q43) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _
        (Input.pairShape._proof_1 z a.val b.val) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ ((prod a b).val) _ (fun i => Shape.prod (q7 (q12.run (q21.run (q34.run (q43.run i))))) (q13 (q21.run (q34.run
        (q43.run i))))) q45 q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z ((prod a b).val)) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.sz z (prod a b)) _ (fun i =>
        Shape.vol (Shape.prod (q7 (q12.run (q21.run (q34.run (q43.run i))))) (q13 (q21.run (q34.run (q43.run i)))))) (@Transfer.Prog.models_empty q43.stage) q50 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _
        (Input.M._proof_1 z) _ q45 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.M z) _ (fun i => Nat.cast (q2 (q4.run (q6.run (q12.run (q21.run (q34.run (q43.run i))))))).s.M) q51 q52 :);
        have q54 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q53 :); have q83 := (fun (q55 : Reidx q43.stage) (q56 : ∀ (i : ShelfModel.Sample), Shape.vol (Shape.prod (q7 (q12.run (q21.run (q34.run (q43.run (q55.run i))))))
        (q13 (q21.run (q34.run (q43.run (q55.run i)))))) ≤ Nat.cast (q2 (q4.run (q6.run (q12.run (q21.run (q34.run (q43.run (q55.run i)))))))).s.M) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i =>
        q2 (q4.run (q6.run (q12.run (q21.run (q34.run (q43.run (q55.run i)))))))) (@Transfer.Prog.models_empty q55.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q25 q34) q43) q55) :);
        have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ (@Transfer.Prog.models_push _ _ _ q9 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q9 _ _ _ _ q58 (@Rep.reidx _ q9 _ a.val _ (Rep.reidx
        (Rep.reidx q27 q34) q43) q55)) (@Rep.reidx _ q9 _ b.val _ (@Rep.reidx _ q9 _ b.val _ (Rep.reidx (Rep.reidx q14 q21) q34) q43) q55)) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ ((prod a b).val) _
        (fun i => Shape.prod (q7 (q12.run (q21.run (q34.run (q43.run (q55.run i)))))) (q13 (q21.run (q34.run (q43.run (q55.run i)))))) q58 q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) q24 _ x _ (fun i => q22 (q34.run (q43.run (q55.run i)))) q60 (@Rep.reidx _ q24 _ x _ (@Rep.reidx _ q24 _ x _ (@Rep.reidx _ q24 _ x q22 q23 q34) q43) q55) :);
        have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@depth._proof_1 z (prod a b) x) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Batch.depth x) _ (fun i => dmax (q2 (q4.run (q6.run (q12.run (q21.run
        (q34.run (q43.run (q55.run i)))))))) (q22 (q34.run (q43.run (q55.run i)))).l) (@Transfer.Prog.models_empty q55.stage) q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q63
        (@Transfer.tr_std q55.stage ℝ 1) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Batch.depth x + 1) _ (fun i => dmax (q2 (q4.run (q6.run (q12.run (q21.run (q34.run (q43.run (q55.run i)))))))) (q22 (q34.run
        (q43.run (q55.run i)))).l + 1) (@Transfer.Prog.models_empty q55.stage) (Transfer.Prog.rep_read _ _ _ _ _ q57 _ q64) :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.J._proof_1 z) _ q58 :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.J z) _ (fun i => Nat.cast (q2 (q4.run (q6.run (q12.run (q21.run (q34.run (q43.run (q55.run i)))))))).s.J) q65 q66 :); have q68 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q67 :); have q82 := (fun (q69 : Reidx q55.stage) (q70 : ∀ (i : ShelfModel.Sample), dmax (q2 (q4.run (q6.run (q12.run (q21.run (q34.run (q43.run (q55.run (q69.run i))))))))) (q22 (q34.run (q43.run (q55.run
        (q69.run i))))).l + 1 ≤ Nat.cast (q2 (q4.run (q6.run (q12.run (q21.run (q34.run (q43.run (q55.run (q69.run i))))))))).s.J) => have q71 := (Rep.reidx (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _
        (@Rep.reidx _ _ _ z.f _ q25 q34) q43) q55) q69 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q12.run (q21.run (q34.run (q43.run (q55.run (q69.run i)))))))))
        (@Transfer.Prog.models_empty q69.stage) q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q7 (q12.run (q21.run (q34.run (q43.run (q55.run (q69.run i))))))) q72 (@Rep.reidx _ q9 _ a.val _
        (@Rep.reidx _ q9 _ a.val _ (Rep.reidx (Rep.reidx q27 q34) q43) q55) q69) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q9 _ b.val _ (fun i => q13 (q21.run (q34.run (q43.run (q55.run (q69.run i)))))) q73
        (@Rep.reidx _ q9 _ b.val _ (@Rep.reidx _ q9 _ b.val _ (@Rep.reidx _ q9 _ b.val _ (Rep.reidx (Rep.reidx q14 q21) q34) q43) q55) q69) :); have q75 := (Rep.reidx (@Rep.reidx _ q24 _ x _ (@Rep.reidx _ q24 _ x _
        (@Rep.reidx _ q24 _ x q22 q23 q34) q43) q55) q69 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q24 _ x _ (fun i => q22 (q34.run (q43.run (q55.run
        (q69.run i))))) q74 q75 :); have q77 := (Transfer.Prog.tr_readProp _ (fun ρ => Inv.Palette.GoodFork ρ.1.1.1.2.toPalette (Pick.fork ρ.1.1.1.2 ρ.2)) _ _ q76 :); have q80 := (fun (q78 : ShelfModel.Sample) => q0 _ _ _ (q35 (q43.run
        (q55.run (q69.run q78)))) (q44 (q55.run (q69.run q78))) (q56 (q69.run q78)) (q70 q78) :); (Transfer.doneBase q69.stage _ (Transfer.finish _ _ q77 q80) :) :); (Transfer.dischargeProof _ _ _ d _ q68 q82 :) :);
        (Transfer.dischargeProof _ _ _ m _ q54 q83 :) :); (Transfer.dischargeProof _ _ _ (good h) _ q42 q84 :) :); (Transfer.dischargeProof _ _ _ (fits h) _ q33 q85 :) :); (Transfer.discharge _ _ q24 _ _ q20 q86 :) :);
        (Transfer.discharge _ _ q9 _ _ q11 q87 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q88 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q92 :)
      exact Transfer.doneClose _ _ q94); clear x goodPick h m d; intro F capture capture x f s m d)
  rw [← Pick.depth] at d
  exact ⟨Pick.fits F x s.1 m f, by exact_mod_cast d⟩

theorem low (h : x.Ready) : x.low.Ready :=
  x.low.ready (by (suffices q0 : ∀ (capture : Frame) (capture_1 capture_2 : Shape capture.g) {x : Bundle (Catalog.tokens capture.C) (Shape.prod capture_1 capture_2)}, Inv.Palette.GoodFork capture.toPalette
                     (Pick.fork capture x) → SlotList.All (Coin.batch (Pick.k capture x)).l (Catalog.Tok.Fits capture.s.M) from (by
                      set_option backward.isDefEq.respectTransparency false in
                      let q7 := Input.shapes z
                      let q20 := batches (prod a b)
                      have q64 := fun (q32 : ShelfModel.Stage) => have q62 := (fun (q33 : ShelfModel.Sample → Frame) (q34 : Rep q32 z.f q33) => have q60 := (fun (q35 : Reidx q32) (q36 : (i : ShelfModel.Sample) → Shape (q33 (q35.run i)).g)
                        (q37 : Rep q35.stage a.val q36) => have q58 := (fun (q38 : Reidx q35.stage) (q39 : (i : ShelfModel.Sample) → Shape (q33 (q35.run (q38.run i))).g) (q40 : Rep q38.stage b.val q39) =>
                        have q41 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q33 (q35.run (q38.run i))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx q34 q35) q38) :);
                        have q42 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q36 (q38.run i)) q41 (@Rep.reidx _ q7 _ a.val q36 q37 q38) :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
                        Shape ρ.1.2.g) q7 _ b.val _ q39 q42 q40 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _
                        ((prod a b).val) _ (fun i => Shape.prod (q36 (q38.run i)) (q39 i)) q41 q44 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q45 :); have q57 := (fun
                        (q47 : Reidx q38.stage) (q48 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q33 (q35.run (q38.run (q47.run i)))).C) (Shape.prod (q36 (q38.run (q47.run i))) (q39 (q47.run i)))) (q49 : Rep q47.stage x q48) =>
                        have q50 := (Rep.reidx (Rep.reidx (Rep.reidx q34 q35) q38) q47 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q33 (q35.run (q38.run (q47.run i))))
                        (@Transfer.Prog.models_empty q47.stage) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q36 (q38.run (q47.run i))) q51 (@Rep.reidx _ q7 _ a.val _
                        (@Rep.reidx _ q7 _ a.val q36 q37 q38) q47) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q39 (q47.run i)) q52 (Rep.reidx q40 q47) :);
                        have q54 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q20 _ x _ q48 q53 q49 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ q52 :);
                        have q56 := (@Transfer.Prog.fits q47.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) (fun ρ => Coin ρ.1.1.1.2 ρ.1.1.2)
                        (fun ρ => Pick.k ρ.1.1.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q20 (Transfer.Prog.push
                        ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                        (fixed Frame) Transfer.Prog.empty z.f) a.val) b.val) x) (stamps a) (fun i => ⟨⟨⟨⟨PUnit.unit, q33 (q35.run (q38.run (q47.run i)))⟩, q36 (q38.run (q47.run i))⟩, q39 (q47.run i)⟩, q48 i⟩) q54 q55 :);
                        (Transfer.doneBase q47.stage _ q56 :) :); (Transfer.discharge _ _ q20 _ _ q46 q57 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
                        (@Transfer.Prog.models_empty _) (@Rep.reidx q32 _ _ z.f q33 q34 q35))) q58 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q32 _ _ _ _ (@Transfer.Prog.models_push q32 (PUnit.{1}) _ _ _ z.f _ q33
                        (@Transfer.Prog.models_empty q32) q34)) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type 2) Frame) q62 :)
                      have q82 := fun (q1 : ShelfModel.Stage) => have q80 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q78 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
                        (q6 : Rep q4.stage a.val q5) => have q76 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q8.run i))).g) (q10 : Rep q8.stage b.val q9) => have q11 := (Transfer.Prog.models_push _
                        (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                        Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run i)) q11 (@Rep.reidx _ q7 _ a.val q5 q6 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ q9 q12 q10 :);
                        have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ ((prod a b).val) _ (fun i => Shape.prod (q5
                        (q8.run i)) (q9 i)) q11 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q15 :); have q75 := (fun (q17 : Reidx q8.stage) (q18 : (i : ShelfModel.Sample) → Bundle
                        (Catalog.tokens (q2 (q4.run (q8.run (q17.run i)))).C) (Shape.prod (q5 (q8.run (q17.run i))) (q9 (q17.run i)))) (q19 : Rep q17.stage x q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                        (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
                        Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q17.run i))) q21 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _
                        (fun i => q9 (q17.run i)) q22 (Rep.reidx q10 q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q20 _ x _ q18 q23 q19 :);
                        have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => Inv.Palette.GoodFork ρ.1.1.1.2.toPalette (Pick.fork ρ.1.1.1.2 ρ.2)) _ _ q24 :); have q73 := (fun (q26 : Reidx q17.stage)
                        (q27 : ∀ (i : ShelfModel.Sample), Inv.Palette.GoodFork (q2 (q4.run (q8.run (q17.run (q26.run i))))).toPalette (Pick.fork (q2 (q4.run (q8.run (q17.run (q26.run i))))) (q18 (q26.run i)))) => have q28 := (Rep.reidx
                        (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q17) q26 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q17.run (q26.run i)))))
                        (@Transfer.Prog.models_empty q26.stage) q28 :); have q30 := (Rep.reidx (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q17) q26 :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
                        Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q17.run (q26.run i)))) q29 q30 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q64) _ (@Transfer.Prog.models_push _ _ _ q20 _ x _ _
                        (@Transfer.Prog.models_push _ _ _ q7 _ b.val _ _ q31 (@Rep.reidx _ q7 _ b.val _ (Rep.reidx q10 q17) q26)) (@Rep.reidx _ q20 _ x q18 q19 q26)) :); have q66 := (@Transfer.Prog.models_push q26.stage
                        ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (stamps a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                        (fixed Frame) Transfer.Prog.empty z.f) a.val) (Batch.low x) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q17.run (q26.run i))))⟩, q5 (q8.run (q17.run (q26.run i)))⟩) (fun i => Pick.k (q2 (q4.run (q8.run (q17.run
                        (q26.run i))))) (q18 (q26.run i))) q31 q65 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stamp.batch._proof_1 z a (Batch.low x)) _ q66 :); have q68 := (@Transfer.Prog.models_push q26.stage
                        ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                        Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) (Stamp.batch (Batch.low x)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q17.run (q26.run i))))⟩, q5 (q8.run (q17.run (q26.run i)))⟩) (fun i => Coin.batch (Pick.k
                        (q2 (q4.run (q8.run (q17.run (q26.run i))))) (q18 (q26.run i)))) q31 q67 :); have q69 := (Transfer.Prog.tr_readProp _ (fun ρ => SlotList.All ρ.2.l (Catalog.Tok.Fits ρ.1.1.2.s.M)) _ _ q68 :); have q71 := (fun
                        (q70 : ShelfModel.Sample) => q0 _ _ _ (q27 q70) :); have q72 := (Transfer.finish (Stamp.Fits (Batch.low x)) _ q69 q71 :); (Transfer.doneBase q26.stage _ q72 :) :); (Transfer.dischargeProof _ _ _
                        (goodPick h) _ q25 q73 :) :); (Transfer.discharge _ _ q20 _ _ q16 q75 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
                        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q76 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                        (@Transfer.Prog.models_empty q1) q3)) q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q80 :)
                      exact Transfer.doneClose _ _ q82); clear x low h; intro capture capture capture x g); exact fun _ => g.1)
    (by rw [depth_low]; (set_option backward.isDefEq.respectTransparency false in
                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         let q3 := Batch.depth x + 1
                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                         let q7 := Tropic.Step.one q6
                         let q8 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => z.A) fun h => q3) (Tropic.fork q6 2 (fun h => Batch.depth x) (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q7 z.A)
                           fun h => q7)) }
                         have q9 := Tropic.spot_intro q6 q8 3 (Tropic.Op.sub q6 q7 z.A) 7 rfl rfl
                         have q10 := @Iff.mp (1 ≤ z.A) (Tropic.Good q6 true true (Tropic.Op.sub q6 q7 z.A)) (Tropic.Op.leSub q6 q7 z.A) (And.left (Input.age_size z))
                         have q15 := fun (q4 : ¬Tropic.Promo q6 true q7 z.A) => have q11 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q8 0 z.A 7 rfl rfl) q4 :); have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 7 0))) q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 q10) :); have q13 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q7 _
                           (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 0 _ 7 rfl rfl) q7 _ (@Tropic.spot_intro q6 _ 4 q7 7 rfl rfl) (@Tropic.Op.subRow q6 q7 _))) _ q12 :);
                           (Tropic.Lin.finish q6 q8 true q7 true (Tropic.Pack.spot (Nat.pow 7 4)) (@Tropic.spot_intro q6 _ 4 q7 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
                              (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 7 3))))) q13 0 (@Tropic.checked q6 q8 _ 7 rfl rfl) (Tropic.Step.pos_one q6) :)
                         have q16 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q15)
                         have q19 := fun (q17 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q17)
                         let q20 := Tropic.Step.two q6
                         have q21 := Tropic.spot_intro q6 q8 2 (Batch.depth x) 7 rfl rfl
                         have q23 := Tropic.Lin.ofZero _ _ false q3 _ (@Tropic.Lin.rzNeg q6 q8 _ (@Tropic.Lin.radd q6 q8 _ _ q21 q7 _ (@Tropic.spot_intro q6 q8 4 q7 7 rfl rfl) q3 _ (Tropic.spot_intro q6 q8 1 q3 7 rfl rfl) rfl))
                         have q34 := Tropic.checked q6 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                         have q36 := fun (q1 : ¬Grow 2 q3 z.A) => have q26 := (fun (q24 : Tropic.Cmp q6 q20 q3 q7) => have q25 := (Tropic.Mag.forceOut _ _ _ q20 _ _ (Tropic.spot_intro q6 q8 0 z.A 7 rfl rfl) _ _
                           (Tropic.spot_intro q6 q8 1 q3 7 rfl rfl) q1 (Tropic.Step.cmp_link _ q20 _ _ q16 q19) _ (@Tropic.Mag.plus q6 q8 q20 _ (@Tropic.Mag.weak q6 q8 q20 q20 q7 _ (Tropic.spot_intro q6 q8 4 q7 7 rfl rfl) _ _
                           (Tropic.spot_intro q6 q8 0 z.A 7 rfl rfl) q16 q19 (@Tropic.Mag.rootMark q6 q20)) _ (@Tropic.Mag.weak q6 q8 q20 q20 q3 _ (Tropic.spot_intro q6 q8 1 q3 7 rfl rfl) q7 _ (Tropic.spot_intro q6 q8 4 q7 7 rfl rfl) q24
                           (@Tropic.Step.cmp_z q6 q20 q3 _ q1) (@Tropic.Mag.rootMark q6 q20))) (@Tropic.checked q6 q8 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q25 :) :); have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                           (Tropic.spot_intro q6 q8 4 q7 7 rfl rfl) q26 :); have q30 := (fun (q22 : ¬Tropic.Cmp q6 q20 q3 (Batch.depth x)) => have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 4)) q27 (Tropic.Pack.spot
                           (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q21 q22) :); (Tropic.Lin.finish q6 q8 false q3 false (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro q6 q8 1 q3 7 rfl rfl) (Tropic.Pack.plus
                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 7 4)) (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q28) 0 (@Tropic.checked q6 q8 _ 7 rfl rfl) (Tropic.Step.cmp_z q6 q20 q3 z.A q1) :) :); have q31 := (Tropic.Step.cmp_link _ _ _ _
                           (Classical.byContradiction q30) (Tropic.Step.cmp_z q6 q20 q3 z.A q1) :); have q32 := (Tropic.Mag.weak _ _ _ q20 _ _ q21 _ _ (Tropic.spot_intro q6 q8 0 z.A 7 rfl rfl) (depth h) q31 (Tropic.Mag.rootMark q6 q20) :);
                           have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q8 1 q3 7 rfl rfl) _ _ q21 (Classical.byContradiction q30) (Tropic.Step.cmp_z q6 q20 q3 z.A q1) (Tropic.Mag.rootMark q6 q20) :);
                           have q35 := (Tropic.Mag.forceOut _ _ _ q20 _ _ (Tropic.spot_intro q6 q8 0 z.A 7 rfl rfl) _ _ (Tropic.spot_intro q6 q8 1 q3 7 rfl rfl) q1 (Tropic.Step.cmp_link _ q20 _ _ q16 q19) _
                           (Tropic.Mag.plus _ _ _ _ q32 _ q33) q34 :); (Tropic.Mag.finish _ _ q35 :)
                         exact Classical.byContradiction q36))

theorem high (h : x.Ready) : x.high.Ready :=
  x.high.ready (by (suffices q0 : ∀ (capture : Frame) (capture_1 capture_2 : Shape capture.g) {x : Bundle (Catalog.tokens capture.C) (Shape.prod capture_1 capture_2)}, Inv.Palette.GoodFork capture.toPalette
                      (Pick.fork capture x) → SlotList.All (Coin.batch (Pick.i capture x)).l (Catalog.Tok.Fits capture.s.M) from (by
                       set_option backward.isDefEq.respectTransparency false in
                       let q7 := Input.shapes z
                       let q20 := batches (prod a b)
                       have q61 := fun (q28 : ShelfModel.Stage) => have q59 := (fun (q29 : ShelfModel.Sample → Frame) (q30 : Rep q28 z.f q29) => have q57 := (fun (q31 : Reidx q28) (q32 : (i : ShelfModel.Sample) → Shape (q29 (q31.run i)).g)
                         (q33 : Rep q31.stage a.val q32) => have q55 := (fun (q34 : Reidx q31.stage) (q35 : (i : ShelfModel.Sample) → Shape (q29 (q31.run (q34.run i))).g) (q36 : Rep q34.stage b.val q35) =>
                         have q37 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q29 (q31.run (q34.run i))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q30 q31) q34) :);
                         have q38 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q32 (q34.run i)) q37 (@Rep.reidx _ q7 _ a.val q32 q33 q34) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
                         Shape ρ.1.2.g) q7 _ b.val _ q35 q38 q36 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _
                         ((prod a b).val) _ (fun i => Shape.prod (q32 (q34.run i)) (q35 i)) q37 q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q41 :); have q54 := (fun
                         (q43 : Reidx q34.stage) (q44 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q29 (q31.run (q34.run (q43.run i)))).C) (Shape.prod (q32 (q34.run (q43.run i))) (q35 (q43.run i)))) (q45 : Rep q43.stage x q44) =>
                         have q46 := (Rep.reidx (Rep.reidx (Rep.reidx q30 q31) q34) q43 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q29 (q31.run (q34.run (q43.run i))))
                         (@Transfer.Prog.models_empty q43.stage) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q32 (q34.run (q43.run i))) q47 (@Rep.reidx _ q7 _ a.val _
                         (@Rep.reidx _ q7 _ a.val q32 q33 q34) q43) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q35 (q43.run i)) q48 (Rep.reidx q36 q43) :);
                         have q50 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q20 _ x _ q44 q49 q45 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _
                         (fun i => q35 (q43.run i)) q47 (Rep.reidx q36 q43) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ q51 :); have q53 := (@Transfer.Prog.fits q43.stage
                         ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) (fun ρ => Coin ρ.1.1.1.2 ρ.1.2) (fun ρ => Pick.i ρ.1.1.1.2 ρ.2)
                         (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q20 (Transfer.Prog.push
                         ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                         (fixed Frame) Transfer.Prog.empty z.f) a.val) b.val) x) (stamps b) (fun i => ⟨⟨⟨⟨PUnit.unit, q29 (q31.run (q34.run (q43.run i)))⟩, q32 (q34.run (q43.run i))⟩, q35 (q43.run i)⟩, q44 i⟩) q50 q52 :);
                         (Transfer.doneBase q43.stage _ q53 :) :); (Transfer.discharge _ _ q20 _ _ q42 q54 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
                         (@Transfer.Prog.models_empty _) (@Rep.reidx q28 _ _ z.f q29 q30 q31))) q55 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q28 _ _ _ _ (@Transfer.Prog.models_push q28 (PUnit.{1}) _ _ _ z.f _ q29
                         (@Transfer.Prog.models_empty q28) q30)) q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type 2) Frame) q59 :)
                       have q86 := fun (q1 : ShelfModel.Stage) => have q84 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q82 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
                         (q6 : Rep q4.stage a.val q5) => have q80 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q8.run i))).g) (q10 : Rep q8.stage b.val q9) => have q11 := (Transfer.Prog.models_push _
                         (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                         Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run i)) q11 (@Rep.reidx _ q7 _ a.val q5 q6 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ q9 q12 q10 :);
                         have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ ((prod a b).val) _ (fun i => Shape.prod (q5
                         (q8.run i)) (q9 i)) q11 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q15 :); have q79 := (fun (q17 : Reidx q8.stage) (q18 : (i : ShelfModel.Sample) → Bundle
                         (Catalog.tokens (q2 (q4.run (q8.run (q17.run i)))).C) (Shape.prod (q5 (q8.run (q17.run i))) (q9 (q17.run i)))) (q19 : Rep q17.stage x q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                         (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
                         Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q17.run i))) q21 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _
                         (fun i => q9 (q17.run i)) q22 (Rep.reidx q10 q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q20 _ x _ q18 q23 q19 :);
                         have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => Inv.Palette.GoodFork ρ.1.1.1.2.toPalette (Pick.fork ρ.1.1.1.2 ρ.2)) _ _ q24 :); have q77 := (fun (q26 : Reidx q17.stage)
                         (q27 : ∀ (i : ShelfModel.Sample), Inv.Palette.GoodFork (q2 (q4.run (q8.run (q17.run (q26.run i))))).toPalette (Pick.fork (q2 (q4.run (q8.run (q17.run (q26.run i))))) (q18 (q26.run i)))) => have q62 := (Rep.reidx
                         (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q17) q26 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q17.run (q26.run i)))))
                         (@Transfer.Prog.models_empty q26.stage) q62 :); have q64 := (Rep.reidx (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q17) q26 :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
                         Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q17.run (q26.run i)))) q63 q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q17.run (q26.run i))) q65
                         (@Rep.reidx _ q7 _ b.val _ (Rep.reidx q10 q17) q26) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q20 _ x _ (fun i => q18 (q26.run i)) q66
                         (@Rep.reidx _ q20 _ x q18 q19 q26) :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q61) _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ (fun i => q9
                         (q17.run (q26.run i))) q63 (@Rep.reidx _ q7 _ b.val _ (Rep.reidx q10 q17) q26) :); have q70 := (@Transfer.Prog.models_push q26.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (stamps b)
                         (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) b.val) (Batch.high x) (fun i => ⟨⟨PUnit.unit, q2 (q4.run
                         (q8.run (q17.run (q26.run i))))⟩, q9 (q17.run (q26.run i))⟩) (fun i => Pick.i (q2 (q4.run (q8.run (q17.run (q26.run i))))) (q18 (q26.run i))) q69 q68 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _
                         (@Stamp.batch._proof_1 z b (Batch.high x)) _ q70 :); have q72 := (@Transfer.Prog.models_push q26.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches b)
                         (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) b.val) (Stamp.batch (Batch.high x)) (fun i =>
                         ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q17.run (q26.run i))))⟩, q9 (q17.run (q26.run i))⟩) (fun i => Coin.batch (Pick.i (q2 (q4.run (q8.run (q17.run (q26.run i))))) (q18 (q26.run i)))) q69 q71 :);
                         have q73 := (Transfer.Prog.tr_readProp _ (fun ρ => SlotList.All ρ.2.l (Catalog.Tok.Fits ρ.1.1.2.s.M)) _ _ q72 :); have q75 := (fun (q74 : ShelfModel.Sample) => q0 _ _ _ (q27 q74) :); have q76 := (Transfer.finish
                         (Stamp.Fits (Batch.high x)) _ q73 q75 :); (Transfer.doneBase q26.stage _ q76 :) :); (Transfer.dischargeProof _ _ _ (goodPick h) _ q25 q77 :) :); (Transfer.discharge _ _ q20 _ _ q16 q79 :) :);
                         (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q80 :) :);
                         (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q82 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q84 :)
                       exact Transfer.doneClose _ _ q86); clear x high h; intro capture capture capture x g); exact fun _ => g.1)
    (by rw [depth_high]; (set_option backward.isDefEq.respectTransparency false in
                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          let q3 := Batch.depth x + 1
                          have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                          let q7 := Tropic.Step.one q6
                          let q8 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => z.A) fun h => q3) (Tropic.fork q6 2 (fun h => Batch.depth x) (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q7 z.A)
                            fun h => q7)) }
                          have q9 := Tropic.spot_intro q6 q8 3 (Tropic.Op.sub q6 q7 z.A) 7 rfl rfl
                          have q10 := @Iff.mp (1 ≤ z.A) (Tropic.Good q6 true true (Tropic.Op.sub q6 q7 z.A)) (Tropic.Op.leSub q6 q7 z.A) (And.left (Input.age_size z))
                          have q15 := fun (q4 : ¬Tropic.Promo q6 true q7 z.A) => have q11 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q8 0 z.A 7 rfl rfl) q4 :); have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 7 0))) q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 q10) :); have q13 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q7 _
                            (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 0 _ 7 rfl rfl) q7 _ (@Tropic.spot_intro q6 _ 4 q7 7 rfl rfl) (@Tropic.Op.subRow q6 q7 _))) _ q12 :);
                            (Tropic.Lin.finish q6 q8 true q7 true (Tropic.Pack.spot (Nat.pow 7 4)) (@Tropic.spot_intro q6 _ 4 q7 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
                               (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 7 3))))) q13 0 (@Tropic.checked q6 q8 _ 7 rfl rfl) (Tropic.Step.pos_one q6) :)
                          have q16 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q15)
                          have q19 := fun (q17 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q17)
                          let q20 := Tropic.Step.two q6
                          have q21 := Tropic.spot_intro q6 q8 2 (Batch.depth x) 7 rfl rfl
                          have q23 := Tropic.Lin.ofZero _ _ false q3 _ (@Tropic.Lin.rzNeg q6 q8 _ (@Tropic.Lin.radd q6 q8 _ _ q21 q7 _ (@Tropic.spot_intro q6 q8 4 q7 7 rfl rfl) q3 _ (Tropic.spot_intro q6 q8 1 q3 7 rfl rfl) rfl))
                          have q34 := Tropic.checked q6 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                          have q36 := fun (q1 : ¬Grow 2 q3 z.A) => have q26 := (fun (q24 : Tropic.Cmp q6 q20 q3 q7) => have q25 := (Tropic.Mag.forceOut _ _ _ q20 _ _ (Tropic.spot_intro q6 q8 0 z.A 7 rfl rfl) _ _
                            (Tropic.spot_intro q6 q8 1 q3 7 rfl rfl) q1 (Tropic.Step.cmp_link _ q20 _ _ q16 q19) _ (@Tropic.Mag.plus q6 q8 q20 _ (@Tropic.Mag.weak q6 q8 q20 q20 q7 _ (Tropic.spot_intro q6 q8 4 q7 7 rfl rfl) _ _
                            (Tropic.spot_intro q6 q8 0 z.A 7 rfl rfl) q16 q19 (@Tropic.Mag.rootMark q6 q20)) _ (@Tropic.Mag.weak q6 q8 q20 q20 q3 _ (Tropic.spot_intro q6 q8 1 q3 7 rfl rfl) q7 _ (Tropic.spot_intro q6 q8 4 q7 7 rfl rfl) q24
                            (@Tropic.Step.cmp_z q6 q20 q3 _ q1) (@Tropic.Mag.rootMark q6 q20))) (@Tropic.checked q6 q8 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q25 :) :); have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                            (Tropic.spot_intro q6 q8 4 q7 7 rfl rfl) q26 :); have q30 := (fun (q22 : ¬Tropic.Cmp q6 q20 q3 (Batch.depth x)) => have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 4)) q27 (Tropic.Pack.spot
                            (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q21 q22) :); (Tropic.Lin.finish q6 q8 false q3 false (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro q6 q8 1 q3 7 rfl rfl) (Tropic.Pack.plus
                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 7 4)) (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q28) 0 (@Tropic.checked q6 q8 _ 7 rfl rfl) (Tropic.Step.cmp_z q6 q20 q3 z.A q1) :) :); have q31 := (Tropic.Step.cmp_link _ _ _ _
                            (Classical.byContradiction q30) (Tropic.Step.cmp_z q6 q20 q3 z.A q1) :); have q32 := (Tropic.Mag.weak _ _ _ q20 _ _ q21 _ _ (Tropic.spot_intro q6 q8 0 z.A 7 rfl rfl) (depth h) q31 (Tropic.Mag.rootMark q6 q20) :);
                            have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q8 1 q3 7 rfl rfl) _ _ q21 (Classical.byContradiction q30) (Tropic.Step.cmp_z q6 q20 q3 z.A q1) (Tropic.Mag.rootMark q6 q20) :);
                            have q35 := (Tropic.Mag.forceOut _ _ _ q20 _ _ (Tropic.spot_intro q6 q8 0 z.A 7 rfl rfl) _ _ (Tropic.spot_intro q6 q8 1 q3 7 rfl rfl) q1 (Tropic.Step.cmp_link _ q20 _ _ q16 q19) _
                            (Tropic.Mag.plus _ _ _ _ q32 _ q33) q34 :); (Tropic.Mag.finish _ _ q35 :)
                          exact Classical.byContradiction q36))

end Ready

def cutting (x : Batch (prod a b)) (w : Oracle.Worlds) :=
  Transfer.Prog.readProp ((_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C) (Shape.prod (delta% (delta% ρ.1).2)
    (delta% ρ.2))) × Oracle.World) (fun ρ => Pick.Cut (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% ρ.1).2) ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).reader.table (delta% ρ.2))) (Transfer.Prog.push
    ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C) (Shape.prod (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ =>
    Oracle.World) Oracle.Worlds (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C) (Shape.prod
    (delta% (delta% ρ.1).2) (delta% ρ.2))) (batches (prod a b)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (Input.shapes z) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (delta% b.1)) x) w)

theorem cut_on (h : x.Ready) : On z x.cutting := by
  unfold On
  (suffices q0 : ∀ (F : Frame) (capture capture_1 : Shape F.g) {x : Bundle (Catalog.tokens F.C) (Shape.prod capture capture_1)}, Inv.Palette.GoodFork F.toPalette
     (Pick.fork F x) → ∃ t, Requested F.book t ∧ ∀ (w : Oracle.World), Inv.Palette.Holds F.extra (F.reader.table w) (F.reader.fee w) t → Pick.Cut F x (F.reader.table w) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q72 := fun (q1 : ShelfModel.Stage) => have q70 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q68 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q66 := (fun
        (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q6.run i))).g) (q8 : Rep q6.stage a.val q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run i)))
        (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q9 :); have q64 := (fun (q11 : Reidx q6.stage) (q12 : (i : ShelfModel.Sample) → Shape
        (q2 (q4.run (q6.run (q11.run i)))).g) (q13 : Rep q11.stage b.val q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q11.run i))))
        (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q7 (q11.run i)) q14
        (@Rep.reidx _ _ _ a.val q7 q8 q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes z) _ b.val _ q12 q15 q13 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
        (Input.pairShape._proof_1 z a.val b.val) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ ((prod a b).val) _ (fun i => Shape.prod (q7 (q11.run i)) (q12 i)) q14 q17 :);
        have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q18 :); have q62 := (fun (q20 : Reidx q11.stage) (q21 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q6.run (q11.run
        (q20.run i))))).C) (Shape.prod (q7 (q11.run (q20.run i))) (q12 (q20.run i)))) (q22 : Rep q20.stage x q21) => have q23 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q11) q20 :); have q24 := (Transfer.Prog.models_push _
        (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q11.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _
        (fun i => q7 (q11.run (q20.run i))) q24 (Rep.reidx (@Rep.reidx _ _ _ a.val q7 q8 q11) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes z) _ b.val _ (fun i => q12 (q20.run i)) q25
        (Rep.reidx q13 q20) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) (batches (prod a b)) _ x _ q21 q26 q22 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Inv.Palette.GoodFork ρ.1.1.1.2.toPalette (Pick.fork ρ.1.1.1.2 ρ.2)) _ _ q27 :); have q60 := (fun (q29 : Reidx q20.stage) (q30 : ∀ (i : ShelfModel.Sample), Inv.Palette.GoodFork (q2 (q4.run (q6.run (q11.run (q20.run
        (q29.run i)))))).toPalette (Pick.fork (q2 (q4.run (q6.run (q11.run (q20.run (q29.run i)))))) (q21 (q29.run i)))) => have q55 := (fun (q31 : Obj.El (Input.Tickets z)) (q32 : Reidx q29.stage)
        (q33 : (i : ShelfModel.Sample) → Inv.Palette.Ticket (q2 (q4.run (q6.run (q11.run (q20.run (q29.run (q32.run i))))))).toPalette) (q34 : Rep q32.stage q31 q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q11.run (q20.run (q29.run (q32.run i))))))) (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q23 q29) q32) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Inv.Palette.Ticket ρ.2.toPalette) (Input.Tickets z) _ q31 _ q33 q35 q34 :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => Requested ρ.1.2.book ρ.2) _ _ q36 :); have q52 := (fun
        (q38 : Obj.El Oracle.Worlds) (q39 : Reidx q32.stage) (q40 : ShelfModel.Sample → Oracle.World) (q41 : Rep q39.stage q38 q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
        (q6.run (q11.run (q20.run (q29.run (q32.run (q39.run i)))))))) (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q23 q29) q32) q39) :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ q38 _ q40 q42 q41 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Inv.Palette.Ticket ρ.1.2.toPalette) (Input.Tickets z) _ q31 _ (fun i => q33
        (q39.run i)) q43 (@Rep.reidx _ _ _ q31 q33 q34 q39) :); have q45 := (Transfer.Prog.tr_readProp _ (fun ρ => Inv.Palette.Holds ρ.1.1.2.extra (ρ.1.1.2.reader.table ρ.1.2) (ρ.1.1.2.reader.fee ρ.1.2) ρ.2) _ _ q44 :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q7 (q11.run (q20.run (q29.run (q32.run (q39.run i)))))) q42 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val _
        (@Rep.reidx _ _ _ a.val _ (Rep.reidx (@Rep.reidx _ _ _ a.val q7 q8 q11) q20) q29) q32) q39) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes z) _ b.val _ (fun i => q12 (q20.run (q29.run (q32.run
        (q39.run i))))) q46 (@Rep.reidx _ _ _ b.val _ (@Rep.reidx _ _ _ b.val _ (@Rep.reidx _ _ _ b.val _ (Rep.reidx q13 q20) q29) q32) q39) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C)
        (Shape.prod ρ.1.2 ρ.2)) (batches (prod a b)) _ x _ (fun i => q21 (q29.run (q32.run (q39.run i)))) q47 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q21 q22 q29) q32) q39) :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ q38 _ q40 q48 q41 :); have q50 := (Transfer.Prog.tr_readProp _ (fun ρ => Pick.Cut ρ.1.1.1.1.2 ρ.1.2 (ρ.1.1.1.1.2.reader.table ρ.2)) _ _ q49 :);
        (Transfer.tr_arrow (Input.Done z q31 q38) (cutting x q38) _ _ q45 q50 :) :); have q53 := (Transfer.tr_all _ _ (fun w => Input.Done z q31 w → cutting x w) (fun i w => Inv.Palette.Holds (q2 (q4.run (q6.run (q11.run (q20.run (q29.run
        (q32.run i))))))).extra ((q2 (q4.run (q6.run (q11.run (q20.run (q29.run (q32.run i))))))).reader.table w) ((q2 (q4.run (q6.run (q11.run (q20.run (q29.run (q32.run i))))))).reader.fee w) (q33 i) → Pick.Cut (q2 (q4.run (q6.run
        (q11.run (q20.run (q29.run (q32.run i))))))) (q21 (q29.run (q32.run i))) ((q2 (q4.run (q6.run (q11.run (q20.run (q29.run (q32.run i))))))).reader.table w)) (@Transfer.tr_std q32.stage Type Oracle.World) q52 :); (Transfer.tr_and
        (Input.Needs z q31) _ _ _ q37 q53 :) :); have q56 := (Transfer.tr_ex (Input.Tickets z) _ (fun t => Input.Needs z t ∧ ∀ (w : Obj.El Oracle.Worlds), Input.Done z t w → cutting x w) (fun i t => Requested (q2 (q4.run (q6.run (q11.run
        (q20.run (q29.run i)))))).book t ∧ ∀ (w : Oracle.World), Inv.Palette.Holds (q2 (q4.run (q6.run (q11.run (q20.run (q29.run i)))))).extra ((q2 (q4.run (q6.run (q11.run (q20.run (q29.run i)))))).reader.table w) ((q2 (q4.run (q6.run
        (q11.run (q20.run (q29.run i)))))).reader.fee w) t → Pick.Cut (q2 (q4.run (q6.run (q11.run (q20.run (q29.run i)))))) (q21 (q29.run i)) ((q2 (q4.run (q6.run (q11.run (q20.run (q29.run i)))))).reader.table w))
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ q23 q29))) q55 :); have q58 := (fun (q57 : ShelfModel.Sample) => q0 _ _ _
        (q30 q57) :); (Transfer.doneBase q29.stage _ (Transfer.finish _ _ q56 q58) :) :); (Transfer.dischargeProof _ _ _ (Ready.goodPick h) _ q28 q60 :) :); (Transfer.discharge _ _ (batches (prod a b)) _ _ q19 q62 :) :);
        (Transfer.discharge _ _ (Input.shapes z) _ _ q10 q64 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q66 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q70 :)
      exact Transfer.doneClose _ _ q72); clear x cut_on h; intro F capture capture x g)
  exact ⟨.cut _ g,trivial,fun w => Pick.cut _ _ (F.reader.blanket w).toInvariant⟩

end Batch

def slack (a : z.Reg) := z.M⁻¹ + z.sz a / z.Gbig

theorem reads_slack {ω : Oracle.Eye} {r s : Oracle.Read} {x y : z.G.R}
    {p : Oracle.Worlds → Prop} (hr : Reads z ω r x) (hs : Reads z ω s y) (hp : On z p)
    (a : z.Reg) (h : ∀ w, p w → r w ≤ s w + slack a) : x ≤ y := by
  unfold slack at h
  exact hr.ale hs hp fun w e => by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 := Scale.v z.G
                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                    let q6 := Tropic.Step.two q5
                                    let q7 := max (ieval r w - ieval s w) 0
                                    let q8 := Input.Gbig z
                                    let q9 := Input.sz z a / q8
                                    let q10 := Tropic.Step.one q5
                                    have q11 := @Iff.mp _ (¬Tropic.Cmp q5 q2 q8 q10) (@Iff.refl _) (And.left (@And.right _ _ (@Input.g_size z)))
                                    have q14 := fun (q12 : Tropic.Good q5 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q12)
                                    let q17 := Tropic.Op.sub q5 (ieval r w) (ieval s w + ((Input.M z)⁻¹ + q9))
                                    let q18 := Tropic.Op.inv q5 q8
                                    let q19 := Tropic.Op.sub q5 q7 (ieval r w - ieval s w)
                                    let q20 : (Tropic.Basis q5) := { base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q7) (Tropic.fork q5 2 (fun h => q17) fun h => q10))
                                                                       (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q8) fun h => q18) (Tropic.fork q5 6 (fun h => Input.sz z a) (Tropic.fork q5 7 (fun h => ieval r w - ieval s w) fun h =>
                                                                       ieval s w)))) (Tropic.fork q5 12 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => ieval r w) fun h => q19) (Tropic.fork q5 11 (fun h => Tropic.Op.sub q5 q7
                                      (Tropic.Step.zero q5)) fun h => Tropic.Step.zero q5)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => (Input.M z)⁻¹) fun h => (Input.M z)⁻¹ + q9) (Tropic.fork q5 15 (fun h =>
                                      ieval s w + ((Input.M z)⁻¹ + q9)) (Tropic.fork q5 16 (fun h => Input.M z) fun h => Tropic.Op.sub q5 q8 (Input.M z))))) }
                                    have q22 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q20 4 q8 25 rfl rfl) _ _ (Tropic.spot_intro q5 q20 5 q18 25 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q11)
                                    have q23 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q22)
                                    have q25 := Tropic.spot_intro q5 q20 6 (Input.sz z a) 25 rfl rfl
                                    have q36 := Tropic.checked q5 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 5)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))))))) 25 rfl rfl
                                    have q40 := Tropic.spot_intro q5 q20 7 (ieval r w - ieval s w) 25 rfl rfl
                                    have q41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q20 10 q19 25 rfl rfl) _ _ q40 _ _ (Tropic.spot_intro q5 q20 1 q7 25 rfl rfl) (Tropic.Op.subRow q5 q7 (ieval r w - ieval s w))
                                    have q42 := Tropic.Lin.rzPlus _ _ _ q41 _ (@Tropic.Lin.rzNeg q5 q20 _ (@Tropic.Lin.radd q5 q20 _ _ (@Tropic.spot_intro q5 q20 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q20 12 _ 25 rfl rfl) q7 _
                                      (Tropic.spot_intro q5 q20 1 q7 25 rfl rfl) (@Tropic.Op.subRow q5 q7 _)))
                                    have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q20 _ (@Tropic.Lin.radd q5 q20 _ _ (@Tropic.spot_intro q5 q20 7 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q20 8 _ 25 rfl rfl) _ _
                                      (@Tropic.spot_intro q5 q20 9 _ 25 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ q42
                                    have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q20 _ _ (@Tropic.spot_intro q5 q20 13 _ 25 rfl rfl) q9 _ (Tropic.spot_intro q5 q20 0 q9 25 rfl rfl) _ _
                                      (@Tropic.spot_intro q5 q20 14 _ 25 rfl rfl) rfl) _ (@Tropic.Lin.rzPlus q5 q20 _ (@Tropic.Lin.radd q5 q20 _ _ (@Tropic.spot_intro q5 q20 8 _ 25 rfl rfl) _ _
                                      (@Tropic.spot_intro q5 q20 14 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q20 15 _ 25 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 q20 q17 _ (Tropic.spot_intro q5 q20 2 q17 25 rfl rfl) _ _
                                      (@Tropic.spot_intro q5 q20 15 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q20 9 _ 25 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                                    have q45 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzPlus _ _ _ q43 _ q44)
                                    have q46 := Tropic.spot_intro q5 q20 12 (Tropic.Step.zero q5) 25 rfl rfl
                                    have q47 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
                                    have q48 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ q46 (Tropic.Step.of_zero _ _ false q47)
                                    have q50 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q5 q20 _ (@Tropic.Lin.radd q5 q20 _ _ (@Tropic.spot_intro q5 q20 11 _ 25 rfl rfl) _ _ q46 q7 _ (Tropic.spot_intro q5 q20 1 q7 25 rfl rfl)
                                      (@Tropic.Op.subRow q5 q7 _)))
                                    have q59 := Tropic.spot_intro q5 q20 13 ((Input.M z)⁻¹) 25 rfl rfl
                                    have q62 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q20 3 q10 25 rfl rfl)
                                    have q63 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q2 _ q62) 2
                                    have q64 := Tropic.spot_intro q5 q20 16 (Input.M z) 25 rfl rfl
                                    have q66 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q8 (Input.M z))) (Tropic.Op.leSub q5 q8 (Input.M z)) (And.right (@And.right _ _ (@Input.g_size z)))
                                    have q67 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q5 q20 17 _ 25 rfl rfl) q66
                                    have q71 := Iff.mpr (Tropic.Step.inv_good q5 q8 q18 rfl true false) (@And.left _ _ (@Input.g_size z))
                                    have q74 := fun (q70 : Tropic.Good q5 true true q8) => have q72 := (Iff.mpr (Tropic.Step.inv_good q5 q8 q18 rfl true true) q70 :); have q73 := (Iff.mp (Tropic.Step.inv_good q5 q8 q18 rfl false false)
                                      (Tropic.Step.sign_zero _ _ q71 q72) :); (Tropic.Step.cmp_z _ _ _ _ q11 q73 :)
                                    have q76 := fun (q65 : ¬Tropic.Promo q5 true q8 (Input.M z)) => have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q64 q65)
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 17))) q67 :); have q69 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q20 _ q8 _ (@Tropic.Lin.radd q5 q20 _ _
                                      (@Tropic.spot_intro q5 q20 17 _ 25 rfl rfl) _ _ q64 q8 _ (Tropic.spot_intro q5 q20 4 q8 25 rfl rfl) (@Tropic.Op.subRow q5 q8 _))) _ q68 :);
                                      (Tropic.Lin.finish q5 q20 true q8 true (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.spot_intro q5 q20 4 q8 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 25 17)) (Tropic.Pack.spot (Nat.pow 25 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16))) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 25 17))))) q69 0 (@Tropic.checked q5 q20 _ 25 rfl rfl) q74 :)
                                    have q77 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q76)
                                    have q78 := Tropic.Step.cmp_link _ q6 _ _ q77 (Tropic.Step.cmp_z _ _ _ _ q11)
                                    have q79 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q64 _ _ q59 rfl q78)
                                    have q80 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q20 4 q8 25 rfl rfl) _ _ q64 q77 (Tropic.Step.cmp_z _ _ _ _ q11) (Tropic.Mag.twoMark q5 q2)
                                    have q82 := Tropic.Mag.ofUnit _ _ q2 _ q79
                                    have q89 := fun (q87 : Tropic.Good q5 false false (Input.M z)⁻¹) => Tropic.Step.cmp_link _ q6 _ _ q77 (Tropic.Step.cmp_z _ _ _ _ q11) (@Iff.mp _ _ (@Tropic.Step.inv_good q5 _ _ rfl _ _) q87)
                                    have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q20 _ (@Tropic.Lin.radd q5 q20 _ _ (@Tropic.spot_intro q5 q20 8 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q20 14 _ 25 rfl rfl) _ _
                                      (@Tropic.spot_intro q5 q20 15 _ 25 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q5 q20 _ (@Tropic.Lin.radd q5 q20 q17 _ (Tropic.spot_intro q5 q20 2 q17 25 rfl rfl) _ _
                                      (@Tropic.spot_intro q5 q20 15 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q20 9 _ 25 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                                    have q92 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q20 _ (@Tropic.Lin.radd q5 q20 _ _ q59 q9 _ (Tropic.spot_intro q5 q20 0 q9 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q20 14 _ 25 rfl rfl) rfl)) _ q91
                                    have q93 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q20 _ (@Tropic.Lin.radd q5 q20 _ _ q40 _ _ (@Tropic.spot_intro q5 q20 8 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q20 9 _ 25 rfl rfl)
                                      (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.rzNeg q5 q20 _ q41)) _ q92
                                    have q112 := Tropic.Op.maxY q5 (ieval r w - ieval s w) (Tropic.Step.zero q5)
                                    have q113 := Tropic.Lin.ofGood _ _ true q17 false _ _ (@Tropic.spot_intro q5 q20 11 _ 25 rfl rfl) q112
                                    have q117 := @Iff.mp _ (Tropic.Good q5 true true q17) (@Tropic.Op.leSub q5 _ _) (h _ e)
                                    have q124 := fun (q1 : ¬AlmostLE q2 (ieval r w) (ieval s w)) => have q16 := (fun (q15 : ¬Tropic.Cmp q5 q2 q10 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q15) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _
                                      (Tropic.spot_intro q5 q20 3 q10 25 rfl rfl) _ _ (Tropic.spot_intro q5 q20 1 q7 25 rfl rfl) (Classical.byContradiction q16) q14 (Tropic.Mag.rootMark q5 q2) :); have q24 := (Tropic.Mag.plus _ _ _ _
                                      (@Tropic.Mag.ofUnit q5 _ q2 _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 3 q10 25 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q21 _ q23) :); have q26 := (Tropic.Step.cmp_link _ _ _ _
                                      (Classical.byContradiction q16) q14 :); have q38 := (fun (q3 : Tropic.Cmp q5 q6 q7 q9) => have q27 := (Tropic.Mag.ofMul _ _ _ _ q25 _ _ (Tropic.spot_intro q5 q20 5 q18 25 rfl rfl) _ _
                                      (Tropic.spot_intro q5 q20 0 q9 25 rfl rfl) (Tropic.Op.divRow q5 (Input.sz z a) q8) (Tropic.Step.cmp_link _ _ _ _ q3 q26) :); have q30 := (fun (q28 : Tropic.Good q5 false false (Input.sz z a)) =>
                                      have q29 := (Tropic.Step.prod_left q5 (Input.sz z a) q18 q9 (Tropic.Op.divRow q5 (Input.sz z a) q8) q28 :); (Tropic.Step.cmp_link _ _ _ _ q3 q26 q29 :) :);
                                      have q31 := (Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q5 q20 3 q10 25 rfl rfl) (And.right (Input.sz_mod z a)) q30 (Tropic.Mag.rootMark q5 q2) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _
                                      (Tropic.spot_intro q5 q20 1 q7 25 rfl rfl) _ _ (Tropic.spot_intro q5 q20 0 q9 25 rfl rfl) q3 q26 (Tropic.Mag.twoMark q5 q2) :); have q33 := (Tropic.Mag.ofUnit _ _ q2 _ q27 :);
                                      have q34 := (Tropic.Mag.plus _ _ _ _ q31 _ q32 :); have q35 := (Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.plus _ _ _ _ q33 _ q34) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                      (Tropic.spot_intro q5 q20 3 q10 25 rfl rfl) _ _ (Tropic.spot_intro q5 q20 4 q8 25 rfl rfl) q11 q14 _ q35 q36 :); (Tropic.Mag.finish _ _ q37 :) :); have q55 := (fun
                                      (q49 : ¬Tropic.Good q5 false false q19) => have q51 := (Tropic.Op.maxComp q5 (ieval r w - ieval s w) (Tropic.Step.zero q5) q49 :); have q52 := (Tropic.Lin.ofGood _ _ false q7 false _ _
                                      (@Tropic.spot_intro q5 q20 11 _ 25 rfl rfl) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Lin.ofGood _ _ false q7 false _ _ q46 rfl) (Tropic.Pack.spot
                                      (Nat.pow 25 11)) q52 :); (Tropic.Lin.finish q5 q20 false q7 false (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.spot_intro q5 q20 1 q7 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12))
                                      (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q53) 0 (@Tropic.checked q5 q20 _ 25 rfl rfl) q26 :) :); have q56 := (Tropic.Step.of_zero _ _ true
                                      (Classical.byContradiction q55) :); have q57 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q5 q20 10 q19 25 rfl rfl) q56 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                      (Nat.pow 25 12)) q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) q57 :); have q86 := (fun (q61 : Tropic.Cmp q5 q6 q7 (Input.M z)⁻¹) => have q81 := (Tropic.Mag.weak _ _ _ _ _ _
                                      (Tropic.spot_intro q5 q20 1 q7 25 rfl rfl) _ _ q59 q61 q26 (Tropic.Mag.twoMark q5 q2) :); have q83 := (Tropic.Mag.plus _ _ _ _ q80 _ q81 :); have q84 := (Tropic.Mag.plus _ _ _ _
                                      (Tropic.Mag.plus _ _ _ _ q63 _ q21) _ (Tropic.Mag.plus _ _ _ _ q82 _ q83) :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q20 3 q10 25 rfl rfl) _ _
                                      (Tropic.spot_intro q5 q20 4 q8 25 rfl rfl) q11 q14 _ q84 (@Tropic.checked q5 q20 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q85 :) :); have q96 := (fun (q94 : Tropic.Cmp q5 q6 q7 q19) =>
                                      Tropic.Step.cmp_link _ _ _ _ q94 q26 (Classical.byContradiction q55) :); have q97 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q20 10 q19 25 rfl rfl) q96 :);
                                      have q98 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q93) (Tropic.Pack.spot (Nat.pow 25 10)) q97 :); have q99 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                      (Tropic.spot_intro q5 q20 0 q9 25 rfl rfl) q38 :); have q104 := (fun (q90 : ¬Tropic.Cmp q5 q6 q7 q17) => have q100 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                      (Tropic.spot_intro q5 q20 2 q17 25 rfl rfl) q90 :); have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 0)) q99 (Tropic.Pack.spot (Nat.pow 25 2)) q100 :);
                                      have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q59 q86) _ q101 :); (Tropic.Lin.finish q5 q20 false q7 false (Tropic.Pack.spot
                                      (Nat.pow 25 1)) (Tropic.spot_intro q5 q20 1 q7 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7))
                                      (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot
                                      (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot
                                      (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot
                                      (Nat.pow 25 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 15)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))))))) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
                                      (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Lin.plus _ _ _ _ _ q98 _ q102) 0 (@Tropic.checked q5 q20 _ 25 rfl rfl) q26 :) :); have q105 := (Tropic.Mag.weak _ _ _ _ _ _
                                      (Tropic.spot_intro q5 q20 1 q7 25 rfl rfl) _ _ (Tropic.spot_intro q5 q20 2 q17 25 rfl rfl) (Classical.byContradiction q104) q26 (Tropic.Mag.rootMark q5 q6) :); have q106 := (Tropic.Step.cmp_link _ _ _ _
                                      (Classical.byContradiction q104) q26 :); have q109 := (fun (q60 : Tropic.Cmp q5 q6 q17 (Input.M z)⁻¹) => have q107 := (Tropic.Mag.weak _ _ _ _ _ _
                                      (Tropic.spot_intro q5 q20 2 q17 25 rfl rfl) _ _ q59 q60 q106 (Tropic.Mag.rootMark q5 q6) :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ q59 _ _ (Tropic.spot_intro q5 q20 1 q7 25 rfl rfl) q86 q89 _
                                      (Tropic.Mag.plus _ _ _ _ q105 _ q107) (@Tropic.checked q5 q20 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q108 :) :); have q119 := (fun (q116 : Tropic.Good q5 true false q17) =>
                                      Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q104) q26 (Tropic.Step.sign_zero _ _ q116 q117) :); have q121 := (fun (q39 : ¬Tropic.Cmp q5 q6 q17 q9) =>
                                      have q110 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q20 0 q9 25 rfl rfl) q39 :); have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))
                                      (Tropic.Lin.ofSmall _ _ true _ true _ _ q59 q109) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q110 :); have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 11)) q113 _ q111 :);
                                      have q115 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q45 _ q58) _ q114 :); (Tropic.Lin.finish q5 q20 true q17 false (Tropic.Pack.spot (Nat.pow 25 2))
                                      (Tropic.spot_intro q5 q20 2 q17 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10))
                                      (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot
                                      (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 0)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 25 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))))))
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.plus (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))))) q115 0 (@Tropic.checked q5 q20 _ 25 rfl rfl) q119 :) :); have q122 := (Tropic.Step.cmp_link _ _ _ _
                                      (Classical.byContradiction q121) q106 :); have q123 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 25 rfl rfl) q38 q122 _
                                      (@Tropic.Mag.plus q5 q20 q6 _ q105 _ (@Tropic.Mag.weak q5 q20 q6 q6 q17 _ (Tropic.spot_intro q5 q20 2 q17 25 rfl rfl) q9 _ (Tropic.spot_intro q5 q20 0 q9 25 rfl rfl)
                                      (Classical.byContradiction q121) q106 (Tropic.Mag.rootMark q5 q6))) (@Tropic.checked q5 q20 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q123 :)
                                    exact Classical.byContradiction q124)

theorem reads_exact {ω : Oracle.Eye} {r s : Oracle.Read} {x y : z.G.R}
    {p : Oracle.Worlds → Prop} (hr : Reads z ω r x) (hs : Reads z ω s y) (hp : On z p)
    (h : ∀ w, p w → |r w - s w| ≤ z.M⁻¹) : x = y :=
  hr.aeq hs hp fun w e => by (set_option backward.isDefEq.respectTransparency false in
                              let q2 := Scale.v z.G
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              let q5 := Input.Gbig z
                              let q6 := Tropic.Step.one q4
                              have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q2 q5 q6) (@Iff.refl _) (And.left (@And.right _ _ (@Input.g_size z)))
                              have q10 := fun (q8 : Tropic.Good q4 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                              let q11 := ieval r w - ieval s w
                              let q12 := |ieval r w - ieval s w|
                              let q13 := Tropic.Op.sub q4 q12 (Input.M z)⁻¹
                              let q14 := Tropic.Op.sub q4 q12 (Tropic.Op.neg q4 q11)
                              let q15 : (Tropic.Basis q4) := { base := 23, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => q11)) (Tropic.fork q4 3 (fun h => Input.M z)
                                                                 (Tropic.fork q4 4 (fun h => (Input.M z)⁻¹) fun h => q13))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q5 (Input.M z)) (Tropic.fork q4 7 (fun h =>
                                Tropic.Op.neg q4 q11) fun h => Tropic.Step.zero q4)) (Tropic.fork q4 9 (fun h => q14) (Tropic.fork q4 10 (fun h => q12) fun h => Tropic.Op.sub q4 q12 q11))) }
                              have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q15 0 q6 23 rfl rfl)
                              have q17 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q2 _ q16) 2
                              have q21 := Tropic.spot_intro q4 q15 3 (Input.M z) 23 rfl rfl
                              have q22 := Tropic.spot_intro q4 q15 4 ((Input.M z)⁻¹) 23 rfl rfl
                              have q24 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q5 (Input.M z))) (Tropic.Op.leSub q4 q5 (Input.M z)) (And.right (@And.right _ _ (@Input.g_size z)))
                              have q25 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro q4 q15 6 _ 23 rfl rfl) q24
                              have q30 := fun (q28 : Tropic.Good q4 true true q5) => have q29 := (Tropic.Step.sign_zero q4 q5 (@And.left _ _ (@Input.g_size z)) q28 :); (Tropic.Step.cmp_z _ _ _ _ q7 q29 :)
                              have q32 := fun (q23 : ¬Tropic.Promo q4 true q5 (Input.M z)) => have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q21 q23)
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q25 :); have q27 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q15 _ q5 _ (@Tropic.Lin.radd q4 q15 _ _
                                (@Tropic.spot_intro q4 q15 6 _ 23 rfl rfl) _ _ q21 q5 _ (Tropic.spot_intro q4 q15 1 q5 23 rfl rfl) (@Tropic.Op.subRow q4 q5 _))) _ q26 :);
                                (Tropic.Lin.finish q4 q15 true q5 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q4 q15 1 q5 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6))
                                   (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 23 6))))) q27 0 (@Tropic.checked q4 q15 _ 23 rfl rfl) q30 :)
                              have q33 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q32)
                              let q34 := Tropic.Step.two q4
                              have q35 := Tropic.Step.cmp_link _ q34 _ _ q33 (Tropic.Step.cmp_z _ _ _ _ q7)
                              have q36 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q21 _ _ q22 rfl q35)
                              have q37 := Tropic.Mag.ofUnit _ _ q2 _ q36
                              have q39 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q4 q15 1 q5 23 rfl rfl) _ _ q21 q33 (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q4 q2)
                              have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q15 q14 _ (@Tropic.spot_intro q4 q15 9 q14 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 7 _ 23 rfl rfl) q12 _ (@Tropic.spot_intro q4 q15 10 q12 23 rfl rfl)
                                (@Tropic.Op.subRow q4 q12 _)) _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 q13 _ (Tropic.spot_intro q4 q15 5 q13 23 rfl rfl) _ _ q22 q12 _ (@Tropic.spot_intro q4 q15 10 q12 23 rfl rfl)
                                (@Tropic.Op.subRow q4 q12 _)))
                              have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 7 _ 23 rfl rfl) q11 _ (Tropic.spot_intro q4 q15 2 q11 23 rfl rfl) _ _
                                (@Tropic.spot_intro q4 q15 8 _ 23 rfl rfl) (@Tropic.Op.negRow q4 q11))) _ q41
                              have q43 := Tropic.spot_intro q4 q15 8 (Tropic.Step.zero q4) 23 rfl rfl
                              have q44 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q11 _ q42) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Lin.ofGood _ _ false q11 true _ _ q43 rfl)
                              have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 7 _ 23 rfl rfl) q11 _ (Tropic.spot_intro q4 q15 2 q11 23 rfl rfl) _ _ q43 (@Tropic.Op.negRow q4 q11)) _
                                (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 11 _ 23 rfl rfl) q11 _ (Tropic.spot_intro q4 q15 2 q11 23 rfl rfl) q12 _ (@Tropic.spot_intro q4 q15 10 q12 23 rfl rfl)
                                (@Tropic.Op.subRow q4 q12 q11)))
                              have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 q14 _ (Tropic.spot_intro q4 q15 9 q14 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 7 _ 23 rfl rfl) q12 _
                                (@Tropic.spot_intro q4 q15 10 q12 23 rfl rfl) (@Tropic.Op.subRow q4 q12 _))) _ (@Tropic.Lin.rzTimes q4 q15 _ (@Tropic.Lin.radd q4 q15 q13 _ (Tropic.spot_intro q4 q15 5 q13 23 rfl rfl) _ _ q22 q12 _
                                (@Tropic.spot_intro q4 q15 10 q12 23 rfl rfl) (@Tropic.Op.subRow q4 q12 _)) 2)
                              have q51 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q49 _ q50)
                              have q52 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
                              have q53 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ q43 (Tropic.Step.of_zero _ _ false q52)
                              have q54 := Tropic.Lin.plus _ _ _ _ _ q51 (Tropic.Pack.spot (Nat.pow 23 8)) q53
                              have q56 := @Iff.mp _ (Tropic.Good q4 true true q13) (Tropic.Op.leSub q4 q12 ((Input.M z)⁻¹)) (h _ e)
                              have q57 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q4 q15 5 q13 23 rfl rfl) q56
                              have q58 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q57 2
                              have q59 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q4 q15 11 _ 23 rfl rfl) (@Tropic.Op.maxX q4 q11 _)
                              have q82 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q4 q15 9 q14 23 rfl rfl) (@Tropic.Op.maxY q4 q11 _)
                              have q85 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q4 q15 11 _ 23 rfl rfl) (@Tropic.Op.maxX q4 q11 _)
                              have q87 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ q43 (Tropic.Step.of_zero _ _ false q52)
                              have q88 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q15 _ q13 _ (Tropic.Lin.rzPlus _ _ _ q49 _ q50)) (Tropic.Pack.spot (Nat.pow 23 8)) q87
                              have q97 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.swap
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))))) 23 rfl rfl
                              have q99 := fun (q1 : ¬AlmostEq q2 (ieval r w) (ieval s w)) => have q19 := (fun (q18 : ¬Tropic.Cmp q4 q2 q6 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _
                                (Tropic.spot_intro q4 q15 0 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 q11 23 rfl rfl) (Classical.byContradiction q19) q10 (Tropic.Mag.rootMark q4 q2) :); have q38 := (Tropic.Mag.plus _ _ _ _ q17 _
                                (Tropic.Mag.plus _ _ _ _ q20 _ q37) :); have q46 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q10 :); have q69 := (fun (q45 : Tropic.Cmp q4 q34 q11 q14) =>
                                have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 2 q11 23 rfl rfl) _ _ (Tropic.spot_intro q4 q15 9 q14 23 rfl rfl) q45 q46 (Tropic.Mag.twoMark q4 q2) :); have q63 := (fun
                                (q61 : Tropic.Good q4 true true q14) => have q62 := (Tropic.Step.sign_zero _ q14 (@Tropic.Op.maxY q4 q11 _) q61 :); (Tropic.Step.cmp_link _ _ _ _ q45 q46 q62 :) :); have q65 := (fun
                                (q48 : ¬Tropic.Cmp q4 q34 q14 (Input.M z)⁻¹) => have q55 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q22 q48) 2 :);
                                have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 11)) q59 _ (Tropic.Lin.plus _ _ _ _ _ q55 _ q58) :); (Tropic.Lin.finish q4 q15 true q14 true (Tropic.Pack.spot (Nat.pow 23 9))
                                (Tropic.spot_intro q4 q15 9 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot
                                (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 2)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 7)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 23 10)))) 2))) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 23 4))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q60) 0 (@Tropic.checked q4 q15 _ 23 rfl rfl) q63 :) :);
                                have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 9 q14 23 rfl rfl) _ _ q22 (Classical.byContradiction q65) (Tropic.Step.cmp_link _ _ _ _ q45 q46) (Tropic.Mag.twoMark q4 q2) :);
                                have q67 := (Tropic.Mag.plus _ _ _ _ q39 _ (Tropic.Mag.plus _ _ _ _ q47 _ q66) :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q6 23 rfl rfl) _ _
                                (Tropic.spot_intro q4 q15 1 q5 23 rfl rfl) q7 q10 _ (Tropic.Mag.plus _ _ _ _ q38 _ q67) (@Tropic.checked q4 q15 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :) :);
                                have q70 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q15 9 q14 23 rfl rfl) q69 :); have q74 := (fun (q71 : Tropic.Cmp q4 q34 q11 (Input.M z)⁻¹) => have q72 := (Tropic.Mag.plus _ _ _ _
                                (@Tropic.Mag.plus q4 q15 q2 _ q17 _ q20) _ (@Tropic.Mag.plus q4 q15 q2 _ q37 _ (@Tropic.Mag.plus q4 q15 q2 _ q39 _ (@Tropic.Mag.weak q4 q15 q2 q34 q11 _
                                (Tropic.spot_intro q4 q15 2 q11 23 rfl rfl) _ _ q22 q71 q46 (Tropic.Mag.twoMark q4 q2)))) :); have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q6 23 rfl rfl) _ _
                                (Tropic.spot_intro q4 q15 1 q5 23 rfl rfl) q7 q10 _ q72 (@Tropic.checked q4 q15 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q73 :) :); have q79 := (fun (q40 : ¬Tropic.Cmp q4 q34 q11 q13) =>
                                have q75 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q15 5 q13 23 rfl rfl) q40 :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 4))
                                (Tropic.Lin.ofSmall _ _ false _ false _ _ q22 q74) (Tropic.Pack.spot (Nat.pow 23 5)) q75 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q70 _ q76 :);
                                (Tropic.Lin.finish q4 q15 false q11 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q4 q15 2 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q77) 0
                                (@Tropic.checked q4 q15 _ 23 rfl rfl) q46 :) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 2 q11 23 rfl rfl) _ _ (Tropic.spot_intro q4 q15 5 q13 23 rfl rfl)
                                (Classical.byContradiction q79) q46 (Tropic.Mag.twoMark q4 q2) :); have q91 := (fun (q89 : Tropic.Good q4 true false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q79) q46
                                (Tropic.Step.sign_zero _ _ q89 q56) :); have q93 := (fun (q81 : ¬Tropic.Cmp q4 q34 q13 (Input.M z)⁻¹) => have q83 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))
                                (Tropic.Lin.ofSmall _ _ true _ true _ _ q22 q81) 2 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q82 _ q83 :); have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                (Nat.pow 23 11)) q85 _ q84 :); (Tropic.Lin.finish q4 q15 true q13 false (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q4 q15 5 q13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.swap
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.times (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) 2))) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q88 _ q86) 1
                                (@Tropic.checked q4 q15 _ 23 rfl rfl) q91 :) :); have q94 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q79) q46 :); have q95 := (Tropic.Mag.weak _ _ _ _ _ _
                                (Tropic.spot_intro q4 q15 5 q13 23 rfl rfl) _ _ q22 (Classical.byContradiction q93) q94 (Tropic.Mag.twoMark q4 q2) :); have q96 := (Tropic.Mag.plus _ _ _ _ q39 _ (Tropic.Mag.plus _ _ _ _ q80 _ q95) :);
                                have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q5 23 rfl rfl) q7 q10 _ (Tropic.Mag.plus _ _ _ _ q38 _ q96) q97 :);
                                (Tropic.Mag.finish _ _ q98 :)
                              exact Classical.byContradiction q99)

namespace Batch
variable {x : Batch (prod a b)} (ω : Oracle.Eye)

theorem dim_split (h : x.Ready) :
    (x.sale ω h).dim =
      (x.low.batch.sale ω h.low).dim + (x.high.batch.sale ω h.high).dim := by
  refine reads_exact (dim_reads ..) ((dim_reads ..).add (dim_reads ..)) (cut_on h) ?_
  (suffices q0 : ∀ (capture : Frame), ∀ (x8 : Shape capture.g), ∀ (x9 : Shape capture.g), ∀ {x10 : Bundle (Catalog.tokens capture.C) (Shape.prod x8 x9)}, ∀ (w : Oracle.World), (Pick.Cut capture x10 (capture.reader.table w)) → @LE.le ℝ _
     (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ ((fun w => ∑ i, Db.rate (capture.reader.table w) ((Bundle.ctx x10).slot i)) w - ((fun w => ∑ i, Db.rate (capture.reader.table w) ((Bundle.ctx (Coin.batch
     (Pick.k capture x10))).slot i)) + fun w => ∑ i, Db.rate (capture.reader.table w) ((Bundle.ctx (Coin.batch (Pick.i capture x10))).slot i)) w)) ((Nat.cast capture.s.M)⁻¹) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := Input.shapes z
      let q20 := batches (prod a b)
      let q36 := fixed ℝ
      let q38 := stage (Stamp.batch (low x))
      let q39 := Stage.rateRead q38
      let q40 := stage (Stamp.batch (high x))
      let q41 := Stage.rateRead q40
      let q42 := q39 + q41
      let q57 := NSA.Arr Oracle.Worlds q36
      have q63 := @instAddElArrFixed._proof_1 Oracle.Worlds ℝ Real.instAdd q39 q41
      have q96 := fun (q64 : ShelfModel.Stage) => have q94 := (fun (q65 : ShelfModel.Sample → Frame) (q66 : Rep q64 z.f q65) => have q92 := (fun (q67 : Reidx q64) (q68 : (i : ShelfModel.Sample) → Shape (q65 (q67.run i)).g)
        (q69 : Rep q67.stage a.val q68) => have q90 := (fun (q70 : Reidx q67.stage) (q71 : (i : ShelfModel.Sample) → Shape (q65 (q67.run (q70.run i))).g) (q72 : Rep q70.stage b.val q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) (fixed Frame) _ z.f _ (fun i => q65 (q67.run (q70.run i))) (@Transfer.Prog.models_empty q70.stage) (Rep.reidx (Rep.reidx q66 q67) q70) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i =>
        q68 (q70.run i)) q73 (@Rep.reidx _ q7 _ a.val q68 q69 q70) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ q71 q74 q72 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _
        (Input.pairShape._proof_1 z a.val b.val) _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ ((prod a b).val) _ (fun i => Shape.prod (q68 (q70.run i)) (q71 i)) q73 q76 :);
        have q78 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q77 :); have q89 := (fun (q79 : Reidx q70.stage) (q80 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q65 (q67.run (q70.run
        (q79.run i)))).C) (Shape.prod (q68 (q70.run (q79.run i))) (q71 (q79.run i)))) (q81 : Rep q79.stage x q80) => have q82 := (Rep.reidx (Rep.reidx (Rep.reidx q66 q67) q70) q79 :); have q83 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) (fixed Frame) _ z.f _ (fun i => q65 (q67.run (q70.run (q79.run i)))) (@Transfer.Prog.models_empty q79.stage) q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q68 (q70.run
        (q79.run i))) q83 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q68 q69 q70) q79) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q71 (q79.run i)) q84 (Rep.reidx q72 q79) :);
        have q86 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q20 _ x _ q80 q85 q81 :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ q84 :);
        have q88 := (@Transfer.Prog.fits q79.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) (fun ρ => Coin ρ.1.1.1.2 ρ.1.1.2) (fun ρ =>
        Pick.k ρ.1.1.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q20 (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
        (fixed Frame) Transfer.Prog.empty z.f) a.val) b.val) x) (stamps a) (fun i => ⟨⟨⟨⟨PUnit.unit, q65 (q67.run (q70.run (q79.run i)))⟩, q68 (q70.run (q79.run i))⟩, q71 (q79.run i)⟩, q80 i⟩) q86 q87 :);
        (Transfer.doneBase q79.stage _ q88 :) :); (Transfer.discharge _ _ q20 _ _ q78 q89 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q64 _ _ z.f q65 q66 q67))) q90 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q64 _ _ _ _ (@Transfer.Prog.models_push q64 (PUnit.{1}) _ _ _ z.f _ q65
        (@Transfer.Prog.models_empty q64) q66)) q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64 (Type 2) Frame) q94 :)
      have q138 := fun (q105 : ShelfModel.Stage) => have q136 := (fun (q106 : ShelfModel.Sample → Frame) (q107 : Rep q105 z.f q106) => have q134 := (fun (q108 : Reidx q105) (q109 : (i : ShelfModel.Sample) → Shape (q106 (q108.run i)).g)
        (q110 : Rep q108.stage a.val q109) => have q132 := (fun (q111 : Reidx q108.stage) (q112 : (i : ShelfModel.Sample) → Shape (q106 (q108.run (q111.run i))).g) (q113 : Rep q111.stage b.val q112) =>
        have q114 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q106 (q108.run (q111.run i))) (@Transfer.Prog.models_empty q111.stage) (Rep.reidx (Rep.reidx q107 q108) q111) :);
        have q115 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q109 (q111.run i)) q114 (@Rep.reidx _ q7 _ a.val q109 q110 q111) :); have q116 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.2.g) q7 _ b.val _ q112 q115 q113 :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _
        ((prod a b).val) _ (fun i => Shape.prod (q109 (q111.run i)) (q112 i)) q114 q117 :); have q119 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q118 :); have q131 := (fun (q120 : Reidx q111.stage)
        (q121 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q106 (q108.run (q111.run (q120.run i)))).C) (Shape.prod (q109 (q111.run (q120.run i))) (q112 (q120.run i)))) (q122 : Rep q120.stage x q121) => have q123 := (Rep.reidx
        (Rep.reidx (Rep.reidx q107 q108) q111) q120 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q106 (q108.run (q111.run (q120.run i)))) (@Transfer.Prog.models_empty q120.stage) q123 :);
        have q125 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q109 (q111.run (q120.run i))) q124 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q109 q110 q111) q120) :);
        have q126 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q112 (q120.run i)) q125 (Rep.reidx q113 q120) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C)
        (Shape.prod ρ.1.2 ρ.2)) q20 _ x _ q121 q126 q122 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ (fun i => q112 (q120.run i)) q124 (Rep.reidx q113 q120) :);
        have q129 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ q128 :); have q130 := (@Transfer.Prog.fits q120.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle
        (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) (fun ρ => Coin ρ.1.1.1.2 ρ.1.2) (fun ρ => Pick.i ρ.1.1.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle
        (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q20 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) b.val) x) (stamps b) (fun i => ⟨⟨⟨⟨PUnit.unit, q106 (q108.run (q111.run (q120.run i)))⟩, q109 (q111.run (q120.run i))⟩, q112
        (q120.run i)⟩, q121 i⟩) q127 q129 :); (Transfer.doneBase q120.stage _ q130 :) :); (Transfer.discharge _ _ q20 _ _ q119 q131 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q105 _ _ z.f q106 q107 q108))) q132 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q105 _ _ _ _ (@Transfer.Prog.models_push q105
        (PUnit.{1}) _ _ _ z.f _ q106 (@Transfer.Prog.models_empty q105) q107)) q134 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q105 (Type 2) Frame) q136 :)
      have q175 := fun (q1 : ShelfModel.Stage) => have q173 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q171 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
        (q6 : Rep q4.stage a.val q5) => have q169 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q8.run i))).g) (q10 : Rep q8.stage b.val q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5
        (q8.run i)) q11 (@Rep.reidx _ q7 _ a.val q5 q6 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
        (Input.pairShape._proof_1 z a.val b.val) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ ((prod a b).val) _ (fun i => Shape.prod (q5 (q8.run i)) (q9 i)) q11 q14 :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q15 :); have q168 := (fun (q17 : Reidx q8.stage) (q18 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q8.run
        (q17.run i)))).C) (Shape.prod (q5 (q8.run (q17.run i))) (q9 (q17.run i)))) (q19 : Rep q17.stage x q18) =>
        have q162 : (∀ (q21 : Obj.El Oracle.Worlds), ∀ (q22 : Reidx q17.stage), ∀ (q23 : ShelfModel.Sample → Oracle.World), (Rep q22.stage q21 q23) → @Transfer.Tr q22.stage (cutting x q21 → Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ)
          (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q36 (Transfer.Prog.push Unit (fun ρ => ℝ) q36 Transfer.Prog.empty |ieval (Stage.rateRead (stage x)) q21 - ieval q42 q21|) (Input.M z)⁻¹)) (fun
          (i : ShelfModel.Sample) => (@Pick.Cut (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst ((_ : Unit) × Frame) (fun ρ => Shape ρ.snd.g) (@Sigma.fst ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) (fun ρ => Shape ρ.fst.snd.g) (@Sigma.fst
          ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ => Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst
          ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ => Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q17.run (q22.run i))))⟩, q5
          (q8.run (q17.run (q22.run i)))⟩, q9 (q17.run (q22.run i))⟩, q18 (q22.run i)⟩, q23 i⟩)))))) (@Sigma.snd ((_ : Unit) × Frame) (fun ρ => Shape ρ.snd.g) (@Sigma.fst ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) (fun ρ =>
          Shape ρ.fst.snd.g) (@Sigma.fst ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ => Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst
          ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ => Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q17.run (q22.run i))))⟩, q5
          (q8.run (q17.run (q22.run i)))⟩, q9 (q17.run (q22.run i))⟩, q18 (q22.run i)⟩, q23 i⟩))))) (@Sigma.snd ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) (fun ρ => Shape ρ.fst.snd.g) (@Sigma.fst
          ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ => Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst
          ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ => Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q17.run (q22.run i))))⟩, q5
          (q8.run (q17.run (q22.run i)))⟩, q9 (q17.run (q22.run i))⟩, q18 (q22.run i)⟩, q23 i⟩)))) (@Sigma.snd ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ => Bundle (Catalog.tokens ρ.fst.fst.snd.C)
          (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ => Oracle.World) (⟨⟨⟨⟨⟨(), q2
          (q4.run (q8.run (q17.run (q22.run i))))⟩, q5 (q8.run (q17.run (q22.run i)))⟩, q9 (q17.run (q22.run i))⟩, q18 (q22.run i)⟩, q23 i⟩))) (@Reader.table (@Frame.toPalette (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst
          ((_ : Unit) × Frame) (fun ρ => Shape ρ.snd.g) (@Sigma.fst ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) (fun ρ => Shape ρ.fst.snd.g) (@Sigma.fst ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ => Bundle
          (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ =>
          Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q17.run (q22.run i))))⟩, q5 (q8.run (q17.run (q22.run i)))⟩, q9 (q17.run (q22.run i))⟩, q18 (q22.run i)⟩, q23 i⟩))))))) (@Frame.extra (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst
          ((_ : Unit) × Frame) (fun ρ => Shape ρ.snd.g) (@Sigma.fst ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) (fun ρ => Shape ρ.fst.snd.g) (@Sigma.fst ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ => Bundle
          (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ =>
          Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q17.run (q22.run i))))⟩, q5 (q8.run (q17.run (q22.run i)))⟩, q9 (q17.run (q22.run i))⟩, q18 (q22.run i)⟩, q23 i⟩))))))) (@Frame.book (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst
          ((_ : Unit) × Frame) (fun ρ => Shape ρ.snd.g) (@Sigma.fst ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) (fun ρ => Shape ρ.fst.snd.g) (@Sigma.fst ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ => Bundle
          (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ =>
          Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q17.run (q22.run i))))⟩, q5 (q8.run (q17.run (q22.run i)))⟩, q9 (q17.run (q22.run i))⟩, q18 (q22.run i)⟩, q23 i⟩))))))) (@Frame.reader (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst
          ((_ : Unit) × Frame) (fun ρ => Shape ρ.snd.g) (@Sigma.fst ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) (fun ρ => Shape ρ.fst.snd.g) (@Sigma.fst ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ => Bundle
          (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ =>
          Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q17.run (q22.run i))))⟩, q5 (q8.run (q17.run (q22.run i)))⟩, q9 (q17.run (q22.run i))⟩, q18 (q22.run i)⟩, q23 i⟩))))))) (@Sigma.snd
          ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ => Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q17.run (q22.run i))))⟩, q5
          (q8.run (q17.run (q22.run i)))⟩, q9 (q17.run (q22.run i))⟩, q18 (q22.run i)⟩, q23 i⟩)))) → @LE.le ℝ _ (@Sigma.snd Unit (fun ρ => ℝ) (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), |∑ i_1, Db.rate ((q2 (q4.run (q8.run (q17.run
          (q22.run i))))).reader.table (q23 i)) ((Bundle.ctx (q18 (q22.run i))).slot i_1) - ((fun w => ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q17.run (q22.run i))))).reader.table w) ((Bundle.ctx (Coin.batch (Pick.k (q2 (q4.run (q8.run
          (q17.run (q22.run i))))) (q18 (q22.run i))))).slot i_1)) + fun w => ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q17.run (q22.run i))))).reader.table w) ((Bundle.ctx (Coin.batch (Pick.i (q2 (q4.run (q8.run (q17.run (q22.run i))))) (q18
          (q22.run i))))).slot i_1)) (q23 i)|⟩, (Nat.cast (q2 (q4.run (q8.run (q17.run (q22.run i))))).s.M)⁻¹⟩))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), |∑ i_1, Db.rate ((q2 (q4.run (q8.run (q17.run (q22.run i))))).reader.table
          (q23 i)) ((Bundle.ctx (q18 (q22.run i))).slot i_1) - ((fun w => ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q17.run (q22.run i))))).reader.table w) ((Bundle.ctx (Coin.batch (Pick.k (q2 (q4.run (q8.run (q17.run (q22.run i))))) (q18
          (q22.run i))))).slot i_1)) + fun w => ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q17.run (q22.run i))))).reader.table w) ((Bundle.ctx (Coin.batch (Pick.i (q2 (q4.run (q8.run (q17.run (q22.run i))))) (q18 (q22.run i))))).slot i_1))
          (q23 i)|⟩, (Nat.cast (q2 (q4.run (q8.run (q17.run (q22.run i))))).s.M)⁻¹⟩)))) := (fun (q21 : Obj.El Oracle.Worlds) (q22 : Reidx q17.stage) (q23 : ShelfModel.Sample → Oracle.World) (q24 : Rep q22.stage q21 q23) =>
        have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q17) q22 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q17.run (q22.run i)))))
        (@Transfer.Prog.models_empty q22.stage) q25 :); have q27 := (Rep.reidx (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q17) q22 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i =>
        q5 (q8.run (q17.run (q22.run i)))) q26 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q17.run (q22.run i))) q28 (@Rep.reidx _ q7 _ b.val _
        (@Rep.reidx _ q7 _ b.val q9 q10 q17) q22) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q20 _ x _ (fun i => q18 (q22.run i)) q29
        (@Rep.reidx _ q20 _ x q18 q19 q22) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ q21 _ q23 q30 q24 :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => Pick.Cut ρ.1.1.1.1.2 ρ.1.2
        (ρ.1.1.1.1.2.reader.table ρ.2)) _ _ q31 :); let q37 := (ieval (Stage.rateRead (stage x)) q21 :); let q43 := (ieval q42 q21 :); let q44 := (q37 - q43 :); have q49 := (fun (q33 : ShelfModel.Stage) => have q47 := (fun
        (q34 : ShelfModel.Sample → ℝ) (q35 : Rep q33 q44 q34) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q36 _ q44 _ q34 (@Transfer.Prog.models_empty q33) q35 :); have q46 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
        |ρ.2|) _ q36 _ q45 (@Transfer.tr_std q33 Type ℝ) :); (Transfer.doneBase q33 _ q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33 Type ℝ) q47 :) :); have q50 := (@ieval._proof_1 Oracle.Worlds q36 (Stage.rateRead
        (stage x)) q21 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _ q26 q27)
        (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val q9 q10 q17) q22)) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ ((prod a b).val) _ (fun i => Shape.prod (q5 (q8.run (q17.run (q22.run i)))) (q9 (q17.run
        (q22.run i)))) q26 q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q20 _ x _ (fun i => q18 (q22.run i)) q52 (@Rep.reidx _ q20 _ x q18 q19 q22) :);
        have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z (prod a b) x) _ q53 :); have q55 := (@Transfer.Prog.models_push q22.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q17.run (q22.run i))))⟩) (fun i => Bundle.ctx (q18 (q22.run i))) q26 q54 :);
        have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.rateRead._proof_1 z (stage x)) _ q55 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World)
        (@Transfer.Prog.models_empty q22.stage) (@Transfer.tr_std q22.stage Type Oracle.World) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q36 _ (fun i => ℝ) q58
        (@Transfer.tr_std q22.stage Type ℝ) :); have q60 := (@Transfer.Prog.models_push q22.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q57 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q36) (Stage.rateRead (stage x)) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w =>
        ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q17.run (q22.run i))))).reader.table w) ((Bundle.ctx (q18 (q22.run i))).slot i_1)) q59 q56 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q21 _ q23 q60 q24 :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q36 _ q37 _ (fun i => ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q17.run (q22.run i))))).reader.table (q23 i)) ((Bundle.ctx (q18 (q22.run i))).slot i_1))
        (@Transfer.Prog.models_empty q22.stage) (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q61) :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q96) _ q30 :); have q98 := (@Transfer.Prog.models_push q22.stage
        ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (stamps a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
        (fixed Frame) Transfer.Prog.empty z.f) a.val) (low x) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q17.run (q22.run i))))⟩, q5 (q8.run (q17.run (q22.run i)))⟩) (fun i => Pick.k (q2 (q4.run (q8.run (q17.run (q22.run i))))) (q18
        (q22.run i))) q28 q97 :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stamp.batch._proof_1 z a (low x)) _ q98 :); have q100 := (@Transfer.Prog.models_push q22.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) (Stamp.batch (low x))
        (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q17.run (q22.run i))))⟩, q5 (q8.run (q17.run (q22.run i)))⟩) (fun i => Coin.batch (Pick.k (q2 (q4.run (q8.run (q17.run (q22.run i))))) (q18 (q22.run i)))) q28 q99 :);
        have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a (Stamp.batch (low x))) _ q100 :); have q102 := (@Transfer.Prog.models_push q22.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
        (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q38 (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q17.run (q22.run i))))⟩) (fun i => Bundle.ctx (Coin.batch (Pick.k (q2 (q4.run (q8.run
        (q17.run (q22.run i))))) (q18 (q22.run i))))) q26 q101 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.rateRead._proof_1 z q38) _ q102 :); have q104 := (@Transfer.Prog.models_push q22.stage ((_ : PUnit.{1}) × Type)
        (fun ρ => ρ.2 → ℝ) q57 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q39 (fun i => ⟨PUnit.unit, Oracle.World⟩) (fun i w => ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q17.run
        (q22.run i))))).reader.table w) ((Bundle.ctx (Coin.batch (Pick.k (q2 (q4.run (q8.run (q17.run (q22.run i))))) (q18 (q22.run i))))).slot i_1)) q58 q103 :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q138) _ q30 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ (fun i => q9 (q17.run (q22.run i))) q26 (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val q9 q10 q17) q22) :);
        have q141 := (@Transfer.Prog.models_push q22.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (stamps b) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) b.val) (high x) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q17.run (q22.run i))))⟩, q9 (q17.run (q22.run i))⟩) (fun i => Pick.i (q2 (q4.run
        (q8.run (q17.run (q22.run i))))) (q18 (q22.run i))) q140 q139 :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stamp.batch._proof_1 z b (high x)) _ q141 :); have q143 := (@Transfer.Prog.models_push q22.stage
        ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches b) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
        (fixed Frame) Transfer.Prog.empty z.f) b.val) (Stamp.batch (high x)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q17.run (q22.run i))))⟩, q9 (q17.run (q22.run i))⟩) (fun i => Coin.batch (Pick.i (q2 (q4.run (q8.run (q17.run
        (q22.run i))))) (q18 (q22.run i)))) q140 q142 :); have q144 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z b (Stamp.batch (high x))) _ q143 :); have q145 := (@Transfer.Prog.models_push q22.stage ((_ : PUnit.{1}) × Frame)
        (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q40 (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q17.run (q22.run i))))⟩) (fun i =>
        Bundle.ctx (Coin.batch (Pick.i (q2 (q4.run (q8.run (q17.run (q22.run i))))) (q18 (q22.run i))))) q26 q144 :); have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.rateRead._proof_1 z q40) _ q145 :);
        have q147 := (@Transfer.Prog.models_push q22.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.2 → ℝ) q57 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) q57 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q39) q41 (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, fun w => ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q17.run (q22.run i))))).reader.table w) ((Bundle.ctx (Coin.batch (Pick.k (q2
        (q4.run (q8.run (q17.run (q22.run i))))) (q18 (q22.run i))))).slot i_1)⟩) (fun i w => ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q17.run (q22.run i))))).reader.table w) ((Bundle.ctx (Coin.batch (Pick.i (q2 (q4.run (q8.run (q17.run
        (q22.run i))))) (q18 (q22.run i))))).slot i_1)) q104 q146 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q57 _ q42 _ (fun i => (fun w => ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q17.run
        (q22.run i))))).reader.table w) ((Bundle.ctx (Coin.batch (Pick.k (q2 (q4.run (q8.run (q17.run (q22.run i))))) (q18 (q22.run i))))).slot i_1)) + fun w => ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q17.run (q22.run i))))).reader.table w)
        ((Bundle.ctx (Coin.batch (Pick.i (q2 (q4.run (q8.run (q17.run (q22.run i))))) (q18 (q22.run i))))).slot i_1)) q59 (Transfer.Prog.rep_read _ _ _ _ _ q63 _ q147) :); have q149 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) Oracle.Worlds _ q21 _ q23 q148 q24 :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds q36 q42 q21) _ q149 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q36 _ q43 _ (fun i =>
        ((fun w => ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q17.run (q22.run i))))).reader.table w) ((Bundle.ctx (Coin.batch (Pick.k (q2 (q4.run (q8.run (q17.run (q22.run i))))) (q18 (q22.run i))))).slot i_1)) + fun w => ∑ i_1, Db.rate ((q2
        (q4.run (q8.run (q17.run (q22.run i))))).reader.table w) ((Bundle.ctx (Coin.batch (Pick.i (q2 (q4.run (q8.run (q17.run (q22.run i))))) (q18 (q22.run i))))).slot i_1)) (q23 i)) q62 q150 :);
        have q152 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q37 q43) _ q151 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q36 _ q44 _ (fun i => ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q17.run
        (q22.run i))))).reader.table (q23 i)) ((Bundle.ctx (q18 (q22.run i))).slot i_1) - ((fun w => ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q17.run (q22.run i))))).reader.table w) ((Bundle.ctx (Coin.batch (Pick.k (q2 (q4.run (q8.run (q17.run
        (q22.run i))))) (q18 (q22.run i))))).slot i_1)) + fun w => ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q17.run (q22.run i))))).reader.table w) ((Bundle.ctx (Coin.batch (Pick.i (q2 (q4.run (q8.run (q17.run (q22.run i))))) (q18
        (q22.run i))))).slot i_1)) (q23 i)) (@Transfer.Prog.models_empty q22.stage) q152 :); have q154 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ q153 :); have q155 := (Transfer.rep_rewrite _ _ _
        (@internal_abs ℝ _ _ _) _ _ q154 :); have q156 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q36 _ (|q44|) _ (fun i => |∑ i_1, Db.rate ((q2 (q4.run (q8.run (q17.run (q22.run i))))).reader.table (q23 i)) ((Bundle.ctx (q18
        (q22.run i))).slot i_1) - ((fun w => ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q17.run (q22.run i))))).reader.table w) ((Bundle.ctx (Coin.batch (Pick.k (q2 (q4.run (q8.run (q17.run (q22.run i))))) (q18
        (q22.run i))))).slot i_1)) + fun w => ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q17.run (q22.run i))))).reader.table w) ((Bundle.ctx (Coin.batch (Pick.i (q2 (q4.run (q8.run (q17.run (q22.run i))))) (q18 (q22.run i))))).slot i_1))
        (q23 i)|) (@Transfer.Prog.models_empty q22.stage) q155 :); have q157 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.M._proof_1 z) _ q26 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q36 _ (Input.M z) _ (fun i => Nat.cast
        (q2 (q4.run (q8.run (q17.run (q22.run i))))).s.M) (@Transfer.Prog.models_empty q22.stage) q157 :); have q159 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (Input.M z)) _ q158 :);
        have q160 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q36 _ ((Input.M z)⁻¹) _ (fun i => (Nat.cast (q2 (q4.run (q8.run (q17.run (q22.run i))))).s.M)⁻¹) q156 q159 :); have q161 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q160 :); (Transfer.tr_arrow (cutting x q21) _ _ _ q32 q161 :) :); have q163 := (@Transfer.tr_all q17.stage Oracle.Worlds (fun i => Oracle.World) (fun w => cutting x w → |ieval (Stage.rateRead
        (stage x)) w - ieval q42 w| ≤ (Input.M z)⁻¹) (fun i w => Pick.Cut (q2 (q4.run (q8.run (q17.run i)))) (q18 i) ((q2 (q4.run (q8.run (q17.run i)))).reader.table w) → |∑ i_1, Db.rate ((q2 (q4.run (q8.run (q17.run i)))).reader.table w)
        ((Bundle.ctx (q18 i)).slot i_1) - ((fun w => ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q17.run i)))).reader.table w) ((Bundle.ctx (Coin.batch (Pick.k (q2 (q4.run (q8.run (q17.run i)))) (q18 i)))).slot i_1)) + fun w => ∑ i_1, Db.rate ((q2
        (q4.run (q8.run (q17.run i)))).reader.table w) ((Bundle.ctx (Coin.batch (Pick.i (q2 (q4.run (q8.run (q17.run i)))) (q18 i)))).slot i_1)) w| ≤ (Nat.cast (q2 (q4.run (q8.run (q17.run i)))).s.M)⁻¹)
        (@Transfer.tr_std q17.stage Type Oracle.World) q162 :); have q166 := (fun (q164 : ShelfModel.Sample) => @q0 (q2 (q4.run (q8.run (q17.run q164)))) (q5 (q8.run (q17.run q164))) (q9 (q17.run q164)) (q18 q164) :);
        (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q163 q166) :) :); (Transfer.discharge _ _ q20 _ _ q16 q168 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q169 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q171 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q173 :)
      exact Transfer.doneClose _ _ q175); clear x dim_split h; intro capture capture capture x); exact fun _ k => k.rate

set_option maxHeartbeats 4000000 in
theorem high_eq (h : x.Ready) :
    x.high.batch.sale ω h.high = (x.sale ω h).image (snd a b) := by
  symm
  apply HX.Zone.eq_of_le_of_dim_ge
  · rw [← sup_dim_test]
    refine reads_slack (fringe_sale ..).reads (dim_reads ..) (cut_on h) (prod a b) ?_
    (suffices q0 : ∀ (capture : Frame) (capture_1 capture_2 : Shape capture.g) {x : Bundle (Catalog.tokens capture.C) (Shape.prod capture_1 capture_2)} (w : Oracle.World), Pick.Cut capture x (capture.reader.table (E := capture.extra)
       (book := capture.book) w) → (fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens capture.C)) (capture.reader.table (E := capture.extra) (book := capture.book) w) none (Tape.tap (α := Catalog.Sym
       (Catalog.tokens capture.C)) (Bundle.ctx (Bundle.prod (Coin.batch (Pick.i capture x)) x)) (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := (Bundle.ctx (Bundle.prod (Coin.batch (Pick.i capture x)) x)).Ω (α := Catalog.Sym
       (Catalog.tokens capture.C))) { Dest := Shape.Label capture_2, fn := DFunLike.coe (β := fun (x : Shape.Label (Shape.prod capture_2 (Shape.prod capture_1 capture_2))) => Shape.Label capture_2) (liftHom (HSub.hSub (α := Shape.Hom
       (Shape.prod capture_2 (Shape.prod capture_1 capture_2)) capture_2) (LinearMap.fst (Grid.𝕜 capture.g) capture_2.Sig (Shape.prod capture_1 capture_2).Sig) (LinearMap.snd (Grid.𝕜 capture.g) capture_1.Sig capture_2.Sig ∘ₗ LinearMap.snd
       (Grid.𝕜 capture.g) capture_2.Sig (Shape.prod capture_1 capture_2).Sig))) }) (Shot.fn { Dest := Shape.Label capture_2, fn := DFunLike.coe (β := fun (x : Shape.Label (Shape.prod capture_2 (Shape.prod capture_1 capture_2))) =>
                                                                                                Shape.Label capture_2) (liftHom (HSub.hSub (α := Shape.Hom (Shape.prod capture_2 (Shape.prod capture_1 capture_2)) capture_2) (LinearMap.fst
       (Grid.𝕜 capture.g) capture_2.Sig (Shape.prod capture_1 capture_2).Sig) (LinearMap.snd (Grid.𝕜 capture.g) capture_1.Sig capture_2.Sig ∘ₗ LinearMap.snd (Grid.𝕜 capture.g) capture_2.Sig
       (Shape.prod capture_1 capture_2).Sig))) }))) w ≤ (fun (w : Oracle.World) => (∑ i : (Bundle.ctx (Coin.batch (Pick.i capture x))).I, Db.rate (α := Catalog.Sym (Catalog.tokens capture.C)) (capture.reader.table (E := capture.extra)
       (book := capture.book) w) ((Bundle.ctx (Coin.batch (Pick.i capture x))).toSlotList (α := Catalog.Sym (Catalog.tokens capture.C)).slot i) : ℝ)) w + ((Nat.cast capture.s.M)⁻¹ + Shape.vol
       (Shape.prod capture_1 capture_2) / Nat.cast capture.s.G) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Input.shapes z
        let q15 : (Input.Reg z) := prod a b
        let q21 := batches q15
        let q34 := fixed ℝ
        let q35 : (Input.Reg z) := prod b q15
        let q36 := Stamp.batch (high x)
        let q37 := pair q36 x
        let q38 := stage q37
        let q39 := snd a b
        let q40 := fringe q36 x q39
        let q41 := Scan.one q40
        let q42 := Reel.reader q41
        let q43 := q15.val
        have q84 := fun (q51 : ShelfModel.Stage) => have q82 := (fun (q52 : ShelfModel.Sample → Frame) (q53 : Rep q51 z.f q52) => have q80 := (fun (q54 : Reidx q51) (q55 : (i : ShelfModel.Sample) → Shape (q52 (q54.run i)).g)
          (q56 : Rep q54.stage a.val q55) => have q78 := (fun (q57 : Reidx q54.stage) (q58 : (i : ShelfModel.Sample) → Shape (q52 (q54.run (q57.run i))).g) (q59 : Rep q57.stage b.val q58) => have q60 := (Transfer.Prog.models_push _
          (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q52 (q54.run (q57.run i))) (@Transfer.Prog.models_empty q57.stage) (Rep.reidx (Rep.reidx q53 q54) q57) :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) q7 _ a.val _ (fun i => q55 (q57.run i)) q60 (@Rep.reidx _ q7 _ a.val q55 q56 q57) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ q58 q61 q59 :);
          have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q15.val _ (fun i => Shape.prod (q55 (q57.run i))
          (q58 i)) q60 q63 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q64 :); have q77 := (fun (q66 : Reidx q57.stage) (q67 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q52
          (q54.run (q57.run (q66.run i)))).C) (Shape.prod (q55 (q57.run (q66.run i))) (q58 (q66.run i)))) (q68 : Rep q66.stage x q67) => have q69 := (Rep.reidx (Rep.reidx (Rep.reidx q53 q54) q57) q66 :);
          have q70 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q52 (q54.run (q57.run (q66.run i)))) (@Transfer.Prog.models_empty q66.stage) q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) q7 _ a.val _ (fun i => q55 (q57.run (q66.run i))) q70 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q55 q56 q57) q66) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i =>
          q58 (q66.run i)) q71 (Rep.reidx q59 q66) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q21 _ x _ q67 q72 q68 :); have q74 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) q7 _ b.val _ (fun i => q58 (q66.run i)) q70 (Rep.reidx q59 q66) :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ q74 :); have q76 := (@Transfer.Prog.fits q66.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) (fun ρ => Coin ρ.1.1.1.2 ρ.1.2) (fun ρ => Pick.i ρ.1.1.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q21 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
          Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) b.val) x) (stamps b) (fun i =>
          ⟨⟨⟨⟨PUnit.unit, q52 (q54.run (q57.run (q66.run i)))⟩, q55 (q57.run (q66.run i))⟩, q58 (q66.run i)⟩, q67 i⟩) q73 q75 :); (Transfer.doneBase q66.stage _ q76 :) :); (Transfer.discharge _ _ q21 _ _ q65 q77 :) :);
          (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q51 _ _ z.f q52 q53 q54))) q78 :) :);
          (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q51 _ _ _ _ (@Transfer.Prog.models_push q51 (PUnit.{1}) _ _ _ z.f _ q52 (@Transfer.Prog.models_empty q51) q53)) q80 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 (Type 2) Frame) q82 :)
        let q96 := snd b q15
        have q97 := Input.instSubElMap._proof_1 z q35 b (fst b q15) (Arr.comp q39 q96)
        let q99 := Input.Map z q35 b
        let q127 := stage q36
        let q128 := Stage.rateRead q127
        let q138 := Input.sz z q15
        have q139 := @instAddHy._proof_1 ℝ Real.instAdd ((Input.M z)⁻¹) (q138 / Input.Gbig z)
        have q144 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q138 (Input.Gbig z)
        have q166 := fun (q1 : ShelfModel.Stage) => have q164 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q162 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
          (q6 : Rep q4.stage a.val q5) => have q160 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q8.run i))).g) (q10 : Rep q8.stage b.val q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5
          (q8.run i)) q11 (@Rep.reidx _ q7 _ a.val q5 q6 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
          (Input.pairShape._proof_1 z a.val b.val) _ q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q15.val _ (fun i => Shape.prod (q5 (q8.run i)) (q9 i)) q11 q14 :); have q17 := (Transfer.Prog.rep_readType _
          (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q16 :); have q159 := (fun (q18 : Reidx q8.stage) (q19 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q8.run (q18.run i)))).C) (Shape.prod (q5 (q8.run
          (q18.run i))) (q9 (q18.run i)))) (q20 : Rep q18.stage x q19) => have q153 : (∀ (q22 : Obj.El Oracle.Worlds), ∀ (q23 : Reidx q18.stage), ∀ (q24 : ShelfModel.Sample → Oracle.World), (Rep q23.stage q22 q24) → @Transfer.Tr q23.stage
                                                                            (cutting x q22 → Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q34
                                                                            (Transfer.Prog.push Unit (fun ρ => ℝ) q34 Transfer.Prog.empty (ieval q42 q22)) (ieval q128 q22 + slack q15))) (fun (i : ShelfModel.Sample) => (@Pick.Cut
                                                                            (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst ((_ : Unit) × Frame) (fun ρ => Shape ρ.snd.g) (@Sigma.fst ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) (fun ρ =>
                                                                            Shape ρ.fst.snd.g) (@Sigma.fst ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ => Bundle (Catalog.tokens ρ.fst.fst.snd.C)
                                                                            (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C)
                                                                            (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ => Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, q5 (q8.run (q18.run (q23.run i)))⟩, q9 (q18.run
                                                                            (q23.run i))⟩, q19 (q23.run i)⟩, q24 i⟩)))))) (@Sigma.snd ((_ : Unit) × Frame) (fun ρ => Shape ρ.snd.g) (@Sigma.fst ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g)
                                                                            (fun ρ => Shape ρ.fst.snd.g) (@Sigma.fst ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ => Bundle (Catalog.tokens ρ.fst.fst.snd.C)
                                                                            (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C)
                                                                            (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ => Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, q5 (q8.run (q18.run (q23.run i)))⟩, q9 (q18.run
                                                                            (q23.run i))⟩, q19 (q23.run i)⟩, q24 i⟩))))) (@Sigma.snd ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) (fun ρ => Shape ρ.fst.snd.g) (@Sigma.fst
                                                                            ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ => Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst
                                                                            ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ =>
                                                                            Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, q5 (q8.run (q18.run (q23.run i)))⟩, q9 (q18.run (q23.run i))⟩, q19 (q23.run i)⟩, q24 i⟩))))
                                                                            (@Sigma.snd ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ => Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd))
                                                                            (@Sigma.fst ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd))
                                                                            (fun ρ => Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, q5 (q8.run (q18.run (q23.run i)))⟩, q9 (q18.run (q23.run i))⟩, q19
                                                                            (q23.run i)⟩, q24 i⟩))) (@Reader.table (@Frame.toPalette (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst ((_ : Unit) × Frame) (fun ρ => Shape ρ.snd.g) (@Sigma.fst
                                                                            ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) (fun ρ => Shape ρ.fst.snd.g) (@Sigma.fst ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ =>
                                                                            Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle
                                                                            (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ => Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, q5 (q8.run (q18.run
                                                                            (q23.run i)))⟩, q9 (q18.run (q23.run i))⟩, q19 (q23.run i)⟩, q24 i⟩))))))) (@Frame.extra (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst ((_ : Unit) × Frame)
                                                                            (fun ρ => Shape ρ.snd.g) (@Sigma.fst ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) (fun ρ => Shape ρ.fst.snd.g) (@Sigma.fst
                                                                            ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ => Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst
                                                                            ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ =>
                                                                            Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, q5 (q8.run (q18.run (q23.run i)))⟩, q9 (q18.run (q23.run i))⟩, q19 (q23.run i)⟩, q24 i⟩)))))))
                                                                            (@Frame.book (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst ((_ : Unit) × Frame) (fun ρ => Shape ρ.snd.g) (@Sigma.fst ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g)
                                                                            (fun ρ => Shape ρ.fst.snd.g) (@Sigma.fst ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ => Bundle (Catalog.tokens ρ.fst.fst.snd.C)
                                                                            (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C)
                                                                            (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ => Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, q5 (q8.run (q18.run (q23.run i)))⟩, q9 (q18.run
                                                                            (q23.run i))⟩, q19 (q23.run i)⟩, q24 i⟩))))))) (@Frame.reader (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst ((_ : Unit) × Frame) (fun ρ => Shape ρ.snd.g)
                                                                            (@Sigma.fst ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) (fun ρ => Shape ρ.fst.snd.g) (@Sigma.fst ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g)
                                                                            (fun ρ => Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst
                                                                            ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ =>
                                                                            Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, q5 (q8.run (q18.run (q23.run i)))⟩, q9 (q18.run (q23.run i))⟩, q19 (q23.run i)⟩, q24 i⟩)))))))
                                                                            (@Sigma.snd ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd))
                                                                            (fun ρ => Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, q5 (q8.run (q18.run (q23.run i)))⟩, q9 (q18.run (q23.run i))⟩, q19
                                                                            (q23.run i)⟩, q24 i⟩)))) → @LE.le ℝ _ (@Sigma.snd Unit (fun ρ => ℝ) (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (@Sigma.mk ((_ : Unit) × ℝ) (fun ρ => ℝ)
                                                                            (@Sigma.mk Unit (fun ρ => ℝ) () (@Db.fare (Catalog.Slot (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q4.run
                                                                            (q8.run (q18.run (q23.run i))))).C)) (Bundle.ctx (Bundle.prod (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i)))) (q19
                                                                            (q23.run i)))) ((q2 (q4.run (q8.run (q18.run (q23.run i))))).K) ((q2 (q4.run (q8.run (q18.run (q23.run i))))).reader.table (q24 i)) none (@Tape.tap (Catalog.Slot
                                                                            (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C)) (Clock.ports (q2
                                                                            (q4.run (q8.run (q18.run (q23.run i))))).K none) (Bundle.ctx (Bundle.prod (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i)))) (q19
                                                                            (q23.run i)))) 1 (@Shot.Dest ((Bundle.ctx (Bundle.prod (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i)))) (q19 (q23.run i)))).Ω)
                                                                            ({ Dest := Shape.Label (q9 (q18.run (q23.run i))), fn := DFunLike.coe (liftHom (LinearMap.fst (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run
                                                                            (q23.run i))).Sig (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))).Sig - LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run
                                                                            (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i)))).Sig (q9 (q18.run (q23.run i))).Sig ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g)
                                                                            (q9 (q18.run (q23.run i))).Sig (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))).Sig)) })) (@Shot.fn (Shape.Label (Shape.prod (q9 (q18.run
                                                                            (q23.run i))) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))))
                                                                            ({ Dest := Shape.Label (q9 (q18.run (q23.run i))), fn := DFunLike.coe (liftHom (LinearMap.fst (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run
                                                                            (q23.run i))).Sig (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))).Sig - LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run
                                                                            (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i)))).Sig (q9 (q18.run (q23.run i))).Sig ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g)
                                                                            (q9 (q18.run (q23.run i))).Sig (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))).Sig)) }))))) (∑ i_1, Db.rate ((q2 (q4.run (q8.run
                                                                            (q18.run (q23.run i))))).reader.table (q24 i)) ((Bundle.ctx (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19
                                                                            (q23.run i))))).slot i_1) + ((Nat.cast (q2 (q4.run (q8.run (q18.run (q23.run i))))).s.M)⁻¹ + Shape.vol (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run
                                                                            (q23.run i)))) / Nat.cast (q2 (q4.run (q8.run (q18.run (q23.run i))))).s.G))))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (@Sigma.mk ((_ : Unit) × ℝ) (fun ρ => ℝ)
                                                                            (@Sigma.mk Unit (fun ρ => ℝ) () (@Db.fare (Catalog.Slot (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q4.run
                                                                            (q8.run (q18.run (q23.run i))))).C)) (Bundle.ctx (Bundle.prod (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i)))) (q19
                                                                            (q23.run i)))) ((q2 (q4.run (q8.run (q18.run (q23.run i))))).K) ((q2 (q4.run (q8.run (q18.run (q23.run i))))).reader.table (q24 i)) none (@Tape.tap (Catalog.Slot
                                                                            (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C)) (Clock.ports (q2
                                                                            (q4.run (q8.run (q18.run (q23.run i))))).K none) (Bundle.ctx (Bundle.prod (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i)))) (q19
                                                                            (q23.run i)))) 1 (@Shot.Dest ((Bundle.ctx (Bundle.prod (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i)))) (q19 (q23.run i)))).Ω)
                                                                            ({ Dest := Shape.Label (q9 (q18.run (q23.run i))), fn := DFunLike.coe (liftHom (LinearMap.fst (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run
                                                                            (q23.run i))).Sig (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))).Sig - LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run
                                                                            (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i)))).Sig (q9 (q18.run (q23.run i))).Sig ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g)
                                                                            (q9 (q18.run (q23.run i))).Sig (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))).Sig)) })) (@Shot.fn (Shape.Label (Shape.prod (q9 (q18.run
                                                                            (q23.run i))) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))))
                                                                            ({ Dest := Shape.Label (q9 (q18.run (q23.run i))), fn := DFunLike.coe (liftHom (LinearMap.fst (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run
                                                                            (q23.run i))).Sig (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))).Sig - LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run
                                                                            (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i)))).Sig (q9 (q18.run (q23.run i))).Sig ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g)
                                                                            (q9 (q18.run (q23.run i))).Sig (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))).Sig)) }))))) (∑ i_1, Db.rate ((q2 (q4.run (q8.run
                                                                            (q18.run (q23.run i))))).reader.table (q24 i)) ((Bundle.ctx (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19
                                                                            (q23.run i))))).slot i_1) + ((Nat.cast (q2 (q4.run (q8.run (q18.run (q23.run i))))).s.M)⁻¹ + Shape.vol (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run
                                                                            (q23.run i)))) / Nat.cast (q2 (q4.run (q8.run (q18.run (q23.run i))))).s.G)))))) := (fun (q22 : Obj.El Oracle.Worlds) (q23 : Reidx q18.stage)
          (q24 : ShelfModel.Sample → Oracle.World) (q25 : Rep q23.stage q22 q24) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q18) q23 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q18.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q26 :); have q28 := (Rep.reidx (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q18) q23 :);
          have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q18.run (q23.run i)))) q27 q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9
          (q18.run (q23.run i))) q29 (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val q9 q10 q18) q23) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q21 _ x _ (fun i =>
          q19 (q23.run i)) q30 (@Rep.reidx _ q21 _ x q19 q20 q23) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ q22 _ q24 q31 q25 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          Pick.Cut ρ.1.1.1.1.2 ρ.1.2 (ρ.1.1.1.1.2.reader.table ρ.2)) _ _ q32 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _
          (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _ q27 q28) (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val q9 q10 q18) q23)) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ (fun i => q9 (q18.run
          (q23.run i))) q27 (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val q9 q10 q18) q23) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ q43 _ (fun i => Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9
          (q18.run (q23.run i)))) q45 q44 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z b.val q43) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q35.val _ (fun i => Shape.prod
          (q9 (q18.run (q23.run i))) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) q27 q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ (fun i => q9 (q18.run
          (q23.run i))) q27 (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val q9 q10 q18) q23) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ q15.val _ (fun i => Shape.prod (q5 (q8.run (q18.run (q23.run i))))
          (q9 (q18.run (q23.run i)))) q49 q44 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q84) _ q31 :); have q86 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
          Coin ρ.1.2 ρ.2) (stamps b) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) b.val) (high x) (fun i => ⟨⟨PUnit.unit, q2
          (q4.run (q8.run (q18.run (q23.run i))))⟩, q9 (q18.run (q23.run i))⟩) (fun i => Pick.i (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i))) q49 q85 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Stamp.batch._proof_1 z b (high x)) _ q86 :); have q88 := (@Transfer.Prog.models_push q23.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (batches b)
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) b.val) q43) q36 (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, q9 (q18.run (q23.run i))⟩, Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))⟩)
          (fun i => Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i)))) q50 q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.1.2.C) ρ.1.2) q21 _ x _ (fun i => q19
          (q23.run i)) q88 (@Rep.reidx _ q21 _ x q19 q20 q23) :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@pair._proof_1 z b q15 q36 x) _ q89 :); have q91 := (@Transfer.Prog.models_push q23.stage
          ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches q35) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) q35.val) q37 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, Shape.prod (q9 (q18.run (q23.run i))) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run
          (q23.run i))))⟩) (fun i => Bundle.prod (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i)))) (q19 (q23.run i))) q48 q90 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _
          (@stage._proof_1 z q35 q37) _ q91 :); have q93 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) q38 (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q23.run i))))⟩) (fun i => Bundle.ctx (Bundle.prod (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i))))
          (q19 (q23.run i)))) q27 q92 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (cold._proof_1 z) _ q27 :); have q95 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
          (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) q38) (cold z) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, Bundle.ctx (Bundle.prod (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i))))
          (q19 (q23.run i)))⟩) (fun i => none) q93 q94 :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_6 z b q15) _ q50 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9
          (q18.run (q23.run i))) q48 (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val q9 q10 q18) q23) :); have q101 := (@Transfer.Prog.models_push q23.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
          Shape.Hom ρ.1.2 ρ.2) q99 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Frame) (fixed Frame) Transfer.Prog.empty z.f) q35.val) b.val) (fst b q15) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, Shape.prod (q9 (q18.run (q23.run i))) (Shape.prod (q5 (q8.run (q18.run (q23.run i))))
          (q9 (q18.run (q23.run i))))⟩, q9 (q18.run (q23.run i))⟩) (fun i => LinearMap.fst (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i))).Sig (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run
          (q23.run i)))).Sig) q100 q98 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_7 z a b) _ q30 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ q15.val _ (fun i => Shape.prod (q5
          (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) q48 q44 :); have q104 := (Rep.reidx (@Rep.reidx _ q7 _ b.val q9 q10 q18) q23 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q7 _ b.val _
          (fun i => q9 (q18.run (q23.run i))) q103 q104 :); have q106 := (@Transfer.Prog.models_push q23.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2)
          (Input.Map z q15 b) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
          Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q35.val) q43) b.val) q39 (fun i => ⟨⟨⟨⟨PUnit.unit, q2
          (q4.run (q8.run (q18.run (q23.run i))))⟩, Shape.prod (q9 (q18.run (q23.run i))) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))⟩, Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run
          (q23.run i)))⟩, q9 (q18.run (q23.run i))⟩) (fun i => LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i)))).Sig (q9 (q18.run (q23.run i))).Sig) q105 q102 :);
          have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_7 z b q15) _ q50 :); have q108 := (@Transfer.Prog.models_push q23.stage
          ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map z q35 q15) (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map z q15 b) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g)
          (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q35.val) q43) b.val) q39) q96 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, Shape.prod (q9 (q18.run (q23.run i)))
          (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))⟩, Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))⟩, q9 (q18.run (q23.run i))⟩, LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run
          (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i)))).Sig (q9 (q18.run (q23.run i))).Sig⟩) (fun i => LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i))).Sig (Shape.prod (q5
          (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))).Sig) q106 q107 :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.knobs._proof_3 z q35 q15 b q39 q96) _ q108 :);
          have q110 := (@Transfer.Prog.models_push q23.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q99 (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q99 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q35.val) b.val) (fst b q15)) (Arr.comp q39 q96) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run
          (q18.run (q23.run i))))⟩, Shape.prod (q9 (q18.run (q23.run i))) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))⟩, q9 (q18.run (q23.run i))⟩, LinearMap.fst (Grid.𝕜 (q2 (q4.run (q8.run (q18.run
          (q23.run i))))).g) (q9 (q18.run (q23.run i))).Sig (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))).Sig⟩) (fun i => LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run
          (q18.run (q23.run i)))).Sig (q9 (q18.run (q23.run i))).Sig ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i))).Sig (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run
          (q23.run i)))).Sig) q101 q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q7 _ b.val _ (fun i => q9 (q18.run (q23.run i))) q91 q104 :); have q112 := (@Transfer.Prog.models_push q23.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.2) q99 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches q35) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q35.val) q37) b.val) (delta q39) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run
          (q23.run i))))⟩, Shape.prod (q9 (q18.run (q23.run i))) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))⟩, Bundle.prod (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i))))
          (q19 (q23.run i))⟩, q9 (q18.run (q23.run i))⟩) (fun i => LinearMap.fst (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i))).Sig (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run
          (q23.run i)))).Sig - LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i)))).Sig (q9 (q18.run (q23.run i))).Sig ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run
          (q23.run i))))).g) (q9 (q18.run (q23.run i))).Sig (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))).Sig) q111 (Transfer.Prog.rep_read _ _ _ _ _ q97 _ q110) :);
          have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (@scan._proof_1 z q35 q37 b (delta q39)) _ q112 :); have q114 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (cold z) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q23.run i))))⟩) (fun i => none) q27 q94 :);
          have q115 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
          Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (cold z)) q38 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, none⟩) (fun i => Bundle.ctx
          (Bundle.prod (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i)))) (q19 (q23.run i)))) q114 q92 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ 1 _ (fun i => 1) q115
          (@Transfer.tr_std q23.stage ℝ 1) :); have q117 := (@Transfer.Prog.models_push q23.stage ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω)
          (scans q38) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) q34 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ =>
          Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f)
          (cold z)) q38) 1) q40 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, none⟩, Bundle.ctx (Bundle.prod (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i)))) (q19
          (q23.run i)))⟩, 1⟩) (fun i => { Dest := Shape.Label (q9 (q18.run (q23.run i))), fn := DFunLike.coe (liftHom (LinearMap.fst (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i))).Sig (Shape.prod (q5
          (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))).Sig - LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i)))).Sig (q9 (q18.run (q23.run i))).Sig ∘ₗ LinearMap.snd
          (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i))).Sig (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))).Sig)) }) q116 q113 :);
          have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (@Scan.tap._proof_1 z q38 q40 (cold z) 1) _ q117 :); have q119 := (@Transfer.Prog.models_push q23.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes q38 (cold z)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ =>
          Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q38)
          (cold z)) q41 (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, Bundle.ctx (Bundle.prod (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i)))) (q19 (q23.run i)))⟩, none⟩) (fun
          (i : ShelfModel.Sample) => Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C)) (Bundle.ctx (Bundle.prod (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i))))
          (q19 (q23.run i)))) (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C)) (Bundle.ctx (Bundle.prod (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run
          (q23.run i))))) (q19 (q23.run i)))) (q19 (q23.run i))))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i))), fn := DFunLike.coe (β := fun (x : Shape.Label (g := (q2 (q4.run
                                                                       (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q9 (q18.run (q23.run i))) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))))) => Shape.Label
                                                                       (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i)))) (liftHom (HSub.hSub (α := Shape.Hom (g := (q2 (q4.run (q8.run (q18.run
          (q23.run i))))).g) (Shape.prod (q9 (q18.run (q23.run i))) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (q9 (q18.run (q23.run i)))) (LinearMap.fst (Grid.𝕜 (q2 (q4.run (q8.run (q18.run
          (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i)))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9
          (q18.run (q23.run i)))))) (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i))))) (Shape.Sig (g := (q2 (q4.run
          (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i)))) ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i))))
          (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))))))) })
          (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i))), fn := DFunLike.coe (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q9
                       (q18.run (q23.run i))) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i)))) (liftHom (HSub.hSub
          (α := Shape.Hom (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q9 (q18.run (q23.run i))) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (q9 (q18.run (q23.run i)))) (LinearMap.fst
          (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i)))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5
          (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))))) (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run
          (q23.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i)))) ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run
          (q23.run i))))).g) (q9 (q18.run (q23.run i)))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))))))) })) q95 q118 :);
          have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z q38 (cold z) q41) _ q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World)
          (@Transfer.Prog.models_empty q23.stage) (@Transfer.tr_std q23.stage Type Oracle.World) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q34 _ (fun i => ℝ) q121
          (@Transfer.tr_std q23.stage Type ℝ) :); have q123 := (@Transfer.Prog.models_push q23.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr Oracle.Worlds q34) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
          (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q34) q42 (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun (i : ShelfModel.Sample)
          (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C)) (c := Bundle.ctx (Bundle.prod (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i))))
          (q19 (q23.run i)))) (Reader.table (E := (q2 (q4.run (q8.run (q18.run (q23.run i))))).extra) (book := (q2 (q4.run (q8.run (q18.run (q23.run i))))).book) (q2 (q4.run (q8.run (q18.run (q23.run i))))).reader w) none (Tape.tap
          (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C)) (Bundle.ctx (Bundle.prod (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i)))) (q19 (q23.run i)))) (OfNat.ofNat
          (nat_lit 1)) (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C)) (Bundle.ctx (Bundle.prod (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19
          (q23.run i)))) (q19 (q23.run i))))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i))), fn := DFunLike.coe (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                  (q23.run i))))).g) (Shape.prod (q9 (q18.run (q23.run i))) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                  (q23.run i))))).g) (q9 (q18.run (q23.run i)))) (liftHom (HSub.hSub (α := Shape.Hom (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q9 (q18.run (q23.run i))) (Shape.prod
          (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (q9 (q18.run (q23.run i)))) (LinearMap.fst (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g)
          (q9 (q18.run (q23.run i)))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))))) (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run
          (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i)))) ∘ₗ LinearMap.snd
          (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i)))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5
          (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i))), fn := DFunLike.coe (β := fun (x : Shape.Label
                                                                                          (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q9 (q18.run (q23.run i))) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9
                                                                                          (q18.run (q23.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i)))) (liftHom (HSub.hSub
          (α := Shape.Hom (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q9 (q18.run (q23.run i))) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (q9 (q18.run (q23.run i)))) (LinearMap.fst
          (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i)))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5
          (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))))) (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run
          (q23.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i)))) ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run
          (q23.run i))))).g) (q9 (q18.run (q23.run i)))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))))))) }))) q122 q120 :);
          have q124 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q22 _ q24 q123 q25 :); have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds q34 q42 q22) _ q124 :);
          have q126 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ (ieval q42 q22) _ (fun (i : ShelfModel.Sample) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C)) (c := Bundle.ctx
          (Bundle.prod (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i)))) (q19 (q23.run i)))) (Reader.table (E := (q2 (q4.run (q8.run (q18.run (q23.run i))))).extra) (book := (q2 (q4.run (q8.run (q18.run
          (q23.run i))))).book) (q2 (q4.run (q8.run (q18.run (q23.run i))))).reader (q24 i)) none (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C)) (Bundle.ctx (Bundle.prod (Coin.batch (Pick.i (q2
          (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i)))) (q19 (q23.run i)))) (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C)) (Bundle.ctx
          (Bundle.prod (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i)))) (q19
          (q23.run i))))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i))), fn := DFunLike.coe (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g)
                              (Shape.prod (q9 (q18.run (q23.run i))) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run
                              (q23.run i)))) (liftHom (HSub.hSub (α := Shape.Hom (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q9 (q18.run (q23.run i))) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run
          (q23.run i))))) (q9 (q18.run (q23.run i)))) (LinearMap.fst (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i)))) (Shape.Sig (g := (q2
          (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))))) (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run
          (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i)))) ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g)
          (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i)))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run
          (q23.run i)))))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i))), fn := DFunLike.coe (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                             (q23.run i))))).g) (Shape.prod (q9 (q18.run (q23.run i))) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                             (q23.run i))))).g) (q9 (q18.run (q23.run i)))) (liftHom (HSub.hSub (α := Shape.Hom (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q9 (q18.run (q23.run i))) (Shape.prod (q5
          (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (q9 (q18.run (q23.run i)))) (LinearMap.fst (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9
          (q18.run (q23.run i)))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))))) (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run
          (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i)))) ∘ₗ LinearMap.snd
          (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i)))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5
          (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))))))) }))) (@Transfer.Prog.models_empty q23.stage) q125 :); let q129 := (ieval q128 q22 :); have q130 := (@instAddHy._proof_1 ℝ Real.instAdd q129 (slack q15) :);
          have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z b q36) _ (@Transfer.Prog.models_push _ _ _ _ _ q36 _ _ q49 q87) :); have q132 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx
          (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q127 (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q23.run i))))⟩) (fun i => Bundle.ctx
          (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i))))) q27 q131 :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.rateRead._proof_1 z q127) _ q132 :);
          have q134 := (@Transfer.Prog.models_push q23.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr Oracle.Worlds q34) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q34) q128 (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q18.run
          (q23.run i))))).reader.table w) ((Bundle.ctx (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i))))).slot i_1)) q122 q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) Oracle.Worlds _ q22 _ q24 q134 q25 :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds q34 q128 q22) _ q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ q129 _ (fun i =>
          ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q18.run (q23.run i))))).reader.table (q24 i)) ((Bundle.ctx (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i))))).slot i_1))
          (@Transfer.Prog.models_empty q23.stage) q136 :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.M._proof_1 z) _ q27 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ (Input.M z) _ (fun i => Nat.cast (q2
          (q4.run (q8.run (q18.run (q23.run i))))).s.M) (@Transfer.Prog.models_empty q23.stage) q140 :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (Input.M z)) _ q141 :);
          have q143 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ ((Input.M z)⁻¹) _ (fun i => (Nat.cast (q2 (q4.run (q8.run (q18.run (q23.run i))))).s.M)⁻¹) (@Transfer.Prog.models_empty q23.stage) q142 :);
          have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z q43) _ (@Transfer.Prog.models_push _ _ _ q7 _ q43 _ _ q27 q44) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ q138 _ (fun i => Shape.vol
          (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q145 :); have q147 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.Gbig._proof_1 z) _ q27 :);
          have q148 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ (Input.Gbig z) _ (fun i => Nat.cast (q2 (q4.run (q8.run (q18.run (q23.run i))))).s.G) q146 q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _
          (q138 / Input.Gbig z) _ (fun i => Shape.vol (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) / Nat.cast (q2 (q4.run (q8.run (q18.run (q23.run i))))).s.G) q143
          (Transfer.Prog.rep_read _ _ _ _ _ q144 _ q148) :); have q150 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ (slack q15) _ (fun i => (Nat.cast (q2 (q4.run (q8.run (q18.run (q23.run i))))).s.M)⁻¹ + Shape.vol (Shape.prod (q5
          (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) / Nat.cast (q2 (q4.run (q8.run (q18.run (q23.run i))))).s.G) q137 (Transfer.Prog.rep_read _ _ _ _ _ q139 _ q149) :); have q151 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q34 _ (q129 + slack q15) _ (fun i => ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q18.run (q23.run i))))).reader.table (q24 i)) ((Bundle.ctx (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19
          (q23.run i))))).slot i_1) + ((Nat.cast (q2 (q4.run (q8.run (q18.run (q23.run i))))).s.M)⁻¹ + Shape.vol (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) / Nat.cast (q2 (q4.run (q8.run (q18.run
          (q23.run i))))).s.G)) q126 (Transfer.Prog.rep_read _ _ _ _ _ q130 _ q150) :); have q152 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q151 :); (Transfer.tr_arrow (cutting x q22) _ _ _ q33 q152 :) :);
          have q154 := (@Transfer.tr_all q18.stage Oracle.Worlds (fun i => Oracle.World) (fun w => cutting x w → ieval q42 w ≤ ieval q128 w + slack q15) (fun (i : ShelfModel.Sample) (w : Oracle.World) => Pick.Cut (q2 (q4.run (q8.run
          (q18.run i)))) (q19 i) (Reader.table (E := (q2 (q4.run (q8.run (q18.run i)))).extra) (book := (q2 (q4.run (q8.run (q18.run i)))).book) (q2 (q4.run (q8.run (q18.run i)))).reader w) → Db.fare (α := Catalog.Sym (Catalog.tokens (q2
          (q4.run (q8.run (q18.run i)))).C)) (Reader.table (E := (q2 (q4.run (q8.run (q18.run i)))).extra) (book := (q2 (q4.run (q8.run (q18.run i)))).book) (q2 (q4.run (q8.run (q18.run i)))).reader w) none (Tape.tap (α := Catalog.Sym
          (Catalog.tokens (q2 (q4.run (q8.run (q18.run i)))).C)) (Bundle.ctx (Bundle.prod (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run i)))) (q19 i))) (q19 i))) (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := (Bundle.ctx (Bundle.prod
          (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run i)))) (q19 i))) (q19 i))).Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run
          (q18.run i)))).C))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i)), fn := DFunLike.coe (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q9 (q18.run i))
                                  (Shape.prod (q5 (q8.run (q18.run i))) (q9 (q18.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))) (liftHom (HSub.hSub (α := Shape.Hom (g := (q2 (q4.run (q8.run
                                  (q18.run i)))).g) (Shape.prod (q9 (q18.run i)) (Shape.prod (q5 (q8.run (q18.run i))) (q9 (q18.run i)))) (q9 (q18.run i))) (LinearMap.fst (Grid.𝕜 (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.Sig (g := (q2
                                  (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5 (q8.run (q18.run i))) (q9 (q18.run i))))) (LinearMap.snd (Grid.𝕜 (q2 (q4.run
                                  (q8.run (q18.run i)))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q5 (q8.run (q18.run i)))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))) ∘ₗ LinearMap.snd (Grid.𝕜
                                  (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5 (q8.run (q18.run i)))
                                  (q9 (q18.run i))))))) : Shot ((Bundle.ctx (Bundle.prod (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run i)))) (q19 i))) (q19 i))).Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run
          (q18.run i)))).C))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i)), fn := DFunLike.coe (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q9
                                              (q18.run i)) (Shape.prod (q5 (q8.run (q18.run i))) (q9 (q18.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))) (liftHom (HSub.hSub (α := Shape.Hom (g := (q2
                                              (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q9 (q18.run i)) (Shape.prod (q5 (q8.run (q18.run i))) (q9 (q18.run i)))) (q9 (q18.run i))) (LinearMap.fst (Grid.𝕜 (q2 (q4.run (q8.run
                                              (q18.run i)))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5 (q8.run (q18.run i))) (q9
                                              (q18.run i))))) (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q5 (q8.run (q18.run i)))) (Shape.Sig (g := (q2 (q4.run
                                              (q8.run (q18.run i)))).g) (q9 (q18.run i))) ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))) (Shape.Sig
                                              (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5 (q8.run (q18.run i))) (q9 (q18.run i))))))) : Shot ((Bundle.ctx (Bundle.prod (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run i))))
          (q19 i))) (q19 i))).Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run i)))).C))) })) ≤ ∑ i_1 : (Bundle.ctx (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run i)))) (q19 i)))).I, Db.rate (α := Catalog.Sym
          (Catalog.tokens (q2 (q4.run (q8.run (q18.run i)))).C)) (Reader.table (E := (q2 (q4.run (q8.run (q18.run i)))).extra) (book := (q2 (q4.run (q8.run (q18.run i)))).book) (q2 (q4.run (q8.run (q18.run i)))).reader w) ((Bundle.ctx
          (Coin.batch (Pick.i (q2 (q4.run (q8.run (q18.run i)))) (q19 i)))).toSlotList (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run i)))).C)).slot i_1) + ((Nat.cast (q2 (q4.run (q8.run (q18.run i)))).s.M)⁻¹ + Shape.vol
          (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5 (q8.run (q18.run i))) (q9 (q18.run i))) / Nat.cast (q2 (q4.run (q8.run (q18.run i)))).s.G)) (@Transfer.tr_std q18.stage Type Oracle.World) q153 :); have q157 := (fun
          (q155 : ShelfModel.Sample) => @q0 (q2 (q4.run (q8.run (q18.run q155)))) (q5 (q8.run (q18.run q155))) (q9 (q18.run q155)) (q19 q155) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q154 q157) :) :);
          (Transfer.discharge _ _ q21 _ _ q17 q159 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q160 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q162 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q164 :)
        exact Transfer.doneClose _ _ q166); clear x high_eq h; intro capture capture capture x); exact fun _ k => k.abs_img
  · refine ge_of_eq (reads_exact (sale_record ..).reads (dim_reads ..) (cut_on h) ?_)
    (suffices q0 : ∀ (capture : Frame) (capture_1 capture_2 : Shape capture.g) {x : Bundle (Catalog.tokens capture.C) (Shape.prod capture_1 capture_2)} (w : Oracle.World), Pick.Cut capture x (capture.reader.table (E := capture.extra)
       (book := capture.book) w) → |HSub.hSub (α := ℝ) ((fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens capture.C)) (capture.reader.table (E := capture.extra) (book := capture.book) w) none (Tape.tap (α := Catalog.Sym
                                      (Catalog.tokens capture.C)) (Bundle.ctx x) (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := (Bundle.ctx x).Ω (α := Catalog.Sym
                                      (Catalog.tokens capture.C))) { Dest := Shape.Label capture_2, fn := DFunLike.coe (F := Shape.Label (Shape.prod capture_1 capture_2) →+ Shape.Label capture_2) (β := fun (x : Shape.Label
                                                                       (Shape.prod capture_1 capture_2)) => Shape.Label capture_2) (liftHom (LinearMap.snd (Grid.𝕜 capture.g) capture_1.Sig capture_2.Sig)) : Shot ((Bundle.ctx x).Ω
                                      (α := Catalog.Sym (Catalog.tokens capture.C))) }) (Shot.fn { Dest := Shape.Label capture_2, fn := DFunLike.coe (F := Shape.Label (Shape.prod capture_1 capture_2) →+ Shape.Label capture_2) (β := fun
                                                                                                     (x : Shape.Label (Shape.prod capture_1 capture_2)) => Shape.Label capture_2) (liftHom (LinearMap.snd
                                                                                                     (Grid.𝕜 capture.g) capture_1.Sig capture_2.Sig)) : Shot ((Bundle.ctx x).Ω (α := Catalog.Sym (Catalog.tokens capture.C))) }))) w) ((fun
                                      (w : Oracle.World) => (∑ i : (Bundle.ctx (Coin.batch (Pick.i capture x))).I, Db.rate (α := Catalog.Sym (Catalog.tokens capture.C)) (capture.reader.table (E := capture.extra) (book := capture.book) w)
                                      ((Bundle.ctx (Coin.batch (Pick.i capture x))).toSlotList (α := Catalog.Sym (Catalog.tokens capture.C)).slot i) : ℝ)) w)| ≤ (Nat.cast capture.s.M)⁻¹ from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Input.shapes z
        let q20 := batches (prod a b)
        let q36 := fixed ℝ
        let q37 := Scan.one (scan x (snd a b))
        let q38 := Reel.reader q37
        let q40 := stage (Stamp.batch (high x))
        let q41 := Stage.rateRead q40
        have q56 := @Scan.tap._proof_1 z (stage x) (scan x (snd a b)) (cold z) 1
        have q106 := fun (q73 : ShelfModel.Stage) => have q104 := (fun (q74 : ShelfModel.Sample → Frame) (q75 : Rep q73 z.f q74) => have q102 := (fun (q76 : Reidx q73) (q77 : (i : ShelfModel.Sample) → Shape (q74 (q76.run i)).g)
          (q78 : Rep q76.stage a.val q77) => have q100 := (fun (q79 : Reidx q76.stage) (q80 : (i : ShelfModel.Sample) → Shape (q74 (q76.run (q79.run i))).g) (q81 : Rep q79.stage b.val q80) => have q82 := (Transfer.Prog.models_push _
          (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q74 (q76.run (q79.run i))) (@Transfer.Prog.models_empty q79.stage) (Rep.reidx (Rep.reidx q75 q76) q79) :); have q83 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) q7 _ a.val _ (fun i => q77 (q79.run i)) q82 (@Rep.reidx _ q7 _ a.val q77 q78 q79) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ q80 q83 q81 :);
          have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ ((prod a b).val) _ (fun i => Shape.prod (q77 (q79.run i))
          (q80 i)) q82 q85 :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q86 :); have q99 := (fun (q88 : Reidx q79.stage) (q89 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q74
          (q76.run (q79.run (q88.run i)))).C) (Shape.prod (q77 (q79.run (q88.run i))) (q80 (q88.run i)))) (q90 : Rep q88.stage x q89) => have q91 := (Rep.reidx (Rep.reidx (Rep.reidx q75 q76) q79) q88 :);
          have q92 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q74 (q76.run (q79.run (q88.run i)))) (@Transfer.Prog.models_empty q88.stage) q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) q7 _ a.val _ (fun i => q77 (q79.run (q88.run i))) q92 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q77 q78 q79) q88) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i =>
          q80 (q88.run i)) q93 (Rep.reidx q81 q88) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q20 _ x _ q89 q94 q90 :); have q96 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) q7 _ b.val _ (fun i => q80 (q88.run i)) q92 (Rep.reidx q81 q88) :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ q96 :); have q98 := (@Transfer.Prog.fits q88.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) (fun ρ => Coin ρ.1.1.1.2 ρ.1.2) (fun ρ => Pick.i ρ.1.1.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q20 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
          Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) b.val) x) (stamps b) (fun i =>
          ⟨⟨⟨⟨PUnit.unit, q74 (q76.run (q79.run (q88.run i)))⟩, q77 (q79.run (q88.run i))⟩, q80 (q88.run i)⟩, q89 i⟩) q95 q97 :); (Transfer.doneBase q88.stage _ q98 :) :); (Transfer.discharge _ _ q20 _ _ q87 q99 :) :);
          (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q73 _ _ z.f q74 q75 q76))) q100 :) :);
          (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q73 _ _ _ _ (@Transfer.Prog.models_push q73 (PUnit.{1}) _ _ _ z.f _ q74 (@Transfer.Prog.models_empty q73) q75)) q102 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 (Type 2) Frame) q104 :)
        have q142 := fun (q1 : ShelfModel.Stage) => have q140 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q138 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
          (q6 : Rep q4.stage a.val q5) => have q136 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q8.run i))).g) (q10 : Rep q8.stage b.val q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5
          (q8.run i)) q11 (@Rep.reidx _ q7 _ a.val q5 q6 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
          (Input.pairShape._proof_1 z a.val b.val) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ ((prod a b).val) _ (fun i => Shape.prod (q5 (q8.run i)) (q9 i)) q11 q14 :);
          have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q15 :); have q135 := (fun (q17 : Reidx q8.stage) (q18 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q8.run
          (q17.run i)))).C) (Shape.prod (q5 (q8.run (q17.run i))) (q9 (q17.run i)))) (q19 : Rep q17.stage x q18) =>
          have q129 : (∀ (q21 : Obj.El Oracle.Worlds), ∀ (q22 : Reidx q17.stage), ∀ (q23 : ShelfModel.Sample → Oracle.World), (Rep q22.stage q21 q23) → @Transfer.Tr q22.stage (cutting x q21 → Transfer.Prog.readProp
            ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q36 (Transfer.Prog.push Unit (fun ρ => ℝ) q36 Transfer.Prog.empty |ieval q38 q21 - ieval q41 q21|) (Input.M z)⁻¹)) (fun
            (i : ShelfModel.Sample) => (@Pick.Cut (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst ((_ : Unit) × Frame) (fun ρ => Shape ρ.snd.g) (@Sigma.fst ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) (fun ρ => Shape ρ.fst.snd.g) (@Sigma.fst
            ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ => Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst
            ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ => Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q17.run (q22.run i))))⟩, q5
            (q8.run (q17.run (q22.run i)))⟩, q9 (q17.run (q22.run i))⟩, q18 (q22.run i)⟩, q23 i⟩)))))) (@Sigma.snd ((_ : Unit) × Frame) (fun ρ => Shape ρ.snd.g) (@Sigma.fst ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) (fun ρ =>
            Shape ρ.fst.snd.g) (@Sigma.fst ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ => Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst
            ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ => Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q17.run (q22.run i))))⟩, q5
            (q8.run (q17.run (q22.run i)))⟩, q9 (q17.run (q22.run i))⟩, q18 (q22.run i)⟩, q23 i⟩))))) (@Sigma.snd ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) (fun ρ => Shape ρ.fst.snd.g) (@Sigma.fst
            ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ => Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst
            ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ => Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q17.run (q22.run i))))⟩, q5
            (q8.run (q17.run (q22.run i)))⟩, q9 (q17.run (q22.run i))⟩, q18 (q22.run i)⟩, q23 i⟩)))) (@Sigma.snd ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ => Bundle (Catalog.tokens ρ.fst.fst.snd.C)
            (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ => Oracle.World) (⟨⟨⟨⟨⟨(), q2
            (q4.run (q8.run (q17.run (q22.run i))))⟩, q5 (q8.run (q17.run (q22.run i)))⟩, q9 (q17.run (q22.run i))⟩, q18 (q22.run i)⟩, q23 i⟩))) (@Reader.table (@Frame.toPalette (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst
            ((_ : Unit) × Frame) (fun ρ => Shape ρ.snd.g) (@Sigma.fst ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) (fun ρ => Shape ρ.fst.snd.g) (@Sigma.fst ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ => Bundle
            (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd))
            (fun ρ => Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q17.run (q22.run i))))⟩, q5 (q8.run (q17.run (q22.run i)))⟩, q9 (q17.run (q22.run i))⟩, q18 (q22.run i)⟩, q23 i⟩))))))) (@Frame.extra (@Sigma.snd Unit (fun ρ => Frame)
            (@Sigma.fst ((_ : Unit) × Frame) (fun ρ => Shape ρ.snd.g) (@Sigma.fst ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) (fun ρ => Shape ρ.fst.snd.g) (@Sigma.fst ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g)
            (fun ρ => Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C)
            (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ => Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q17.run (q22.run i))))⟩, q5 (q8.run (q17.run (q22.run i)))⟩, q9 (q17.run (q22.run i))⟩, q18 (q22.run i)⟩, q23 i⟩))))))) (@Frame.book
            (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst ((_ : Unit) × Frame) (fun ρ => Shape ρ.snd.g) (@Sigma.fst ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) (fun ρ => Shape ρ.fst.snd.g) (@Sigma.fst
            ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ => Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst
            ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ => Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q17.run (q22.run i))))⟩, q5
            (q8.run (q17.run (q22.run i)))⟩, q9 (q17.run (q22.run i))⟩, q18 (q22.run i)⟩, q23 i⟩))))))) (@Frame.reader (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst ((_ : Unit) × Frame) (fun ρ => Shape ρ.snd.g) (@Sigma.fst
            ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) (fun ρ => Shape ρ.fst.snd.g) (@Sigma.fst ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ => Bundle (Catalog.tokens ρ.fst.fst.snd.C)
            (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ => Oracle.World) (⟨⟨⟨⟨⟨(), q2
            (q4.run (q8.run (q17.run (q22.run i))))⟩, q5 (q8.run (q17.run (q22.run i)))⟩, q9 (q17.run (q22.run i))⟩, q18 (q22.run i)⟩, q23 i⟩))))))) (@Sigma.snd
            ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ => Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q17.run (q22.run i))))⟩, q5
            (q8.run (q17.run (q22.run i)))⟩, q9 (q17.run (q22.run i))⟩, q18 (q22.run i)⟩, q23 i⟩)))) → @LE.le ℝ _ (@Sigma.snd Unit (fun ρ => ℝ) (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (@Sigma.mk ((_ : Unit) × ℝ) (fun ρ => ℝ)
            (@Sigma.mk Unit (fun ρ => ℝ) () (@abs ℝ _ _ (@HSub.hSub ℝ ℝ ℝ _ (@Db.fare (Catalog.Slot (Catalog.tokens (q2 (q4.run (q8.run (q17.run (q22.run i))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q17.run
            (q22.run i))))).C)) (Bundle.ctx (q18 (q22.run i))) ((q2 (q4.run (q8.run (q17.run (q22.run i))))).K) ((q2 (q4.run (q8.run (q17.run (q22.run i))))).reader.table (q23 i)) none (@Tape.tap (Catalog.Slot (Catalog.tokens (q2 (q4.run
            (q8.run (q17.run (q22.run i))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q17.run (q22.run i))))).C)) (Clock.ports (q2 (q4.run (q8.run (q17.run (q22.run i))))).K none) (Bundle.ctx (q18 (q22.run i))) 1 (@Shot.Dest
            ((Bundle.ctx (q18 (q22.run i))).Ω) ({ Dest := Shape.Label (q9 (q17.run (q22.run i))), fn := DFunLike.coe (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q5 (q8.run (q17.run (q22.run i)))).Sig (q9
            (q17.run (q22.run i))).Sig)) })) (@Shot.fn ((Bundle.ctx (q18 (q22.run i))).Ω) ({ Dest := Shape.Label (q9 (q17.run (q22.run i))), fn := DFunLike.coe (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q17.run (q22.run i))))).g)
            (q5 (q8.run (q17.run (q22.run i)))).Sig (q9 (q17.run (q22.run i))).Sig)) })))) (∑ i_1, Db.rate ((q2 (q4.run (q8.run (q17.run (q22.run i))))).reader.table (q23 i)) ((Bundle.ctx (Coin.batch (Pick.i (q2 (q4.run (q8.run (q17.run
            (q22.run i))))) (q18 (q22.run i))))).slot i_1))))) ((Nat.cast (q2 (q4.run (q8.run (q17.run (q22.run i))))).s.M)⁻¹)))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (@Sigma.mk ((_ : Unit) × ℝ) (fun ρ => ℝ) (@Sigma.mk Unit (fun ρ =>
            ℝ) () (@abs ℝ _ _ (@HSub.hSub ℝ ℝ ℝ _ (@Db.fare (Catalog.Slot (Catalog.tokens (q2 (q4.run (q8.run (q17.run (q22.run i))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q17.run (q22.run i))))).C)) (Bundle.ctx (q18
            (q22.run i))) ((q2 (q4.run (q8.run (q17.run (q22.run i))))).K) ((q2 (q4.run (q8.run (q17.run (q22.run i))))).reader.table (q23 i)) none (@Tape.tap (Catalog.Slot (Catalog.tokens (q2 (q4.run (q8.run (q17.run (q22.run i))))).C))
            (Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q17.run (q22.run i))))).C)) (Clock.ports (q2 (q4.run (q8.run (q17.run (q22.run i))))).K none) (Bundle.ctx (q18 (q22.run i))) 1 (@Shot.Dest ((Bundle.ctx (q18 (q22.run i))).Ω)
            ({ Dest := Shape.Label (q9 (q17.run (q22.run i))), fn := DFunLike.coe (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q5 (q8.run (q17.run (q22.run i)))).Sig (q9 (q17.run (q22.run i))).Sig)) }))
            (@Shot.fn ((Bundle.ctx (q18 (q22.run i))).Ω) ({ Dest := Shape.Label (q9 (q17.run (q22.run i))), fn := DFunLike.coe (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q5 (q8.run (q17.run
            (q22.run i)))).Sig (q9 (q17.run (q22.run i))).Sig)) })))) (∑ i_1, Db.rate ((q2 (q4.run (q8.run (q17.run (q22.run i))))).reader.table (q23 i)) ((Bundle.ctx (Coin.batch (Pick.i (q2 (q4.run (q8.run (q17.run (q22.run i))))) (q18
            (q22.run i))))).slot i_1))))) ((Nat.cast (q2 (q4.run (q8.run (q17.run (q22.run i))))).s.M)⁻¹))))) := (fun (q21 : Obj.El Oracle.Worlds) (q22 : Reidx q17.stage) (q23 : ShelfModel.Sample → Oracle.World)
          (q24 : Rep q22.stage q21 q23) => have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q17) q22 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q17.run
          (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q25 :); have q27 := (Rep.reidx (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q17) q22 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q17.run (q22.run i)))) q26 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q17.run (q22.run i))) q28 (@Rep.reidx _ q7 _ b.val _
          (@Rep.reidx _ q7 _ b.val q9 q10 q17) q22) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q20 _ x _ (fun i => q18 (q22.run i)) q29
          (@Rep.reidx _ q20 _ x q18 q19 q22) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ q21 _ q23 q30 q24 :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => Pick.Cut ρ.1.1.1.1.2 ρ.1.2
          (ρ.1.1.1.1.2.reader.table ρ.2)) _ _ q31 :); let q39 := (ieval q38 q21 :); let q42 := (ieval q41 q21 :); let q43 := (q39 - q42 :); have q48 := (fun (q33 : ShelfModel.Stage) => have q46 := (fun (q34 : ShelfModel.Sample → ℝ)
          (q35 : Rep q33 q43 q34) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q36 _ q43 _ q34 (@Transfer.Prog.models_empty q33) q35 :); have q45 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q36 _ q44
          (@Transfer.tr_std q33 Type ℝ) :); (Transfer.doneBase q33 _ q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33 Type ℝ) q46 :) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _
          (Input.pairShape._proof_1 z a.val b.val) _ (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _ q26 q27) (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val q9 q10 q17) q22)) :);
          have q50 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ ((prod a b).val) _ (fun i => Shape.prod (q5 (q8.run (q17.run (q22.run i)))) (q9 (q17.run (q22.run i)))) q26 q49 :); have q51 := (Transfer.Prog.models_push _
          (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q20 _ x _ (fun i => q18 (q22.run i)) q50 (@Rep.reidx _ q20 _ x q18 q19 q22) :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z (prod a b) x) _ q51 :);
          have q53 := (@Transfer.Prog.models_push q22.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f)
          (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q17.run (q22.run i))))⟩) (fun i => Bundle.ctx (q18 (q22.run i))) q26 q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (cold._proof_1 z) _ q26 :);
          have q55 := (@Transfer.Prog.models_push q22.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx
          (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x)) (cold z) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q17.run
          (q22.run i))))⟩, Bundle.ctx (q18 (q22.run i))⟩) (fun i => none) q53 q54 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_7 z a b) _ q29 :); have q58 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.1.1.2.g) q7 _ b.val _ (fun i => q9 (q17.run (q22.run i))) q51 (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val q9 q10 q17) q22) :); have q59 := (@Transfer.Prog.models_push q22.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.2) (Input.Map z (prod a b) b) (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) q20 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (prod a b).val) x) b.val) (snd a b)
          (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q17.run (q22.run i))))⟩, Shape.prod (q5 (q8.run (q17.run (q22.run i)))) (q9 (q17.run (q22.run i)))⟩, q18 (q22.run i)⟩, q9 (q17.run (q22.run i))⟩) (fun i => LinearMap.snd (Grid.𝕜 (q2
          (q4.run (q8.run (q17.run (q22.run i))))).g) (q5 (q8.run (q17.run (q22.run i)))).Sig (q9 (q17.run (q22.run i))).Sig) q58 q57 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@scan._proof_1 z (prod a b) x b (snd a b)) _ q59 :);
          have q61 := (@Transfer.Prog.models_push q22.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (cold z) (fun i =>
          ⟨PUnit.unit, q2 (q4.run (q8.run (q17.run (q22.run i))))⟩) (fun i => none) q26 q54 :); have q62 := (@Transfer.Prog.models_push q22.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (cold z)) (stage x)
          (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q17.run (q22.run i))))⟩, none⟩) (fun i => Bundle.ctx (q18 (q22.run i))) q61 q52 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q36 _ 1 _ (fun i => 1) q62
          (@Transfer.tr_std q22.stage ℝ 1) :); have q64 := (@Transfer.Prog.models_push q22.stage ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) (scans
          (stage x)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) q36 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx
          (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (cold z))
          (stage x)) 1) (scan x (snd a b)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q17.run (q22.run i))))⟩, none⟩, Bundle.ctx (q18 (q22.run i))⟩, 1⟩) (fun i =>
          { Dest := Shape.Label (q9 (q17.run (q22.run i))), fn := DFunLike.coe (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q5 (q8.run (q17.run (q22.run i)))).Sig (q9 (q17.run
          (q22.run i))).Sig)) }) q63 q60 :); have q65 := (@Transfer.Prog.models_push q22.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2
          (Clock.ports ρ.1.1.2.K ρ.2)) (tapes (stage x) (cold z)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x)) (cold z)) q37 (fun i => ⟨⟨⟨PUnit.unit, q2
          (q4.run (q8.run (q17.run (q22.run i))))⟩, Bundle.ctx (q18 (q22.run i))⟩, none⟩) (fun (i : ShelfModel.Sample) => Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q17.run (q22.run i))))).C)) (Bundle.ctx (q18
          (q22.run i))) (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q17.run (q22.run i))))).C)) (Bundle.ctx (q18
          (q22.run i)))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (Shape.prod (q5
                             (q8.run (q17.run (q22.run i)))) (q9 (q17.run (q22.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run
                             (q17.run (q22.run i))))).g) (Shape.prod (q5 (q8.run (q17.run (q22.run i)))) (q9 (q17.run (q22.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i)))) (liftHom
          (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q5 (q8.run (q17.run (q22.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q17.run
          (q22.run i))))).g) (q9 (q17.run (q22.run i)))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                                           (q17.run (q22.run i))))).g) (Shape.prod (q5 (q8.run (q17.run (q22.run i)))) (q9 (q17.run (q22.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q17.run
                                                                           (q22.run i))))).g) (q9 (q17.run (q22.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (Shape.prod (q5 (q8.run (q17.run
                                                                           (q22.run i)))) (q9 (q17.run (q22.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i)))) (liftHom (LinearMap.snd
          (Grid.𝕜 (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q5 (q8.run (q17.run (q22.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9
          (q17.run (q22.run i)))))) })) q55 (Transfer.Prog.rep_read _ _ _ _ _ q56 _ q64) :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z (stage x) (cold z) q37) _ q65 :); have q67 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q22.stage) (@Transfer.tr_std q22.stage Type Oracle.World) :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ q36 _ (fun i => ℝ) q67 (@Transfer.tr_std q22.stage Type ℝ) :); have q69 := (@Transfer.Prog.models_push q22.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
          (NSA.Arr Oracle.Worlds q36) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q36) q38
          (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun (i : ShelfModel.Sample) (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q17.run (q22.run i))))).C)) (c := Bundle.ctx (q18 (q22.run i)))
          (Reader.table (E := (q2 (q4.run (q8.run (q17.run (q22.run i))))).extra) (book := (q2 (q4.run (q8.run (q17.run (q22.run i))))).book) (q2 (q4.run (q8.run (q17.run (q22.run i))))).reader w) none (Tape.tap (α := Catalog.Sym
          (Catalog.tokens (q2 (q4.run (q8.run (q17.run (q22.run i))))).C)) (Bundle.ctx (q18 (q22.run i))) (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q17.run
          (q22.run i))))).C)) (Bundle.ctx (q18 (q22.run i)))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q17.run
                                                                  (q22.run i))))).g) (Shape.prod (q5 (q8.run (q17.run (q22.run i)))) (q9 (q17.run (q22.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9
                                                                  (q17.run (q22.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (Shape.prod (q5 (q8.run (q17.run (q22.run i)))) (q9 (q17.run
                                                                  (q22.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i)))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q17.run
          (q22.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q5 (q8.run (q17.run (q22.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i)))))) })
          (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (Shape.prod (q5 (q8.run
                       (q17.run (q22.run i)))) (q9 (q17.run (q22.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q17.run
                       (q22.run i))))).g) (Shape.prod (q5 (q8.run (q17.run (q22.run i)))) (q9 (q17.run (q22.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i)))) (liftHom (LinearMap.snd
          (Grid.𝕜 (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q5 (q8.run (q17.run (q22.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9
          (q17.run (q22.run i)))))) }))) q68 q66 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q21 _ q23 q69 q24 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 Oracle.Worlds q36 q38 q21) _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q36 _ q39 _ (fun (i : ShelfModel.Sample) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q17.run
          (q22.run i))))).C)) (c := Bundle.ctx (q18 (q22.run i))) (Reader.table (E := (q2 (q4.run (q8.run (q17.run (q22.run i))))).extra) (book := (q2 (q4.run (q8.run (q17.run (q22.run i))))).book) (q2 (q4.run (q8.run (q17.run
          (q22.run i))))).reader (q23 i)) none (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q17.run (q22.run i))))).C)) (Bundle.ctx (q18 (q22.run i))) (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := Ctx.Ω
          (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q17.run (q22.run i))))).C)) (Bundle.ctx (q18
          (q22.run i)))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (Shape.prod (q5
                             (q8.run (q17.run (q22.run i)))) (q9 (q17.run (q22.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run
                             (q17.run (q22.run i))))).g) (Shape.prod (q5 (q8.run (q17.run (q22.run i)))) (q9 (q17.run (q22.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i)))) (liftHom
          (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q5 (q8.run (q17.run (q22.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q17.run
          (q22.run i))))).g) (q9 (q17.run (q22.run i)))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                                           (q17.run (q22.run i))))).g) (Shape.prod (q5 (q8.run (q17.run (q22.run i)))) (q9 (q17.run (q22.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q17.run
                                                                           (q22.run i))))).g) (q9 (q17.run (q22.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (Shape.prod (q5 (q8.run (q17.run
                                                                           (q22.run i)))) (q9 (q17.run (q22.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i)))) (liftHom (LinearMap.snd
          (Grid.𝕜 (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q5 (q8.run (q17.run (q22.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9
          (q17.run (q22.run i)))))) }))) (@Transfer.Prog.models_empty q22.stage) q71 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q106) _ q30 :); have q108 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) q7 _ b.val _ (fun i => q9 (q17.run (q22.run i))) q26 (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val q9 q10 q17) q22) :); have q109 := (@Transfer.Prog.models_push q22.stage
          ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (stamps b) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) b.val) (high x) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q17.run (q22.run i))))⟩, q9 (q17.run (q22.run i))⟩) (fun i => Pick.i (q2 (q4.run (q8.run (q17.run (q22.run i))))) (q18
          (q22.run i))) q108 q107 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stamp.batch._proof_1 z b (high x)) _ q109 :); have q111 := (@Transfer.Prog.models_push q22.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
          Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches b) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) b.val) (Stamp.batch
          (high x)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q17.run (q22.run i))))⟩, q9 (q17.run (q22.run i))⟩) (fun i => Coin.batch (Pick.i (q2 (q4.run (q8.run (q17.run (q22.run i))))) (q18 (q22.run i)))) q108 q110 :);
          have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z b (Stamp.batch (high x))) _ q111 :); have q113 := (@Transfer.Prog.models_push q22.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q40 (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q17.run (q22.run i))))⟩) (fun i => Bundle.ctx (Coin.batch
          (Pick.i (q2 (q4.run (q8.run (q17.run (q22.run i))))) (q18 (q22.run i))))) q26 q112 :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.rateRead._proof_1 z q40) _ q113 :); have q115 := (@Transfer.Prog.models_push q22.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr Oracle.Worlds q36) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q36) q41 (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q17.run (q22.run i))))).reader.table w) ((Bundle.ctx (Coin.batch
          (Pick.i (q2 (q4.run (q8.run (q17.run (q22.run i))))) (q18 (q22.run i))))).slot i_1)) q68 q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q21 _ q23 q115 q24 :);
          have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds q36 q41 q21) _ q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q36 _ q42 _ (fun i => ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q17.run
          (q22.run i))))).reader.table (q23 i)) ((Bundle.ctx (Coin.batch (Pick.i (q2 (q4.run (q8.run (q17.run (q22.run i))))) (q18 (q22.run i))))).slot i_1)) q72 q117 :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instSubHy._proof_1 ℝ Real.instSub q39 q42) _ q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q36 _ q43 _ (fun (i : ShelfModel.Sample) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q17.run
          (q22.run i))))).C)) (c := Bundle.ctx (q18 (q22.run i))) (Reader.table (E := (q2 (q4.run (q8.run (q17.run (q22.run i))))).extra) (book := (q2 (q4.run (q8.run (q17.run (q22.run i))))).book) (q2 (q4.run (q8.run (q17.run
          (q22.run i))))).reader (q23 i)) none (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q17.run (q22.run i))))).C)) (Bundle.ctx (q18 (q22.run i))) (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := Ctx.Ω
          (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q17.run (q22.run i))))).C)) (Bundle.ctx (q18
          (q22.run i)))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (Shape.prod (q5
                             (q8.run (q17.run (q22.run i)))) (q9 (q17.run (q22.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run
                             (q17.run (q22.run i))))).g) (Shape.prod (q5 (q8.run (q17.run (q22.run i)))) (q9 (q17.run (q22.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i)))) (liftHom
                             (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q5 (q8.run (q17.run (q22.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run
                             (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i)))))) : Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q17.run (q22.run i))))).C)) (Bundle.ctx (q18 (q22.run i)))) })
          (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (Shape.prod (q5 (q8.run
                       (q17.run (q22.run i)))) (q9 (q17.run (q22.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q17.run
                       (q22.run i))))).g) (Shape.prod (q5 (q8.run (q17.run (q22.run i)))) (q9 (q17.run (q22.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i)))) (liftHom (LinearMap.snd
                       (Grid.𝕜 (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q5 (q8.run (q17.run (q22.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q17.run
                       (q22.run i))))).g) (q9 (q17.run (q22.run i)))))) : Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q17.run (q22.run i))))).C)) (Bundle.ctx (q18 (q22.run i)))) })) - ∑ i_1 : (Bundle.ctx (Coin.batch
          (Pick.i (q2 (q4.run (q8.run (q17.run (q22.run i))))) (q18 (q22.run i))))).I, Db.rate (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q17.run (q22.run i))))).C)) (Reader.table (E := (q2 (q4.run (q8.run (q17.run
          (q22.run i))))).extra) (book := (q2 (q4.run (q8.run (q17.run (q22.run i))))).book) (q2 (q4.run (q8.run (q17.run (q22.run i))))).reader (q23 i)) (SlotList.slot (Ctx.toSlotList (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run
          (q17.run (q22.run i))))).C)) (Bundle.ctx (Coin.batch (Pick.i (q2 (q4.run (q8.run (q17.run (q22.run i))))) (q18 (q22.run i)))))) i_1)) (@Transfer.Prog.models_empty q22.stage) q119 :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q48) _ q120 :); have q122 := (Transfer.rep_rewrite _ _ _ (@internal_abs ℝ _ _ _) _ _ q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q36 _ (|q43|) _ (fun (i : ShelfModel.Sample) => |Db.fare
          (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q17.run (q22.run i))))).C)) (c := Bundle.ctx (q18 (q22.run i))) (Reader.table (E := (q2 (q4.run (q8.run (q17.run (q22.run i))))).extra) (book := (q2 (q4.run (q8.run (q17.run
          (q22.run i))))).book) (q2 (q4.run (q8.run (q17.run (q22.run i))))).reader (q23 i)) none (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q17.run (q22.run i))))).C)) (Bundle.ctx (q18 (q22.run i))) (OfNat.ofNat
          (nat_lit 1)) (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q17.run (q22.run i))))).C)) (Bundle.ctx (q18
          (q22.run i)))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (Shape.prod (q5
                             (q8.run (q17.run (q22.run i)))) (q9 (q17.run (q22.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run
                             (q17.run (q22.run i))))).g) (Shape.prod (q5 (q8.run (q17.run (q22.run i)))) (q9 (q17.run (q22.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i)))) (liftHom
                             (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q5 (q8.run (q17.run (q22.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run
                             (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i)))))) : Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q17.run (q22.run i))))).C)) (Bundle.ctx (q18 (q22.run i)))) })
          (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (Shape.prod (q5 (q8.run
                       (q17.run (q22.run i)))) (q9 (q17.run (q22.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q17.run
                       (q22.run i))))).g) (Shape.prod (q5 (q8.run (q17.run (q22.run i)))) (q9 (q17.run (q22.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q9 (q17.run (q22.run i)))) (liftHom (LinearMap.snd
                       (Grid.𝕜 (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q17.run (q22.run i))))).g) (q5 (q8.run (q17.run (q22.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q17.run
                       (q22.run i))))).g) (q9 (q17.run (q22.run i)))))) : Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q17.run (q22.run i))))).C)) (Bundle.ctx (q18 (q22.run i)))) })) - ∑ i_1 : (Bundle.ctx (Coin.batch
          (Pick.i (q2 (q4.run (q8.run (q17.run (q22.run i))))) (q18 (q22.run i))))).I, Db.rate (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q17.run (q22.run i))))).C)) (Reader.table (E := (q2 (q4.run (q8.run (q17.run
          (q22.run i))))).extra) (book := (q2 (q4.run (q8.run (q17.run (q22.run i))))).book) (q2 (q4.run (q8.run (q17.run (q22.run i))))).reader (q23 i)) (SlotList.slot (Ctx.toSlotList (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run
          (q17.run (q22.run i))))).C)) (Bundle.ctx (Coin.batch (Pick.i (q2 (q4.run (q8.run (q17.run (q22.run i))))) (q18 (q22.run i)))))) i_1)|) (@Transfer.Prog.models_empty q22.stage) q122 :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _
          (Input.M._proof_1 z) _ q26 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q36 _ (Input.M z) _ (fun i => Nat.cast (q2 (q4.run (q8.run (q17.run (q22.run i))))).s.M) (@Transfer.Prog.models_empty q22.stage) q124 :);
          have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (Input.M z)) _ q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q36 _ ((Input.M z)⁻¹) _ (fun i => (Nat.cast (q2 (q4.run (q8.run
          (q17.run (q22.run i))))).s.M)⁻¹) q123 q126 :); have q128 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q127 :); (Transfer.tr_arrow (cutting x q21) _ _ _ q32 q128 :) :);
          have q130 := (@Transfer.tr_all q17.stage Oracle.Worlds (fun i => Oracle.World) (fun w => cutting x w → |ieval q38 w - ieval q41 w| ≤ (Input.M z)⁻¹) (fun (i : ShelfModel.Sample) (w : Oracle.World) => Pick.Cut (q2 (q4.run (q8.run
          (q17.run i)))) (q18 i) (Reader.table (E := (q2 (q4.run (q8.run (q17.run i)))).extra) (book := (q2 (q4.run (q8.run (q17.run i)))).book) (q2 (q4.run (q8.run (q17.run i)))).reader w) → |Db.fare (α := Catalog.Sym (Catalog.tokens (q2
          (q4.run (q8.run (q17.run i)))).C)) (Reader.table (E := (q2 (q4.run (q8.run (q17.run i)))).extra) (book := (q2 (q4.run (q8.run (q17.run i)))).book) (q2 (q4.run (q8.run (q17.run i)))).reader w) none (Tape.tap (α := Catalog.Sym
          (Catalog.tokens (q2 (q4.run (q8.run (q17.run i)))).C)) (Bundle.ctx (q18 i)) (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := (Bundle.ctx (q18 i)).Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run
          (q17.run i)))).C))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q17.run i)))).g) (q9 (q17.run i)), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q17.run i)))).g) (Shape.prod (q5 (q8.run (q17.run i))) (q9
                                  (q17.run i))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q17.run i)))).g) (q9 (q17.run i))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q17.run i)))).g) (Shape.prod (q5 (q8.run (q17.run i))) (q9
                                  (q17.run i)))) => Shape.Label (g := (q2 (q4.run (q8.run (q17.run i)))).g) (q9 (q17.run i))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q17.run i)))).g) (Shape.Sig (g := (q2 (q4.run (q8.run
                                  (q17.run i)))).g) (q5 (q8.run (q17.run i)))) (Shape.Sig (g := (q2 (q4.run (q8.run (q17.run i)))).g) (q9 (q17.run i))))) : Shot ((Bundle.ctx (q18 i)).Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run
          (q17.run i)))).C))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q17.run i)))).g) (q9 (q17.run i)), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q17.run i)))).g) (Shape.prod (q5 (q8.run
                                              (q17.run i))) (q9 (q17.run i))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q17.run i)))).g) (q9 (q17.run i))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q17.run i)))).g) (Shape.prod
                                              (q5 (q8.run (q17.run i))) (q9 (q17.run i)))) => Shape.Label (g := (q2 (q4.run (q8.run (q17.run i)))).g) (q9 (q17.run i))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q17.run i)))).g)
                                              (Shape.Sig (g := (q2 (q4.run (q8.run (q17.run i)))).g) (q5 (q8.run (q17.run i)))) (Shape.Sig (g := (q2 (q4.run (q8.run (q17.run i)))).g) (q9 (q17.run i))))) : Shot ((Bundle.ctx (q18 i)).Ω
          (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q17.run i)))).C))) })) - ∑ i_1 : (Bundle.ctx (Coin.batch (Pick.i (q2 (q4.run (q8.run (q17.run i)))) (q18 i)))).I, Db.rate (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run
          (q17.run i)))).C)) (Reader.table (E := (q2 (q4.run (q8.run (q17.run i)))).extra) (book := (q2 (q4.run (q8.run (q17.run i)))).book) (q2 (q4.run (q8.run (q17.run i)))).reader w) ((Bundle.ctx (Coin.batch (Pick.i (q2 (q4.run (q8.run
          (q17.run i)))) (q18 i)))).toSlotList (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q17.run i)))).C)).slot i_1)| ≤ (Nat.cast (q2 (q4.run (q8.run (q17.run i)))).s.M)⁻¹)
          (@Transfer.tr_std q17.stage Type Oracle.World) q129 :); have q133 := (fun (q131 : ShelfModel.Sample) => @q0 (q2 (q4.run (q8.run (q17.run q131)))) (q5 (q8.run (q17.run q131))) (q9 (q17.run q131)) (q18 q131) :);
          (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q130 q133) :) :); (Transfer.discharge _ _ q20 _ _ q16 q135 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q136 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q138 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q140 :)
        exact Transfer.doneClose _ _ q142); clear x high_eq h; intro capture capture capture x); exact fun _ k => k.proj

theorem low_eq (h : x.Ready) :
    (x.low.batch.sale ω h.low).image (inl a b) = (x.sale ω h).ker (snd a b) := by
  apply HX.Zone.eq_of_le_of_dim_ge
  · have le : (x.low.batch.sale ω h.low).image (inl a b) ≤ x.sale ω h := by
      rw [← sup_dim_test]
      refine reads_slack (fringe_sale ..).reads (dim_reads ..) (cut_on h) (prod a b) ?_
      (suffices q0 : ∀ (capture : Frame) (capture_1 capture_2 : Shape capture.g) {x : Bundle (Catalog.tokens capture.C) (Shape.prod capture_1 capture_2)} (w : Oracle.World), Pick.Cut capture x (capture.reader.table (E := capture.extra)
         (book := capture.book) w) → (fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens capture.C)) (capture.reader.table (E := capture.extra) (book := capture.book) w) none (Tape.tap (α := Catalog.Sym
         (Catalog.tokens capture.C)) (Bundle.ctx (Bundle.prod x (Coin.batch (Pick.k capture x)))) (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := (Bundle.ctx (Bundle.prod x (Coin.batch (Pick.k capture x)))).Ω (α := Catalog.Sym
         (Catalog.tokens capture.C))) { Dest := Shape.Label (Shape.prod capture_1 capture_2), fn := DFunLike.coe (β := fun (x : Shape.Label (Shape.prod (Shape.prod capture_1 capture_2) capture_1)) => Shape.Label
                                          (Shape.prod capture_1 capture_2)) (liftHom (HSub.hSub (α := Shape.Hom (Shape.prod (Shape.prod capture_1 capture_2) capture_1) (Shape.prod capture_1 capture_2)) (LinearMap.fst (Grid.𝕜 capture.g)
         (Shape.prod capture_1 capture_2).Sig capture_1.Sig) (LinearMap.inl (Grid.𝕜 capture.g) capture_1.Sig capture_2.Sig ∘ₗ LinearMap.snd (Grid.𝕜 capture.g) (Shape.prod capture_1 capture_2).Sig capture_1.Sig))) })
         (Shot.fn { Dest := Shape.Label (Shape.prod capture_1 capture_2), fn := DFunLike.coe (β := fun (x : Shape.Label (Shape.prod (Shape.prod capture_1 capture_2) capture_1)) => Shape.Label (Shape.prod capture_1 capture_2)) (liftHom
         (HSub.hSub (α := Shape.Hom (Shape.prod (Shape.prod capture_1 capture_2) capture_1) (Shape.prod capture_1 capture_2)) (LinearMap.fst (Grid.𝕜 capture.g) (Shape.prod capture_1 capture_2).Sig capture_1.Sig) (LinearMap.inl
         (Grid.𝕜 capture.g) capture_1.Sig capture_2.Sig ∘ₗ LinearMap.snd (Grid.𝕜 capture.g) (Shape.prod capture_1 capture_2).Sig capture_1.Sig))) }))) w ≤ (fun (w : Oracle.World) => (∑ i : (Bundle.ctx x).I, Db.rate (α := Catalog.Sym
         (Catalog.tokens capture.C)) (capture.reader.table (E := capture.extra) (book := capture.book) w) ((Bundle.ctx x).toSlotList (α := Catalog.Sym (Catalog.tokens capture.C)).slot i) : ℝ)) w + ((Nat.cast capture.s.M)⁻¹ + Shape.vol
         (Shape.prod capture_1 capture_2) / Nat.cast capture.s.G) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q7 := Input.shapes z
          let q15 : (Input.Reg z) := prod a b
          let q21 := batches q15
          let q34 := fixed ℝ
          let q35 : (Input.Reg z) := prod q15 a
          let q36 := pair x (Stamp.batch (low x))
          let q37 := stage q36
          let q38 := inl a b
          let q39 := fringe x (Stamp.batch (low x)) q38
          let q40 := Scan.one q39
          let q41 := Reel.reader q40
          have q79 := fun (q47 : ShelfModel.Stage) => have q77 := (fun (q48 : ShelfModel.Sample → Frame) (q49 : Rep q47 z.f q48) => have q75 := (fun (q50 : Reidx q47) (q51 : (i : ShelfModel.Sample) → Shape (q48 (q50.run i)).g)
            (q52 : Rep q50.stage a.val q51) => have q73 := (fun (q53 : Reidx q50.stage) (q54 : (i : ShelfModel.Sample) → Shape (q48 (q50.run (q53.run i))).g) (q55 : Rep q53.stage b.val q54) => have q56 := (Transfer.Prog.models_push _
            (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q48 (q50.run (q53.run i))) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx (Rep.reidx q49 q50) q53) :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
            Shape ρ.2.g) q7 _ a.val _ (fun i => q51 (q53.run i)) q56 (@Rep.reidx _ q7 _ a.val q51 q52 q53) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ q54 q57 q55 :);
            have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q15.val _ (fun i => Shape.prod (q51 (q53.run i))
            (q54 i)) q56 q59 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q60 :); have q72 := (fun (q62 : Reidx q53.stage) (q63 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q48
            (q50.run (q53.run (q62.run i)))).C) (Shape.prod (q51 (q53.run (q62.run i))) (q54 (q62.run i)))) (q64 : Rep q62.stage x q63) => have q65 := (Rep.reidx (Rep.reidx (Rep.reidx q49 q50) q53) q62 :);
            have q66 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q48 (q50.run (q53.run (q62.run i)))) (@Transfer.Prog.models_empty q62.stage) q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ =>
            Shape ρ.2.g) q7 _ a.val _ (fun i => q51 (q53.run (q62.run i))) q66 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q51 q52 q53) q62) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _
            (fun i => q54 (q62.run i)) q67 (Rep.reidx q55 q62) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q21 _ x _ q63 q68 q64 :);
            have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ q67 :); have q71 := (@Transfer.Prog.fits q62.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle
            (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) (fun ρ => Coin ρ.1.1.1.2 ρ.1.1.2) (fun ρ => Pick.k ρ.1.1.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle
            (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q21 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7
            (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) b.val) x) (stamps a) (fun i => ⟨⟨⟨⟨PUnit.unit, q48 (q50.run (q53.run (q62.run i)))⟩, q51 (q53.run (q62.run i))⟩, q54
            (q62.run i)⟩, q63 i⟩) q69 q70 :); (Transfer.doneBase q62.stage _ q71 :) :); (Transfer.discharge _ _ q21 _ _ q61 q72 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q47 _ _ z.f q48 q49 q50))) q73 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q47 _ _ _ _ (@Transfer.Prog.models_push q47
            (PUnit.{1}) _ _ _ z.f _ q48 (@Transfer.Prog.models_empty q47) q49)) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 (Type 2) Frame) q77 :)
          let q93 := snd q15 a
          have q94 := Input.instSubElMap._proof_1 z q35 q15 (@fst ((Input.sig z).toKnobs) q15 a) (Arr.comp q38 q93)
          let q96 := Input.Map z q35 q15
          let q132 := Input.sz z q15
          have q133 := @instAddHy._proof_1 ℝ Real.instAdd ((Input.M z)⁻¹) (q132 / Input.Gbig z)
          have q138 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q132 (Input.Gbig z)
          have q160 := fun (q1 : ShelfModel.Stage) => have q158 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q156 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
            (q6 : Rep q4.stage a.val q5) => have q154 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q8.run i))).g) (q10 : Rep q8.stage b.val q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame)
            (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5
            (q8.run i)) q11 (@Rep.reidx _ q7 _ a.val q5 q6 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
            (Input.pairShape._proof_1 z a.val b.val) _ q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q15.val _ (fun i => Shape.prod (q5 (q8.run i)) (q9 i)) q11 q14 :); have q17 := (Transfer.Prog.rep_readType _
            (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q16 :); have q153 := (fun (q18 : Reidx q8.stage) (q19 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q8.run (q18.run i)))).C) (Shape.prod (q5 (q8.run
            (q18.run i))) (q9 (q18.run i)))) (q20 : Rep q18.stage x q19) => have q147 : (∀ (q22 : Obj.El Oracle.Worlds), ∀ (q23 : Reidx q18.stage), ∀ (q24 : ShelfModel.Sample → Oracle.World), (Rep q23.stage q22 q24) → @Transfer.Tr q23.stage
                                                                              (cutting x q22 → Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q34
                                                                              (Transfer.Prog.push Unit (fun ρ => ℝ) q34 Transfer.Prog.empty (ieval q41 q22)) (ieval (Stage.rateRead (stage x)) q22 + slack q15))) (fun
                                                                              (i : ShelfModel.Sample) => (@Pick.Cut (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst ((_ : Unit) × Frame) (fun ρ => Shape ρ.snd.g) (@Sigma.fst
                                                                              ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) (fun ρ => Shape ρ.fst.snd.g) (@Sigma.fst ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ =>
                                                                              Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst
                                                                              ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ =>
                                                                              Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, q5 (q8.run (q18.run (q23.run i)))⟩, q9 (q18.run (q23.run i))⟩, q19 (q23.run i)⟩, q24 i⟩))))))
                                                                              (@Sigma.snd ((_ : Unit) × Frame) (fun ρ => Shape ρ.snd.g) (@Sigma.fst ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) (fun ρ => Shape ρ.fst.snd.g) (@Sigma.fst
                                                                              ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ => Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst
                                                                              ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ =>
                                                                              Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, q5 (q8.run (q18.run (q23.run i)))⟩, q9 (q18.run (q23.run i))⟩, q19 (q23.run i)⟩, q24 i⟩)))))
                                                                              (@Sigma.snd ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) (fun ρ => Shape ρ.fst.snd.g) (@Sigma.fst
                                                                              ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ => Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst
                                                                              ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ =>
                                                                              Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, q5 (q8.run (q18.run (q23.run i)))⟩, q9 (q18.run (q23.run i))⟩, q19 (q23.run i)⟩, q24 i⟩))))
                                                                              (@Sigma.snd ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ => Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd))
                                                                              (@Sigma.fst ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd))
                                                                              (fun ρ => Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, q5 (q8.run (q18.run (q23.run i)))⟩, q9 (q18.run (q23.run i))⟩, q19
                                                                              (q23.run i)⟩, q24 i⟩))) (@Reader.table (@Frame.toPalette (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst ((_ : Unit) × Frame) (fun ρ => Shape ρ.snd.g) (@Sigma.fst
                                                                              ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) (fun ρ => Shape ρ.fst.snd.g) (@Sigma.fst ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ =>
                                                                              Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst
                                                                              ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ =>
                                                                              Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, q5 (q8.run (q18.run (q23.run i)))⟩, q9 (q18.run (q23.run i))⟩, q19
                                                                              (q23.run i)⟩, q24 i⟩))))))) (@Frame.extra (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst ((_ : Unit) × Frame) (fun ρ => Shape ρ.snd.g) (@Sigma.fst
                                                                              ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) (fun ρ => Shape ρ.fst.snd.g) (@Sigma.fst ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ =>
                                                                              Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst
                                                                              ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ =>
                                                                              Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, q5 (q8.run (q18.run (q23.run i)))⟩, q9 (q18.run (q23.run i))⟩, q19
                                                                              (q23.run i)⟩, q24 i⟩))))))) (@Frame.book (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst ((_ : Unit) × Frame) (fun ρ => Shape ρ.snd.g) (@Sigma.fst
                                                                              ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) (fun ρ => Shape ρ.fst.snd.g) (@Sigma.fst ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ =>
                                                                              Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst
                                                                              ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ =>
                                                                              Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, q5 (q8.run (q18.run (q23.run i)))⟩, q9 (q18.run (q23.run i))⟩, q19
                                                                              (q23.run i)⟩, q24 i⟩))))))) (@Frame.reader (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst ((_ : Unit) × Frame) (fun ρ => Shape ρ.snd.g) (@Sigma.fst
                                                                              ((ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) (fun ρ => Shape ρ.fst.snd.g) (@Sigma.fst ((ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) (fun ρ =>
                                                                              Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (@Sigma.fst
                                                                              ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C) (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ =>
                                                                              Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, q5 (q8.run (q18.run (q23.run i)))⟩, q9 (q18.run (q23.run i))⟩, q19
                                                                              (q23.run i)⟩, q24 i⟩))))))) (@Sigma.snd ((ρ : (ρ : (ρ : (_ : Unit) × Frame) × Shape ρ.snd.g) × Shape ρ.fst.snd.g) × Bundle (Catalog.tokens ρ.fst.fst.snd.C)
                                                                              (Shape.prod ρ.fst.snd ρ.snd)) (fun ρ => Oracle.World) (⟨⟨⟨⟨⟨(), q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, q5 (q8.run (q18.run (q23.run i)))⟩, q9 (q18.run
                                                                              (q23.run i))⟩, q19 (q23.run i)⟩, q24 i⟩)))) → @LE.le ℝ _ (@Sigma.snd Unit (fun ρ => ℝ) (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (@Sigma.mk ((_ : Unit) × ℝ)
                                                                              (fun ρ => ℝ) (@Sigma.mk Unit (fun ρ => ℝ) () (@Db.fare (Catalog.Slot (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C)) (Catalog.Sym (Catalog.tokens
                                                                              (q2 (q4.run (q8.run (q18.run (q23.run i))))).C)) (Bundle.ctx (Bundle.prod (q19 (q23.run i)) (Coin.batch (Pick.k (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19
                                                                              (q23.run i)))))) ((q2 (q4.run (q8.run (q18.run (q23.run i))))).K) ((q2 (q4.run (q8.run (q18.run (q23.run i))))).reader.table (q24 i)) none (@Tape.tap
                                                                              (Catalog.Slot (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C))
                                                                              (Clock.ports (q2 (q4.run (q8.run (q18.run (q23.run i))))).K none) (Bundle.ctx (Bundle.prod (q19 (q23.run i)) (Coin.batch (Pick.k (q2 (q4.run (q8.run (q18.run
                                                                              (q23.run i))))) (q19 (q23.run i)))))) 1 (@Shot.Dest ((Bundle.ctx (Bundle.prod (q19 (q23.run i)) (Coin.batch (Pick.k (q2 (q4.run (q8.run (q18.run (q23.run i)))))
                                                                              (q19 (q23.run i)))))).Ω) ({ Dest := Shape.Label (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))), fn := DFunLike.coe (liftHom
                                                                              (LinearMap.fst (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))).Sig (q5 (q8.run
                                                                              (q18.run (q23.run i)))).Sig - LinearMap.inl (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i)))).Sig (q9 (q18.run
                                                                              (q23.run i))).Sig ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run
                                                                              (q23.run i)))).Sig (q5 (q8.run (q18.run (q23.run i)))).Sig)) })) (@Shot.fn (Shape.Label (Shape.prod (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run
                                                                              (q23.run i)))) (q5 (q8.run (q18.run (q23.run i))))))
                                                                              ({ Dest := Shape.Label (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))), fn := DFunLike.coe (liftHom (LinearMap.fst (Grid.𝕜 (q2 (q4.run
                                                                              (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))).Sig (q5 (q8.run (q18.run
                                                                              (q23.run i)))).Sig - LinearMap.inl (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i)))).Sig (q9 (q18.run
                                                                              (q23.run i))).Sig ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run
                                                                              (q23.run i)))).Sig (q5 (q8.run (q18.run (q23.run i)))).Sig)) }))))) (∑ i_1, Db.rate ((q2 (q4.run (q8.run (q18.run (q23.run i))))).reader.table (q24 i))
                                                                              ((Bundle.ctx (q19 (q23.run i))).slot i_1) + ((Nat.cast (q2 (q4.run (q8.run (q18.run (q23.run i))))).s.M)⁻¹ + Shape.vol (Shape.prod (q5 (q8.run (q18.run
                                                                              (q23.run i)))) (q9 (q18.run (q23.run i)))) / Nat.cast (q2 (q4.run (q8.run (q18.run (q23.run i))))).s.G))))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (@Sigma.mk
                                                                              ((_ : Unit) × ℝ) (fun ρ => ℝ) (@Sigma.mk Unit (fun ρ => ℝ) () (@Db.fare (Catalog.Slot (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C))
                                                                              (Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C)) (Bundle.ctx (Bundle.prod (q19 (q23.run i)) (Coin.batch (Pick.k (q2 (q4.run (q8.run
                                                                              (q18.run (q23.run i))))) (q19 (q23.run i)))))) ((q2 (q4.run (q8.run (q18.run (q23.run i))))).K) ((q2 (q4.run (q8.run (q18.run (q23.run i))))).reader.table
                                                                              (q24 i)) none (@Tape.tap (Catalog.Slot (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run
                                                                              (q23.run i))))).C)) (Clock.ports (q2 (q4.run (q8.run (q18.run (q23.run i))))).K none) (Bundle.ctx (Bundle.prod (q19 (q23.run i)) (Coin.batch (Pick.k (q2 (q4.run
                                                                              (q8.run (q18.run (q23.run i))))) (q19 (q23.run i)))))) 1 (@Shot.Dest ((Bundle.ctx (Bundle.prod (q19 (q23.run i)) (Coin.batch (Pick.k (q2 (q4.run (q8.run (q18.run
                                                                              (q23.run i))))) (q19 (q23.run i)))))).Ω) ({ Dest := Shape.Label (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))), fn := DFunLike.coe
                                                                                                                            (liftHom (LinearMap.fst (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run
                                                                              (q23.run i)))) (q9 (q18.run (q23.run i)))).Sig (q5 (q8.run (q18.run (q23.run i)))).Sig - LinearMap.inl (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5
                                                                              (q8.run (q18.run (q23.run i)))).Sig (q9 (q18.run (q23.run i))).Sig ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5
                                                                              (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))).Sig (q5 (q8.run (q18.run (q23.run i)))).Sig)) })) (@Shot.fn (Shape.Label (Shape.prod (Shape.prod (q5
                                                                              (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) (q5 (q8.run (q18.run (q23.run i))))))
                                                                              ({ Dest := Shape.Label (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))), fn := DFunLike.coe (liftHom (LinearMap.fst (Grid.𝕜 (q2 (q4.run
                                                                              (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))).Sig (q5 (q8.run (q18.run
                                                                              (q23.run i)))).Sig - LinearMap.inl (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i)))).Sig (q9 (q18.run
                                                                              (q23.run i))).Sig ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run
                                                                              (q23.run i)))).Sig (q5 (q8.run (q18.run (q23.run i)))).Sig)) }))))) (∑ i_1, Db.rate ((q2 (q4.run (q8.run (q18.run (q23.run i))))).reader.table (q24 i))
                                                                              ((Bundle.ctx (q19 (q23.run i))).slot i_1) + ((Nat.cast (q2 (q4.run (q8.run (q18.run (q23.run i))))).s.M)⁻¹ + Shape.vol (Shape.prod (q5 (q8.run (q18.run
                                                                              (q23.run i)))) (q9 (q18.run (q23.run i)))) / Nat.cast (q2 (q4.run (q8.run (q18.run (q23.run i))))).s.G)))))) := (fun (q22 : Obj.El Oracle.Worlds)
            (q23 : Reidx q18.stage) (q24 : ShelfModel.Sample → Oracle.World) (q25 : Rep q23.stage q22 q24) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q18) q23 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
            Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q18.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q26 :); have q28 := (Rep.reidx (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q18) q23 :);
            have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q18.run (q23.run i)))) q27 q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9
            (q18.run (q23.run i))) q29 (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val q9 q10 q18) q23) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) q21 _ x _ (fun i =>
            q19 (q23.run i)) q30 (@Rep.reidx _ q21 _ x q19 q20 q23) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ q22 _ q24 q31 q25 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            Pick.Cut ρ.1.1.1.1.2 ρ.1.2 (ρ.1.1.1.1.2.reader.table ρ.2)) _ _ q32 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _
            (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _ q27 q28) (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val q9 q10 q18) q23)) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q15.val _ (fun i => Shape.prod
            (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) q27 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q18.run (q23.run i)))) q43 q28 :);
            have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z q15.val a.val) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q35.val _ (fun i => Shape.prod (Shape.prod (q5 (q8.run
            (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) (q5 (q8.run (q18.run (q23.run i))))) q27 q45 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q79) _ q31 :);
            have q81 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (stamps a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7
            (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) (low x) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, q5 (q8.run (q18.run (q23.run i)))⟩) (fun i => Pick.k (q2
            (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i))) q29 q80 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stamp.batch._proof_1 z a (low x)) _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ =>
            Shape ρ.2.g) q7 _ q15.val _ (fun i => Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) q27 q42 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ a.val _ (fun i => q5 (q8.run
            (q18.run (q23.run i)))) q83 q28 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) q21 _ x _ (fun i => q19 (q23.run i)) q84 (Rep.reidx q20 q23) :);
            have q86 := (@Transfer.Prog.models_push q23.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ => Bundle (Catalog.tokens ρ.1.1.1.2.C) ρ.1.2)
            (batches a) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) q21 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g)
            (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q15.val) a.val) x) (Stamp.batch (low x))
            (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))⟩, q5 (q8.run (q18.run (q23.run i)))⟩, q19 (q23.run i)⟩) (fun i => Coin.batch
            (Pick.k (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i)))) q85 q82 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@pair._proof_1 z q15 a x (Stamp.batch (low x))) _ q86 :);
            have q88 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches q35) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7
            (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q35.val) q36 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, Shape.prod (Shape.prod (q5 (q8.run (q18.run (q23.run i))))
            (q9 (q18.run (q23.run i)))) (q5 (q8.run (q18.run (q23.run i))))⟩) (fun i => Bundle.prod (q19 (q23.run i)) (Coin.batch (Pick.k (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i))))) q46 q87 :);
            have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z q35 q36) _ q88 :); have q90 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q37 (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q23.run i))))⟩) (fun i => Bundle.ctx (Bundle.prod (q19 (q23.run i)) (Coin.batch
            (Pick.k (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i)))))) q27 q89 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (cold._proof_1 z) _ q27 :); have q92 := (@Transfer.Prog.models_push q23.stage
            ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q37) (cold z) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, Bundle.ctx (Bundle.prod (q19 (q23.run i)) (Coin.batch
            (Pick.k (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i)))))⟩) (fun i => none) q90 q91 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_6 z q15 a) _ q84 :);
            have q97 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ q15.val _ (fun i => Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) q46 q42 :); have q98 := (@Transfer.Prog.models_push q23.stage
            ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q96 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push
            ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q35.val) q15.val) (@fst ((Input.sig z).toKnobs) q15 a) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run
            (q8.run (q18.run (q23.run i))))⟩, Shape.prod (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) (q5 (q8.run (q18.run (q23.run i))))⟩, Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run
            (q23.run i)))⟩) (fun i => LinearMap.fst (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))).Sig (q5 (q8.run (q18.run (q23.run i)))).Sig) q97 q95 :);
            have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_8 z a b) _ q30 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q18.run (q23.run i)))) q46 q28 :);
            have q101 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q7 _ q15.val _ (fun i => Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) q100 q42 :);
            have q102 := (@Transfer.Prog.models_push q23.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map z a q15) (Transfer.Prog.push
            ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push
            ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q35.val) a.val) q15.val) q38 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run
            (q23.run i))))⟩, Shape.prod (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) (q5 (q8.run (q18.run (q23.run i))))⟩, q5 (q8.run (q18.run (q23.run i)))⟩, Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9
            (q18.run (q23.run i)))⟩) (fun i => LinearMap.inl (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i)))).Sig (q9 (q18.run (q23.run i))).Sig) q101 q99 :);
            have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_7 z q15 a) _ q84 :); have q104 := (@Transfer.Prog.models_push q23.stage
            ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map z q35 a) (Transfer.Prog.push
            ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map z a q15) (Transfer.Prog.push
            ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push
            ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q35.val) a.val) q15.val) q38) q93 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run
            (q23.run i))))⟩, Shape.prod (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) (q5 (q8.run (q18.run (q23.run i))))⟩, q5 (q8.run (q18.run (q23.run i)))⟩, Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9
            (q18.run (q23.run i)))⟩, LinearMap.inl (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i)))).Sig (q9 (q18.run (q23.run i))).Sig⟩) (fun i => LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run
            (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))).Sig (q5 (q8.run (q18.run (q23.run i)))).Sig) q102 q103 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _
            (@Input.knobs._proof_3 z q35 a q15 q38 q93) _ q104 :); have q106 := (@Transfer.Prog.models_push q23.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ =>
            Shape.Hom ρ.1.1.2 ρ.1.2) q96 (@Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q96 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
            Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q35.val) q15.val) (@fst
            ((Input.sig z).toKnobs) q15 a)) (Arr.comp q38 q93) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, Shape.prod (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) (q5 (q8.run
            (q18.run (q23.run i))))⟩, Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))⟩, LinearMap.fst (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9
            (q18.run (q23.run i)))).Sig (q5 (q8.run (q18.run (q23.run i)))).Sig⟩) (fun i => LinearMap.inl (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i)))).Sig (q9 (q18.run
            (q23.run i))).Sig ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))).Sig (q5 (q8.run (q18.run (q23.run i)))).Sig) q98 q105 :);
            have q107 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q7 _ q15.val _ (fun i => Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) q88 q42 :);
            have q108 := (@Transfer.Prog.models_push q23.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.2) q96 (Transfer.Prog.push
            ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
            (Catalog.tokens ρ.1.2.C) ρ.2) (batches q35) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q35.val) q36) q15.val)
            (delta q38) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, Shape.prod (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) (q5 (q8.run (q18.run (q23.run i))))⟩, Bundle.prod (q19
            (q23.run i)) (Coin.batch (Pick.k (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i))))⟩, Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))⟩) (fun i => LinearMap.fst (Grid.𝕜 (q2 (q4.run (q8.run
            (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))).Sig (q5 (q8.run (q18.run (q23.run i)))).Sig - LinearMap.inl (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5
            (q8.run (q18.run (q23.run i)))).Sig (q9 (q18.run (q23.run i))).Sig ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))).Sig (q5
            (q8.run (q18.run (q23.run i)))).Sig) q107 (Transfer.Prog.rep_read _ _ _ _ _ q94 _ q106) :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (@scan._proof_1 z q35 q36 q15 (delta q38)) _ q108 :);
            have q110 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (cold z) (fun i =>
            ⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q23.run i))))⟩) (fun i => none) q27 q91 :); have q111 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym
            (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (cold z)) q37
            (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, none⟩) (fun i => Bundle.ctx (Bundle.prod (q19 (q23.run i)) (Coin.batch (Pick.k (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i)))))) q110 q89 :);
            have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ 1 _ (fun i => 1) q111 (@Transfer.tr_std q23.stage ℝ 1) :); have q113 := (@Transfer.Prog.models_push q23.stage
            ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) (scans q37) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx
            (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) q34 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push
            ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (cold z)) q37) 1) q39 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run
            (q23.run i))))⟩, none⟩, Bundle.ctx (Bundle.prod (q19 (q23.run i)) (Coin.batch (Pick.k (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i)))))⟩, 1⟩) (fun i =>
            { Dest := Shape.Label (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))), fn := DFunLike.coe (liftHom (LinearMap.fst (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run
            (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))).Sig (q5 (q8.run (q18.run (q23.run i)))).Sig - LinearMap.inl (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i)))).Sig (q9 (q18.run
            (q23.run i))).Sig ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))).Sig (q5 (q8.run (q18.run
            (q23.run i)))).Sig)) }) q112 q109 :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (@Scan.tap._proof_1 z q37 q39 (cold z) 1) _ q113 :); have q115 := (@Transfer.Prog.models_push q23.stage
            ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes q37 (cold z)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx
            (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Frame) (fixed Frame) Transfer.Prog.empty z.f) q37) (cold z)) q40 (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q23.run i))))⟩, Bundle.ctx (Bundle.prod (q19 (q23.run i)) (Coin.batch (Pick.k (q2 (q4.run (q8.run (q18.run
            (q23.run i))))) (q19 (q23.run i)))))⟩, none⟩) (fun (i : ShelfModel.Sample) => Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C)) (Bundle.ctx (Bundle.prod (q19 (q23.run i)) (Coin.batch
            (Pick.k (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i)))))) (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C)) (Bundle.ctx
            (Bundle.prod (q19 (q23.run i)) (Coin.batch (Pick.k (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19
            (q23.run i))))))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))), fn := DFunLike.coe (β := fun (x : Shape.Label (g := (q2
                                  (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) (q5 (q8.run (q18.run (q23.run i)))))) => Shape.Label (g := (q2 (q4.run
                                  (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (liftHom (HSub.hSub (α := Shape.Hom (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g)
            (Shape.prod (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) (q5 (q8.run (q18.run (q23.run i))))) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (LinearMap.fst (Grid.𝕜 (q2
            (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run
            (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i)))))) (LinearMap.inl (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run
            (q23.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i)))) ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run
            (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i)))))))) })
            (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))), fn := DFunLike.coe (β := fun (x : Shape.Label (g := (q2 (q4.run
                         (q8.run (q18.run (q23.run i))))).g) (Shape.prod (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) (q5 (q8.run (q18.run (q23.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                         (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (liftHom (HSub.hSub (α := Shape.Hom (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (Shape.prod (q5
            (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) (q5 (q8.run (q18.run (q23.run i))))) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (LinearMap.fst (Grid.𝕜 (q2 (q4.run (q8.run (q18.run
            (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g)
            (q5 (q8.run (q18.run (q23.run i)))))) (LinearMap.inl (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i))))) (Shape.Sig
            (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i)))) ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g)
            (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i)))))))) })) q92 q114 :);
            have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z q37 (cold z) q40) _ q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World)
            (@Transfer.Prog.models_empty q23.stage) (@Transfer.tr_std q23.stage Type Oracle.World) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q34 _ (fun i => ℝ) q117
            (@Transfer.tr_std q23.stage Type ℝ) :); have q119 := (@Transfer.Prog.models_push q23.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr Oracle.Worlds q34) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
            (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q34) q41 (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun
            (i : ShelfModel.Sample) (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C)) (c := Bundle.ctx (Bundle.prod (q19 (q23.run i)) (Coin.batch (Pick.k (q2 (q4.run (q8.run
            (q18.run (q23.run i))))) (q19 (q23.run i)))))) (Reader.table (E := (q2 (q4.run (q8.run (q18.run (q23.run i))))).extra) (book := (q2 (q4.run (q8.run (q18.run (q23.run i))))).book) (q2 (q4.run (q8.run (q18.run
            (q23.run i))))).reader w) none (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C)) (Bundle.ctx (Bundle.prod (q19 (q23.run i)) (Coin.batch (Pick.k (q2 (q4.run (q8.run (q18.run
            (q23.run i))))) (q19 (q23.run i)))))) (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C)) (Bundle.ctx (Bundle.prod (q19 (q23.run i))
            (Coin.batch (Pick.k (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i))))))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run
                                                                                                        (q23.run i)))), fn := DFunLike.coe (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod
                                                                                                        (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) (q5 (q8.run (q18.run (q23.run i)))))) => Shape.Label
                                                                                                        (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))))
                                                                                                        (liftHom (HSub.hSub (α := Shape.Hom (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (Shape.prod (q5 (q8.run (q18.run
            (q23.run i)))) (q9 (q18.run (q23.run i)))) (q5 (q8.run (q18.run (q23.run i))))) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (LinearMap.fst (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g)
            (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run
            (q23.run i)))))) (LinearMap.inl (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run
            (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i)))) ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run
            (q23.run i)))) (q9 (q18.run (q23.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i)))))))) })
            (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))), fn := DFunLike.coe (β := fun (x : Shape.Label (g := (q2 (q4.run
                         (q8.run (q18.run (q23.run i))))).g) (Shape.prod (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) (q5 (q8.run (q18.run (q23.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                         (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (liftHom (HSub.hSub (α := Shape.Hom (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (Shape.prod (q5
            (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) (q5 (q8.run (q18.run (q23.run i))))) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (LinearMap.fst (Grid.𝕜 (q2 (q4.run (q8.run (q18.run
            (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g)
            (q5 (q8.run (q18.run (q23.run i)))))) (LinearMap.inl (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i))))) (Shape.Sig
            (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i)))) ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g)
            (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i)))))))) }))) q118 q116 :);
            have q120 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q22 _ q24 q119 q25 :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds q34 q41 q22) _ q120 :);
            have q122 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ (ieval q41 q22) _ (fun (i : ShelfModel.Sample) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C)) (c := Bundle.ctx
            (Bundle.prod (q19 (q23.run i)) (Coin.batch (Pick.k (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i)))))) (Reader.table (E := (q2 (q4.run (q8.run (q18.run (q23.run i))))).extra) (book := (q2 (q4.run (q8.run (q18.run
            (q23.run i))))).book) (q2 (q4.run (q8.run (q18.run (q23.run i))))).reader (q24 i)) none (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C)) (Bundle.ctx (Bundle.prod (q19 (q23.run i))
            (Coin.batch (Pick.k (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19 (q23.run i)))))) (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q23.run i))))).C))
            (Bundle.ctx (Bundle.prod (q19 (q23.run i)) (Coin.batch (Pick.k (q2 (q4.run (q8.run (q18.run (q23.run i))))) (q19
            (q23.run i))))))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))), fn := DFunLike.coe (β := fun (x : Shape.Label (g := (q2
                                  (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) (q5 (q8.run (q18.run (q23.run i)))))) => Shape.Label (g := (q2 (q4.run
                                  (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (liftHom (HSub.hSub (α := Shape.Hom (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g)
            (Shape.prod (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) (q5 (q8.run (q18.run (q23.run i))))) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (LinearMap.fst (Grid.𝕜 (q2
            (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run
            (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i)))))) (LinearMap.inl (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run
            (q23.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i)))) ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run
            (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i)))))))) })
            (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))), fn := DFunLike.coe (β := fun (x : Shape.Label (g := (q2 (q4.run
                         (q8.run (q18.run (q23.run i))))).g) (Shape.prod (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) (q5 (q8.run (q18.run (q23.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                         (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (liftHom (HSub.hSub (α := Shape.Hom (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (Shape.prod (q5
            (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) (q5 (q8.run (q18.run (q23.run i))))) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (LinearMap.fst (Grid.𝕜 (q2 (q4.run (q8.run (q18.run
            (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g)
            (q5 (q8.run (q18.run (q23.run i)))))) (LinearMap.inl (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i))))) (Shape.Sig
            (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q9 (q18.run (q23.run i)))) ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g)
            (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q23.run i))))).g) (q5 (q8.run (q18.run (q23.run i)))))))) })))
            (@Transfer.Prog.models_empty q23.stage) q121 :); let q123 := (ieval (Stage.rateRead (stage x)) q22 :); have q124 := (@instAddHy._proof_1 ℝ Real.instAdd q123 (slack q15) :); have q125 := (@ieval._proof_1 Oracle.Worlds q34
            (Stage.rateRead (stage x)) q22 :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z q15 x) _ (@Transfer.Prog.models_push _ _ _ q21 _ x _ _ q83 (Rep.reidx q20 q23)) :);
            have q127 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f)
            (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q23.run i))))⟩) (fun i => Bundle.ctx (q19 (q23.run i))) q27 q126 :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.rateRead._proof_1 z (stage x)) _ q127 :);
            have q129 := (@Transfer.Prog.models_push q23.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr Oracle.Worlds q34) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q34) (Stage.rateRead (stage x)) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => ∑ i_1, Db.rate ((q2 (q4.run
            (q8.run (q18.run (q23.run i))))).reader.table w) ((Bundle.ctx (q19 (q23.run i))).slot i_1)) q118 q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q22 _ q24 q129 q25 :);
            have q131 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ q123 _ (fun i => ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q18.run (q23.run i))))).reader.table (q24 i)) ((Bundle.ctx (q19 (q23.run i))).slot i_1))
            (@Transfer.Prog.models_empty q23.stage) (Transfer.Prog.rep_read _ _ _ _ _ q125 _ q130) :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.M._proof_1 z) _ q27 :); have q135 := (Transfer.Prog.models_push _ (fun ρ =>
            ℝ) q34 _ (Input.M z) _ (fun i => Nat.cast (q2 (q4.run (q8.run (q18.run (q23.run i))))).s.M) (@Transfer.Prog.models_empty q23.stage) q134 :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv
            (Input.M z)) _ q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ ((Input.M z)⁻¹) _ (fun i => (Nat.cast (q2 (q4.run (q8.run (q18.run (q23.run i))))).s.M)⁻¹) (@Transfer.Prog.models_empty q23.stage) q136 :);
            have q139 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z q15.val) _ q43 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ q132 _ (fun i => Shape.vol (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9
            (q18.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q139 :); have q141 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.Gbig._proof_1 z) _ q27 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _
            (Input.Gbig z) _ (fun i => Nat.cast (q2 (q4.run (q8.run (q18.run (q23.run i))))).s.G) q140 q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ (q132 / Input.Gbig z) _ (fun i => Shape.vol (Shape.prod (q5 (q8.run
            (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) / Nat.cast (q2 (q4.run (q8.run (q18.run (q23.run i))))).s.G) q137 (Transfer.Prog.rep_read _ _ _ _ _ q138 _ q142) :); have q144 := (Transfer.Prog.models_push _ (fun ρ =>
            ℝ) q34 _ (slack q15) _ (fun i => (Nat.cast (q2 (q4.run (q8.run (q18.run (q23.run i))))).s.M)⁻¹ + Shape.vol (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run (q23.run i)))) / Nat.cast (q2 (q4.run (q8.run (q18.run
            (q23.run i))))).s.G) q131 (Transfer.Prog.rep_read _ _ _ _ _ q133 _ q143) :); have q145 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ (q123 + slack q15) _ (fun i => ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q18.run
            (q23.run i))))).reader.table (q24 i)) ((Bundle.ctx (q19 (q23.run i))).slot i_1) + ((Nat.cast (q2 (q4.run (q8.run (q18.run (q23.run i))))).s.M)⁻¹ + Shape.vol (Shape.prod (q5 (q8.run (q18.run (q23.run i)))) (q9 (q18.run
            (q23.run i)))) / Nat.cast (q2 (q4.run (q8.run (q18.run (q23.run i))))).s.G)) q122 (Transfer.Prog.rep_read _ _ _ _ _ q124 _ q144) :); have q146 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q145 :);
            (Transfer.tr_arrow (cutting x q22) _ _ _ q33 q146 :) :); have q148 := (@Transfer.tr_all q18.stage Oracle.Worlds (fun i => Oracle.World) (fun w => cutting x w → ieval q41 w ≤ ieval (Stage.rateRead (stage x)) w + slack q15) (fun
            (i : ShelfModel.Sample) (w : Oracle.World) => Pick.Cut (q2 (q4.run (q8.run (q18.run i)))) (q19 i) (Reader.table (E := (q2 (q4.run (q8.run (q18.run i)))).extra) (book := (q2 (q4.run (q8.run (q18.run i)))).book) (q2 (q4.run
            (q8.run (q18.run i)))).reader w) → Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run i)))).C)) (Reader.table (E := (q2 (q4.run (q8.run (q18.run i)))).extra) (book := (q2 (q4.run (q8.run (q18.run i)))).book)
            (q2 (q4.run (q8.run (q18.run i)))).reader w) none (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run i)))).C)) (Bundle.ctx (Bundle.prod (q19 i) (Coin.batch (Pick.k (q2 (q4.run (q8.run (q18.run i))))
            (q19 i))))) (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := (Bundle.ctx (Bundle.prod (q19 i) (Coin.batch (Pick.k (q2 (q4.run (q8.run (q18.run i)))) (q19 i))))).Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run
            (q18.run i)))).C))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5 (q8.run (q18.run i))) (q9 (q18.run i))), fn := DFunLike.coe (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run
                                    (q18.run i)))).g) (Shape.prod (Shape.prod (q5 (q8.run (q18.run i))) (q9 (q18.run i))) (q5 (q8.run (q18.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5 (q8.run
                                    (q18.run i))) (q9 (q18.run i)))) (liftHom (HSub.hSub (α := Shape.Hom (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (Shape.prod (q5 (q8.run (q18.run i))) (q9 (q18.run i))) (q5 (q8.run
                                    (q18.run i)))) (Shape.prod (q5 (q8.run (q18.run i))) (q9 (q18.run i)))) (LinearMap.fst (Grid.𝕜 (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5
                                    (q8.run (q18.run i))) (q9 (q18.run i)))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q5 (q8.run (q18.run i))))) (LinearMap.inl (Grid.𝕜 (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.Sig
                                    (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q5 (q8.run (q18.run i)))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))) ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run
                                    (q18.run i)))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5 (q8.run (q18.run i))) (q9 (q18.run i)))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q5 (q8.run
                                    (q18.run i))))))) : Shot ((Bundle.ctx (Bundle.prod (q19 i) (Coin.batch (Pick.k (q2 (q4.run (q8.run (q18.run i)))) (q19 i))))).Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run i)))).C))) })
            (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5 (q8.run (q18.run i))) (q9 (q18.run i))), fn := DFunLike.coe (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g)
                         (Shape.prod (Shape.prod (q5 (q8.run (q18.run i))) (q9 (q18.run i))) (q5 (q8.run (q18.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5 (q8.run (q18.run i))) (q9 (q18.run i))))
                         (liftHom (HSub.hSub (α := Shape.Hom (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (Shape.prod (q5 (q8.run (q18.run i))) (q9 (q18.run i))) (q5 (q8.run (q18.run i)))) (Shape.prod (q5 (q8.run (q18.run i)))
                         (q9 (q18.run i)))) (LinearMap.fst (Grid.𝕜 (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5 (q8.run (q18.run i))) (q9 (q18.run i)))) (Shape.Sig (g := (q2
                         (q4.run (q8.run (q18.run i)))).g) (q5 (q8.run (q18.run i))))) (LinearMap.inl (Grid.𝕜 (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q5 (q8.run (q18.run i)))) (Shape.Sig
                         (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))) ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5 (q8.run
                         (q18.run i))) (q9 (q18.run i)))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q5 (q8.run (q18.run i))))))) : Shot ((Bundle.ctx (Bundle.prod (q19 i) (Coin.batch (Pick.k (q2 (q4.run (q8.run (q18.run i))))
            (q19 i))))).Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run i)))).C))) })) ≤ ∑ i_1 : (Bundle.ctx (q19 i)).I, Db.rate (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run i)))).C)) (Reader.table
            (E := (q2 (q4.run (q8.run (q18.run i)))).extra) (book := (q2 (q4.run (q8.run (q18.run i)))).book) (q2 (q4.run (q8.run (q18.run i)))).reader w) ((Bundle.ctx (q19 i)).toSlotList (α := Catalog.Sym (Catalog.tokens (q2 (q4.run
            (q8.run (q18.run i)))).C)).slot i_1) + ((Nat.cast (q2 (q4.run (q8.run (q18.run i)))).s.M)⁻¹ + Shape.vol (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5 (q8.run (q18.run i))) (q9 (q18.run i))) / Nat.cast (q2 (q4.run
            (q8.run (q18.run i)))).s.G)) (@Transfer.tr_std q18.stage Type Oracle.World) q147 :); have q151 := (fun (q149 : ShelfModel.Sample) => @q0 (q2 (q4.run (q8.run (q18.run q149)))) (q5 (q8.run (q18.run q149))) (q9 (q18.run q149))
            (q19 q149) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q148 q151) :) :); (Transfer.discharge _ _ q21 _ _ q17 q153 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q154 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
            (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q156 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q158 :)
          exact Transfer.doneClose _ _ q160); clear x low_eq h; intro capture capture capture x); exact fun _ k => k.abs_ker
    rw [HX.Zone.image_le_iff] at *
    intro p hp; exact HX.Zone.mem_ker.mpr ⟨le hp,by simp⟩
  · rw [HX.dim_isWeight.image_retract _ _ (fst a b) (by (suffices q0 : ∀ (capture : Frame), ∀ (x8 : Shape capture.g), ∀ (x9 : Shape capture.g), @Eq (Shape.Hom x8 x8) (@LinearMap.comp (Grid.𝕜 capture.g) (Grid.𝕜 capture.g)
                                                           (Grid.𝕜 capture.g) x8.Sig ((Shape.prod x8 x9).Sig) x8.Sig _ _ _ _ ((Shape.prod x8 x9).add.toAddCommMonoid) _ x8.mod ((Shape.prod x8 x9).mod) x8.mod (RingHom.id (Grid.𝕜 capture.g))
                                                           (RingHom.id (Grid.𝕜 capture.g)) (RingHom.id (Grid.𝕜 capture.g)) (Input.knobs._proof_2 ⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, x8⟩, Shape.prod x8 x9⟩, x8⟩, LinearMap.fst
                                                           (Grid.𝕜 capture.g) x8.Sig x9.Sig⟩, LinearMap.inl (Grid.𝕜 capture.g) x8.Sig x9.Sig⟩) (LinearMap.fst (Grid.𝕜 capture.g) x8.Sig x9.Sig) (LinearMap.inl
                                                           (Grid.𝕜 capture.g) x8.Sig x9.Sig)) LinearMap.id from (by
                                                            set_option backward.isDefEq.respectTransparency false in
                                                            have q10 := @Input.knobs._proof_3 z a (prod a b) a (fst a b) (inl a b)
                                                            have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q31 := (fun (q4 : Reidx q1)
                                                              (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q29 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Shape (q2 (q4.run
                                                              (q7.run i))).g) (q9 : Rep q7.stage b.val q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i)))
                                                              (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i =>
                                                              q5 (q7.run i)) q11 (@Rep.reidx _ _ _ a.val q5 q6 q7) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q7.run i)) q11
                                                              (@Rep.reidx _ _ _ a.val q5 q6 q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes z) _ b.val _ q8 q13 q9 :);
                                                              have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g)
                                                              (Input.shapes z) _ ((prod a b).val) _ (fun i => Shape.prod (q5 (q7.run i)) (q8 i)) q12 q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g)
                                                              (Input.shapes z) _ a.val _ (fun i => q5 (q7.run i)) q16 (@Rep.reidx _ _ _ a.val q5 q6 q7) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g)
                                                              (Input.shapes z) _ b.val _ q8 q12 q9 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_6 z a b) _ q18 :); have q20 := (@Transfer.Prog.models_push q7.stage
                                                              ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map z (prod a b) a) (Transfer.Prog.push
                                                              ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) (Input.shapes z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g)
                                                              (fun ρ => Shape ρ.1.2.g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                              (fixed Frame) Transfer.Prog.empty z.f) a.val) (prod a b).val) a.val) (fst a b) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5 (q7.run i)⟩, Shape.prod (q5 (q7.run i))
                                                              (q8 i)⟩, q5 (q7.run i)⟩) (fun i => LinearMap.fst (Grid.𝕜 (q2 (q4.run (q7.run i))).g) (q5 (q7.run i)).Sig (q8 i).Sig) q17 q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
                                                              (Input.knobs._proof_8 z a b) _ q18 :); have q22 := (@Transfer.Prog.models_push q7.stage
                                                              ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map z a
                                                              (prod a b)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map z
                                                              (prod a b) a) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) (Input.shapes z) (Transfer.Prog.push
                                                              ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z)
                                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) (prod a b).val) a.val) (fst a b)) (inl a b) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run
                                                              (q7.run i))⟩, q5 (q7.run i)⟩, Shape.prod (q5 (q7.run i)) (q8 i)⟩, q5 (q7.run i)⟩, LinearMap.fst (Grid.𝕜 (q2 (q4.run (q7.run i))).g) (q5 (q7.run i)).Sig (q8 i).Sig⟩) (fun i =>
                                                              LinearMap.inl (Grid.𝕜 (q2 (q4.run (q7.run i))).g) (q5 (q7.run i)).Sig (q8 i).Sig) q20 q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_1 z a) _ q12 :);
                                                              have q24 := (Transfer.tr_eq _ _ (Arr.comp (fst a b) (inl a b)) (HX.Knobs.id a) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q22) q23 :); have q27 := (fun
                                                              (q25 : ShelfModel.Sample) => q0 (q2 (q4.run (q7.run q25))) (q5 (q7.run q25)) (q8 q25) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q24 q27) :) :);
                                                              (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
                                                              (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q29 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                              (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q33 :)
                                                            exact Transfer.doneClose _ _ q35); intro capture capture capture); rfl)]
    apply le_of_eq
    apply add_right_cancel (b := ((x.sale ω h).image (snd a b)).dim)
    rw [HX.Zone.dim_ker_add_image, ← high_eq, dim_split]
