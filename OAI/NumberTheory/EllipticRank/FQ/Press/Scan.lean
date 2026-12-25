-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FQ.Press.Record

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
set_option synthInstance.maxSize 4096

structure Shot (X : Type) where
  Dest : Type
  fn : X → Dest

instance {X : Type} : CoeFun (Shot X) (fun f => X → f.Dest) := ⟨Shot.fn⟩

variable {z : Input}
def scans (c : Stage z) : Obj.{1} := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => Shot (delta% ρ.2).Ω) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx
  (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) c)

/-- A function to read. -/
abbrev Scan (c : Stage z) : Type 1 := scans c

namespace Scan

variable (ω : Oracle.Eye) {c d : Stage z}

/-- Exact read at given depth; starts zero. -/
def tap (f : Scan c) (v : Mode z) (a : ℝˢ) : Reel c v :=
  Transfer.Prog.read ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × ℝ) × Shot (delta% (delta% ρ.1).2).Ω) (fun ρ => Tape
    (delta% (delta% (delta% ρ.1).1).2) (Clock.ports (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun ρ => Tape.tap (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)
    (delta% ρ.2).fn) (Transfer.Prog.push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × ℝ) (fun ρ => Shot (delta% (delta% ρ.1).2).Ω) (scans c)
    (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option
    (delta% ρ.2).K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option (delta% ρ.2).K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
    Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) c) a) f) (tapes c v) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q32 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2
         (q4.run i)).C))) (q6 : Rep q4.stage c q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q10 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ q5 q9 q6 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q10 :); have q30 := (fun
         (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q4.stage a q7) => have q29 := (fun (q12 : Reidx q4.stage) (q13 : (i : ShelfModel.Sample) → Shot (q5 (q12.run i)).Ω) (q14 : Rep q12.stage f q13) => have q27 := (fun (q15 : Reidx q12.stage)
         (q16 : (i : ShelfModel.Sample) → Option (q2 (q4.run (q12.run (q15.run i)))).K.V) (q17 : Rep q15.stage v q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q12.run
         (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ q16 q18 q17 :);
         have q20 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) _ c _ (fun i => q5 (q12.run (q15.run i))) q19 (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q5 q6 q12) q15) :);
         have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ (fun i => q7 (q12.run (q15.run i))) q20 (Rep.reidx (Rep.reidx q8 q12) q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) (scans c) _ f _
         (fun i => q13 (q15.run i)) q21 (Rep.reidx q14 q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ (fun i => q5 (q12.run (q15.run i))) q18 (@Rep.reidx _ _ _ c _
         (@Rep.reidx _ _ _ c q5 q6 q12) q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ v _ q16 q23 q17 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2
         (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q24 :); have q26 := (@Transfer.Prog.fits q15.stage ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) × Shot ρ.1.2.Ω) (fun ρ =>
         Tape ρ.1.1.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (fun ρ => Tape.tap ρ.1.1.2 ρ.1.2 ρ.2.fn) (Transfer.Prog.push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ)
         (fun ρ => Shot ρ.1.2.Ω) (scans c) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
         ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) c) a) f) (tapes c v) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q12.run (q15.run i)))⟩, q16 i⟩, q5 (q12.run (q15.run i))⟩, q7 (q12.run
         (q15.run i))⟩, q13 (q15.run i)⟩) q22 q25 :); (Transfer.doneBase q15.stage _ q26 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
         (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q4) q12))) q27 :) :); (Transfer.discharge _ _ (scans c) _ _ q11 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q30 :) :);
         (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q32 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q34 :)
       exact Transfer.doneClose _ _ q36))
def one (f : Scan c) := f.tap (cold z) 1

theorem good (f : Scan c) (h : c.Sound) (v) {a} (ha : z.G.Mod a) :
    (f.tap v a).Good := by
  refine ⟨h, ?_, max a 0,ha.max z.G.mod_zero, ?_⟩
  · (suffices q0 : ∀ (capture : Frame) (v : Option capture.K.V) {c : Ctx (Catalog.Sym (Catalog.tokens capture.C))} {a : ℝ} (f : Shot c.Ω), Qualified (admits capture.book v) (Tape.tap c a f.fn).t from (by
        set_option backward.isDefEq.respectTransparency false in
        have q57 := fun (q21 : ShelfModel.Stage) => have q55 := (fun (q22 : ShelfModel.Sample → Frame) (q23 : Rep q21 z.f q22) => have q53 := (fun (q24 : Reidx q21) (q25 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q22
          (q24.run i)).C))) (q26 : Rep q24.stage c q25) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q22 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q23 q24) :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ q25 q29 q26 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q30 :); have q51 := (fun
          (q27 : ShelfModel.Sample → ℝ) (q28 : Rep q24.stage a q27) => have q50 := (fun (q32 : Reidx q24.stage) (q33 : (i : ShelfModel.Sample) → Shot (q25 (q32.run i)).Ω) (q34 : Rep q32.stage f q33) => have q48 := (fun
          (q35 : Reidx q32.stage) (q36 : (i : ShelfModel.Sample) → Option (q22 (q24.run (q32.run (q35.run i)))).K.V) (q37 : Rep q35.stage v q36) => have q38 := (Rep.reidx (Rep.reidx (Rep.reidx q23 q24) q32) q35 :);
          have q39 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q22 (q24.run (q32.run (q35.run i)))) (@Transfer.Prog.models_empty q35.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
          Option ρ.2.K.V) (modes z) _ v _ q36 q39 q37 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) _ c _ (fun i => q25 (q32.run (q35.run i))) q40 (@Rep.reidx _ _ _ c _
          (@Rep.reidx _ _ _ c q25 q26 q32) q35) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ (fun i => q27 (q32.run (q35.run i))) q41 (Rep.reidx (Rep.reidx q28 q32) q35) :);
          have q43 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) (scans c) _ f _ (fun i => q33 (q35.run i)) q42 (Rep.reidx q34 q35) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
          (contexts z) _ c _ (fun i => q25 (q32.run (q35.run i))) q39 (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q25 q26 q32) q35) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ v _ q36 q44 q37 :);
          have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q45 :); have q47 := (@Transfer.Prog.fits q35.stage ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) × ℝ) × Shot ρ.1.2.Ω) (fun ρ => Tape ρ.1.1.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (fun ρ => Tape.tap ρ.1.1.2 ρ.1.2 ρ.2.fn) (Transfer.Prog.push
          ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) (scans c) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx
          (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) c) a) f) (tapes c v) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q22 (q24.run (q32.run
          (q35.run i)))⟩, q36 i⟩, q25 (q32.run (q35.run i))⟩, q27 (q32.run (q35.run i))⟩, q33 (q35.run i)⟩) q43 q46 :); (Transfer.doneBase q35.stage _ q47 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q23 q24) q32))) q48 :) :); (Transfer.discharge _ _ (scans c) _ _ q31 q50 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24.stage Type ℝ) q51 :) :); (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType q21 _ _ _ _ (@Transfer.Prog.models_push q21 (PUnit.{1}) _ _ _ z.f _ q22
          (@Transfer.Prog.models_empty q21) q23)) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 2) Frame) q55 :)
        have q76 := fun (q1 : ShelfModel.Stage) => have q74 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q72 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V)
          (q6 : Rep q4.stage v q5) => have q70 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run (q7.run i))).C))) (q9 : Rep q7.stage c q8) => have q12 := (Transfer.Prog.models_push _
          (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) (contexts z) _ c _ q8 q12 q9 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q13 :); have q68 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q7.stage a q10) => have q67 := (fun
          (q15 : Reidx q7.stage) (q16 : (i : ShelfModel.Sample) → Shot (q8 (q15.run i)).Ω) (q17 : Rep q15.stage f q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run
          (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run (q15.run i))) q18
          (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q5 q6 q7) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) _ c _ (fun i => q8 (q15.run i)) q19 (Rep.reidx q9 q15) :);
          have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ (fun i => q10 (q15.run i)) q20 (Rep.reidx q11 q15) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) (scans c) _ f _ q16 q58 q17 :);
          have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q59 :); have q61 := (@Transfer.Prog.models_push q15.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes c v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) c) (tap f v a) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run
          (q15.run i)))⟩, q5 (q7.run (q15.run i))⟩, q8 (q15.run i)⟩) (fun i => Tape.tap (q8 (q15.run i)) (q10 (q15.run i)) (q16 i).fn) q20 q60 :); have q62 := (Transfer.Prog.tr_readProp _ (fun ρ => Qualified
          (admits ρ.1.1.1.2.book ρ.1.1.2) ρ.2.t) _ _ q61 :); have q65 := (fun (q63 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run (q15.run q63)))) (q5 (q7.run (q15.run q63))) (q8 (q15.run q63)) (q10 (q15.run q63)) (q16 q63) :);
          have q66 := (Transfer.finish (Reel.Clean (tap f v a)) _ q62 q65 :); (Transfer.doneBase q15.stage _ q66 :) :); (Transfer.discharge _ _ (scans c) _ _ q14 q67 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q7.stage Type ℝ) q68 :) :); (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q70 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q72 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q74 :)
        exact Transfer.doneClose _ _ q76); clear c good f h v a ha; intro capture v c a f); exact Qualified.exact
  · (suffices q0 : ∀ (capture : Frame) (v : Option capture.K.V) {c : Ctx (W := Catalog.Slot (g := capture.g) (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C))} {a : ℝ} (f : Shot (c.Ω (α := Catalog.Sym
       (Catalog.tokens capture.C)))), Block.Clamp (α := Catalog.Sym (Catalog.tokens capture.C)) (P := Clock.ports capture.K v) (Tape.block (α := Catalog.Sym (Catalog.tokens capture.C)) (Tape.tap (α := Catalog.Sym
       (Catalog.tokens capture.C)) c a f.fn)) (max a (OfNat.ofNat (nat_lit 0))) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q57 := fun (q21 : ShelfModel.Stage) => have q55 := (fun (q22 : ShelfModel.Sample → Frame) (q23 : Rep q21 z.f q22) => have q53 := (fun (q24 : Reidx q21) (q25 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q22
          (q24.run i)).C))) (q26 : Rep q24.stage c q25) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q22 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q23 q24) :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ q25 q29 q26 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q30 :); have q51 := (fun
          (q27 : ShelfModel.Sample → ℝ) (q28 : Rep q24.stage a q27) => have q50 := (fun (q32 : Reidx q24.stage) (q33 : (i : ShelfModel.Sample) → Shot (q25 (q32.run i)).Ω) (q34 : Rep q32.stage f q33) => have q48 := (fun
          (q35 : Reidx q32.stage) (q36 : (i : ShelfModel.Sample) → Option (q22 (q24.run (q32.run (q35.run i)))).K.V) (q37 : Rep q35.stage v q36) => have q38 := (Rep.reidx (Rep.reidx (Rep.reidx q23 q24) q32) q35 :);
          have q39 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q22 (q24.run (q32.run (q35.run i)))) (@Transfer.Prog.models_empty q35.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
          Option ρ.2.K.V) (modes z) _ v _ q36 q39 q37 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) _ c _ (fun i => q25 (q32.run (q35.run i))) q40 (@Rep.reidx _ _ _ c _
          (@Rep.reidx _ _ _ c q25 q26 q32) q35) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ (fun i => q27 (q32.run (q35.run i))) q41 (Rep.reidx (Rep.reidx q28 q32) q35) :);
          have q43 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) (scans c) _ f _ (fun i => q33 (q35.run i)) q42 (Rep.reidx q34 q35) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
          (contexts z) _ c _ (fun i => q25 (q32.run (q35.run i))) q39 (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q25 q26 q32) q35) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ v _ q36 q44 q37 :);
          have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q45 :); have q47 := (@Transfer.Prog.fits q35.stage ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) × ℝ) × Shot ρ.1.2.Ω) (fun ρ => Tape ρ.1.1.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (fun ρ => Tape.tap ρ.1.1.2 ρ.1.2 ρ.2.fn) (Transfer.Prog.push
          ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) (scans c) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx
          (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) c) a) f) (tapes c v) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q22 (q24.run (q32.run
          (q35.run i)))⟩, q36 i⟩, q25 (q32.run (q35.run i))⟩, q27 (q32.run (q35.run i))⟩, q33 (q35.run i)⟩) q43 q46 :); (Transfer.doneBase q35.stage _ q47 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q23 q24) q32))) q48 :) :); (Transfer.discharge _ _ (scans c) _ _ q31 q50 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24.stage Type ℝ) q51 :) :); (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType q21 _ _ _ _ (@Transfer.Prog.models_push q21 (PUnit.{1}) _ _ _ z.f _ q22
          (@Transfer.Prog.models_empty q21) q23)) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 2) Frame) q55 :)
        have q80 := fun (q1 : ShelfModel.Stage) => have q78 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q76 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V)
          (q6 : Rep q4.stage v q5) => have q74 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run (q7.run i))).C))) (q9 : Rep q7.stage c q8) => have q12 := (Transfer.Prog.models_push _
          (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) (contexts z) _ c _ q8 q12 q9 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q13 :); have q72 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q7.stage a q10) => have q71 := (fun
          (q15 : Reidx q7.stage) (q16 : (i : ShelfModel.Sample) → Shot (q8 (q15.run i)).Ω) (q17 : Rep q15.stage f q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run
          (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run (q15.run i))) q18
          (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q5 q6 q7) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) _ c _ (fun i => q8 (q15.run i)) q19 (Rep.reidx q9 q15) :);
          have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ (fun i => q10 (q15.run i)) q20 (Rep.reidx q11 q15) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) (scans c) _ f _ q16 q58 q17 :);
          have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q59 :); have q61 := (@Transfer.Prog.models_push q15.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes c v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) c) (tap f v a) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run
          (q15.run i)))⟩, q5 (q7.run (q15.run i))⟩, q8 (q15.run i)⟩) (fun i => Tape.tap (q8 (q15.run i)) (q10 (q15.run i)) (q16 i).fn) q20 q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ (fun i => q10
          (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q11 q15) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q62 (@Transfer.tr_std q15.stage ℝ 0) :);
          have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax a 0) _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (max a 0) _ (fun i => max (q10 (q15.run i)) 0) q61 q64 :);
          have q66 := (Transfer.Prog.tr_readProp _ (fun ρ => Block.Clamp (Tape.block ρ.1.2) ρ.2) _ _ q65 :); have q69 := (fun (q67 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run (q15.run q67)))) (q5 (q7.run (q15.run q67))) (q8
          (q15.run q67)) (q10 (q15.run q67)) (q16 q67) :); have q70 := (Transfer.finish (Reel.Clamp (tap f v a) (max a 0)) _ q66 q69 :); (Transfer.doneBase q15.stage _ q70 :) :); (Transfer.discharge _ _ (scans c) _ _ q14 q71 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℝ) q72 :) :); (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q74 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
          (@Transfer.Prog.models_empty q1) q3)) q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q78 :)
        exact Transfer.doneClose _ _ q80); clear c good f h v a ha; intro capture v c a f); apply Ctx.clamp_tap <;> simp

/-- Entropy: price of tap in cold at depth one. -/
def h (f : Scan c) : z.G.R := f.one.fare ω

theorem recOne (f : Scan c) (hc : c.Sound) : Record ω f.one (f.h ω) :=
  (good f hc _ z.G.mod_one).record _

theorem nn (f : Scan c) (hc : c.Sound) : 0 ≤ f.h ω := by
  refine (hc.zero ω _).mono (f.recOne ω hc) ?_
  (suffices q0 : ∀ (capture : Frame) {c : Ctx (W := Catalog.Slot (g := capture.g) (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C))} (f : Shot (c.Ω (α := Catalog.Sym (Catalog.tokens capture.C)))), LE.le (α := Test
     (Clock.ports capture.K none) (c.Ω (α := Catalog.Sym (Catalog.tokens capture.C)))) (Tape.scene (α := Catalog.Sym (Catalog.tokens capture.C)) (Tape.step (α := Catalog.Sym (Catalog.tokens capture.C)) c (OfNat.ofNat (nat_lit 0))))
     (Tape.scene (α := Catalog.Sym (Catalog.tokens capture.C)) (Tape.tap (α := Catalog.Sym (Catalog.tokens capture.C)) c (OfNat.ofNat (nat_lit 1)) f.fn)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q15 := cold z
      have q56 := fun (q20 : ShelfModel.Stage) => have q54 := (fun (q21 : ShelfModel.Sample → Frame) (q22 : Rep q20 z.f q21) => have q52 := (fun (q23 : Reidx q20) (q24 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q21
        (q23.run i)).C))) (q25 : Rep q23.stage c q24) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q21 (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q22 q23) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ q24 q28 q25 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q29 :); have q50 := (fun
        (q26 : ShelfModel.Sample → ℝ) (q27 : @Rep q23.stage (fixed ℝ) (fun i => ℝ) 1 q26) => have q49 := (fun (q31 : Reidx q23.stage) (q32 : (i : ShelfModel.Sample) → Shot (q24 (q31.run i)).Ω) (q33 : Rep q31.stage f q32) => have q47 := (fun
        (q34 : Reidx q31.stage) (q35 : (i : ShelfModel.Sample) → Option (q21 (q23.run (q31.run (q34.run i)))).K.V) (q36 : Rep q34.stage q15 q35) => have q37 := (Rep.reidx (Rep.reidx (Rep.reidx q22 q23) q31) q34 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q21 (q23.run (q31.run (q34.run i)))) (@Transfer.Prog.models_empty q34.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
        Option ρ.2.K.V) (modes z) _ q15 _ q35 q38 q36 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) _ c _ (fun i => q24 (q31.run (q34.run i))) q39 (@Rep.reidx _ _ _ c _
        (@Rep.reidx _ _ _ c q24 q25 q31) q34) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => q26 (q31.run (q34.run i))) q40 (Rep.reidx (Rep.reidx q27 q31) q34) :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) (scans c) _ f _ (fun i => q32 (q34.run i)) q41 (Rep.reidx q33 q34) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
        (contexts z) _ c _ (fun i => q24 (q31.run (q34.run i))) q38 (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q24 q25 q31) q34) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ q15 _ q35 q43 q36 :);
        have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q44 :); have q46 := (@Transfer.Prog.fits q34.stage ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
        (Catalog.tokens ρ.1.2.C))) × ℝ) × Shot ρ.1.2.Ω) (fun ρ => Tape ρ.1.1.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (fun ρ => Tape.tap ρ.1.1.2 ρ.1.2 ρ.2.fn) (Transfer.Prog.push
        ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) (scans c) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx
        (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q15) c) 1) f) (tapes c q15) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q21 (q23.run (q31.run
        (q34.run i)))⟩, q35 i⟩, q24 (q31.run (q34.run i))⟩, q26 (q31.run (q34.run i))⟩, q32 (q34.run i)⟩) q42 q45 :); (Transfer.doneBase q34.stage _ q46 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q22 q23) q31))) q47 :) :); (Transfer.discharge _ _ (scans c) _ _ q30 q49 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage Type ℝ) q50 :) :); (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType q20 _ _ _ _ (@Transfer.Prog.models_push q20 (PUnit.{1}) _ _ _ z.f _ q21
        (@Transfer.Prog.models_empty q20) q22)) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 2) Frame) q54 :)
      have q71 := fun (q1 : ShelfModel.Stage) => have q69 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q67 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2
        (q4.run i)).C))) (q6 : Rep q4.stage c q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q8 :); have q66 := (fun
        (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Shot (q5 (q10.run i)).Ω) (q12 : Rep q10.stage f q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i)))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (cold._proof_1 z) _ q13 :); have q16 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Frame)
        (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q15 (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run i))⟩) (fun i => none) q13 q14 :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) _ c _ (fun i => q5 (q10.run i)) q16 (@Rep.reidx _ _ _ c q5 q6 q10) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Reel.step._proof_1 z c q15 0) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q17 (@Transfer.tr_std _ ℝ _)) :); have q19 := (@Transfer.Prog.models_push q10.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx
        (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes c q15) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
        (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q15) c) (Reel.step c q15 0) (fun i =>
        ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, none⟩, q5 (q10.run i)⟩) (fun i => Tape.step (q5 (q10.run i)) 0) q17 q18 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q17
        (@Transfer.tr_std q10.stage ℝ 1) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) (scans c) _ f _ q11 q57 q12 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q56) _ q58 :);
        have q60 := (@Transfer.Prog.models_push q10.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (fun ρ => Tape ρ.1.2
        (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (tapes c q15) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes c q15)
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q15) c) (Reel.step c q15 0)) (one f) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, none⟩, q5 (q10.run i)⟩, Tape.step (q5 (q10.run i)) 0⟩)
        (fun i => Tape.tap (q5 (q10.run i)) 1 (q11 i).fn) q19 q59 :); have q61 := (Transfer.Prog.tr_readProp _ (fun ρ => Tape.scene ρ.1.2 ≤ Tape.scene ρ.2) _ _ q60 :); have q64 := (fun (q62 : ShelfModel.Sample) => @q0 (q2 (q4.run
        (q10.run q62))) (q5 (q10.run q62)) (q11 q62) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q61 q64) :) :); (Transfer.discharge _ _ (scans c) _ _ q9 q66 :) :); (Transfer.discharge _ _ (contexts z) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q69 :)
      exact Transfer.doneClose _ _ q71); clear c nn f hc; intro capture c f); exact Tape.zero_le_tap ..

theorem le_rate (f : Scan c) (hc : c.Sound) : f.h ω ≤ c.rate ω := by
  have r := hc.step ω (cold z) z.G.mod_one; simp only [Scale.res_one,one_mul] at r
  refine (f.recOne ω hc).mono r ?_
  (suffices q0 : ∀ (capture : Frame) {c : Ctx (W := Catalog.Slot (g := capture.g) (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C))} (f : Shot (c.Ω (α := Catalog.Sym (Catalog.tokens capture.C)))), LE.le (α := Test
     (Clock.ports capture.K none) (c.Ω (α := Catalog.Sym (Catalog.tokens capture.C)))) (Tape.scene (α := Catalog.Sym (Catalog.tokens capture.C)) (Tape.tap (α := Catalog.Sym (Catalog.tokens capture.C)) c (OfNat.ofNat (nat_lit 1)) f.fn))
     (Tape.scene (α := Catalog.Sym (Catalog.tokens capture.C)) (Tape.step (α := Catalog.Sym (Catalog.tokens capture.C)) c (OfNat.ofNat (nat_lit 1)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q15 := cold z
      have q54 := fun (q18 : ShelfModel.Stage) => have q52 := (fun (q19 : ShelfModel.Sample → Frame) (q20 : Rep q18 z.f q19) => have q50 := (fun (q21 : Reidx q18) (q22 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q19
        (q21.run i)).C))) (q23 : Rep q21.stage c q22) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q19 (q21.run i)) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q20 q21) :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ q22 q26 q23 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q27 :); have q48 := (fun
        (q24 : ShelfModel.Sample → ℝ) (q25 : @Rep q21.stage (fixed ℝ) (fun i => ℝ) 1 q24) => have q47 := (fun (q29 : Reidx q21.stage) (q30 : (i : ShelfModel.Sample) → Shot (q22 (q29.run i)).Ω) (q31 : Rep q29.stage f q30) => have q45 := (fun
        (q32 : Reidx q29.stage) (q33 : (i : ShelfModel.Sample) → Option (q19 (q21.run (q29.run (q32.run i)))).K.V) (q34 : Rep q32.stage q15 q33) => have q35 := (Rep.reidx (Rep.reidx (Rep.reidx q20 q21) q29) q32 :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q19 (q21.run (q29.run (q32.run i)))) (@Transfer.Prog.models_empty q32.stage) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
        Option ρ.2.K.V) (modes z) _ q15 _ q33 q36 q34 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) _ c _ (fun i => q22 (q29.run (q32.run i))) q37 (@Rep.reidx _ _ _ c _
        (@Rep.reidx _ _ _ c q22 q23 q29) q32) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => q24 (q29.run (q32.run i))) q38 (Rep.reidx (Rep.reidx q25 q29) q32) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) (scans c) _ f _ (fun i => q30 (q32.run i)) q39 (Rep.reidx q31 q32) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
        (contexts z) _ c _ (fun i => q22 (q29.run (q32.run i))) q36 (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q22 q23 q29) q32) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ q15 _ q33 q41 q34 :);
        have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q42 :); have q44 := (@Transfer.Prog.fits q32.stage ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
        (Catalog.tokens ρ.1.2.C))) × ℝ) × Shot ρ.1.2.Ω) (fun ρ => Tape ρ.1.1.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (fun ρ => Tape.tap ρ.1.1.2 ρ.1.2 ρ.2.fn) (Transfer.Prog.push
        ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) (scans c) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx
        (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q15) c) 1) f) (tapes c q15) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q19 (q21.run (q29.run
        (q32.run i)))⟩, q33 i⟩, q22 (q29.run (q32.run i))⟩, q24 (q29.run (q32.run i))⟩, q30 (q32.run i)⟩) q40 q43 :); (Transfer.doneBase q32.stage _ q44 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q20 q21) q29))) q45 :) :); (Transfer.discharge _ _ (scans c) _ _ q28 q47 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21.stage Type ℝ) q48 :) :); (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType q18 _ _ _ _ (@Transfer.Prog.models_push q18 (PUnit.{1}) _ _ _ z.f _ q19
        (@Transfer.Prog.models_empty q18) q20)) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type 2) Frame) q52 :)
      have q71 := fun (q1 : ShelfModel.Stage) => have q69 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q67 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2
        (q4.run i)).C))) (q6 : Rep q4.stage c q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q8 :); have q66 := (fun
        (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Shot (q5 (q10.run i)).Ω) (q12 : Rep q10.stage f q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i)))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (cold._proof_1 z) _ q13 :); have q16 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Frame)
        (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q15 (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run i))⟩) (fun i => none) q13 q14 :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) _ c _ (fun i => q5 (q10.run i)) q16 (@Rep.reidx _ _ _ c q5 q6 q10) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ 1 _ (fun i => 1) q17 (@Transfer.tr_std q10.stage ℝ 1) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) (scans c) _ f _ q11 q55 q12 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q54) _ q56 :); have q58 := (@Transfer.Prog.models_push q10.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Tape ρ.2
        (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes c q15) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
        (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q15) c) (one f) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, none⟩, q5 (q10.run i)⟩) (fun i => Tape.tap
        (q5 (q10.run i)) 1 (q11 i).fn) q17 q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.step._proof_1 z c q15 1) _ q55 :); have q60 := (@Transfer.Prog.models_push q10.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (tapes c q15)
        (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes c q15) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q15) c) (one f)) (Reel.step c q15 1) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, none⟩, q5 (q10.run i)⟩, Tape.tap (q5 (q10.run i)) 1
        (q11 i).fn⟩) (fun i => Tape.step (q5 (q10.run i)) 1) q58 q59 :); have q61 := (Transfer.Prog.tr_readProp _ (fun ρ => Tape.scene ρ.1.2 ≤ Tape.scene ρ.2) _ _ q60 :); have q64 := (fun (q62 : ShelfModel.Sample) => @q0 (q2 (q4.run
        (q10.run q62))) (q5 (q10.run q62)) (q11 q62) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q61 q64) :) :); (Transfer.discharge _ _ (scans c) _ _ q9 q66 :) :); (Transfer.discharge _ _ (contexts z) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q69 :)
      exact Transfer.doneClose _ _ q71); clear c le_rate f hc r; intro capture c f)
  exact Tape.clamp_upper (Ctx.clamp_tap _ _ _ (by norm_num) le_rfl)

theorem scaled (f : Scan c) (hc : c.Sound) {a} (ha : z.G.Mod a) (l : 0 ≤ a) :
    Record ω (f.tap (cold z) a) (z.G.res a * f.h ω) := by
  refine ⟨good _ hc _ ha,?_⟩
  have k := (good f hc (cold z) ha).record ω
  have e := k.reads.eq ((f.recOne ω hc).reads.mul ha) hc.on (by
    (suffices q0 : ∀ (F : Frame) {a : ℝ}, 0 ≤ a → ∀ {c : Ctx (Catalog.Sym (Catalog.tokens F.C))} (f : Shot c.Ω) (w : Oracle.World), Window F c w → (fun w => Db.fare (F.reader.table w) none (Tape.tap c a f.fn)) w = (a • fun w => Db.fare
       (F.reader.table w) none (Tape.tap c 1 f.fn)) w from (by
        set_option backward.isDefEq.respectTransparency false in
        let q8 := fixed ℝ
        let q19 := contexts z
        let q34 := cold z
        let q35 := Reel.reader (tap f q34 a)
        let q64 := tapes c q34
        have q75 := fun (q38 : ShelfModel.Stage) => have q73 := (fun (q39 : ShelfModel.Sample → Frame) (q40 : Rep q38 z.f q39) => have q71 := (fun (q41 : Reidx q38) (q42 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q39
          (q41.run i)).C))) (q43 : Rep q41.stage c q42) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q39 (q41.run i)) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q40 q41) :);
          have q47 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q19 _ c _ q42 q46 q43 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q47 :); have q69 := (fun
          (q44 : ShelfModel.Sample → ℝ) (q45 : Rep q41.stage a q44) => have q68 := (fun (q49 : Reidx q41.stage) (q50 : (i : ShelfModel.Sample) → Shot (q42 (q49.run i)).Ω) (q51 : Rep q49.stage f q50) => have q66 := (fun
          (q52 : Reidx q49.stage) (q53 : (i : ShelfModel.Sample) → Option (q39 (q41.run (q49.run (q52.run i)))).K.V) (q54 : Rep q52.stage q34 q53) => have q55 := (Rep.reidx (Rep.reidx (Rep.reidx q40 q41) q49) q52 :);
          have q56 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q39 (q41.run (q49.run (q52.run i)))) (@Transfer.Prog.models_empty q52.stage) q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
          Option ρ.2.K.V) (modes z) _ q34 _ q53 q56 q54 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q19 _ c _ (fun i => q42 (q49.run (q52.run i))) q57 (@Rep.reidx _ q19 _ c _
          (@Rep.reidx _ q19 _ c q42 q43 q49) q52) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ a _ (fun i => q44 (q49.run (q52.run i))) q58 (Rep.reidx (Rep.reidx q45 q49) q52) :); have q60 := (Transfer.Prog.models_push _
          (fun ρ => Shot ρ.1.2.Ω) (scans c) _ f _ (fun i => q50 (q52.run i)) q59 (Rep.reidx q51 q52) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q19 _ c _ (fun i => q42 (q49.run
          (q52.run i))) q56 (@Rep.reidx _ q19 _ c _ (@Rep.reidx _ q19 _ c q42 q43 q49) q52) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ q34 _ q53 q61 q54 :); have q63 := (Transfer.Prog.rep_readType _
          (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q62 :); have q65 := (@Transfer.Prog.fits q52.stage ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) × ℝ) × Shot ρ.1.2.Ω) (fun ρ => Tape ρ.1.1.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (fun ρ => Tape.tap ρ.1.1.2 ρ.1.2 ρ.2.fn) (Transfer.Prog.push
          ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) (scans c) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx
          (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
          (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q34) c) a) f) q64 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q39 (q41.run (q49.run (q52.run i)))⟩, q53 i⟩, q42 (q49.run
          (q52.run i))⟩, q44 (q49.run (q52.run i))⟩, q50 (q52.run i)⟩) q60 q63 :); (Transfer.doneBase q52.stage _ q65 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q40 q41) q49))) q66 :) :); (Transfer.discharge _ _ (scans c) _ _ q48 q68 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q41.stage Type ℝ) q69 :) :); (Transfer.discharge _ _ q19 _ _ (@Transfer.Prog.rep_readType q38 _ _ _ _ (@Transfer.Prog.models_push q38 (PUnit.{1}) _ _ _ z.f _ q39 (@Transfer.Prog.models_empty q38) q40)) q71 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 (Type 2) Frame) q73 :)
        let q89 := a • Reel.reader (one f)
        have q90 := @instSMulHyElArrFixed._proof_1 Oracle.Worlds ℝ ℝ instSMulOfMul a (Reel.reader (one f))
        have q127 := fun (q91 : ShelfModel.Stage) => have q125 := (fun (q92 : ShelfModel.Sample → Frame) (q93 : Rep q91 z.f q92) => have q123 := (fun (q94 : Reidx q91) (q95 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q92
          (q94.run i)).C))) (q96 : Rep q94.stage c q95) => have q99 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q92 (q94.run i)) (@Transfer.Prog.models_empty q94.stage) (Rep.reidx q93 q94) :);
          have q100 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q19 _ c _ q95 q99 q96 :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q100 :); have q121 := (fun
          (q97 : ShelfModel.Sample → ℝ) (q98 : @Rep q94.stage q8 (fun i => ℝ) 1 q97) => have q120 := (fun (q102 : Reidx q94.stage) (q103 : (i : ShelfModel.Sample) → Shot (q95 (q102.run i)).Ω) (q104 : Rep q102.stage f q103) =>
          have q118 := (fun (q105 : Reidx q102.stage) (q106 : (i : ShelfModel.Sample) → Option (q92 (q94.run (q102.run (q105.run i)))).K.V) (q107 : Rep q105.stage q34 q106) => have q108 := (Rep.reidx (Rep.reidx
          (Rep.reidx q93 q94) q102) q105 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q92 (q94.run (q102.run (q105.run i)))) (@Transfer.Prog.models_empty q105.stage) q108 :);
          have q110 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ q34 _ q106 q109 q107 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q19 _ c _ (fun i => q95
          (q102.run (q105.run i))) q110 (@Rep.reidx _ q19 _ c _ (@Rep.reidx _ q19 _ c q95 q96 q102) q105) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ 1 _ (fun i => q97 (q102.run (q105.run i))) q111 (Rep.reidx
          (Rep.reidx q98 q102) q105) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) (scans c) _ f _ (fun i => q103 (q105.run i)) q112 (Rep.reidx q104 q105) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Ctx
          (Catalog.Sym (Catalog.tokens ρ.2.C))) q19 _ c _ (fun i => q95 (q102.run (q105.run i))) q109 (@Rep.reidx _ q19 _ c _ (@Rep.reidx _ q19 _ c q95 q96 q102) q105) :); have q115 := (Transfer.Prog.models_push _ (fun ρ =>
          Option ρ.1.2.K.V) (modes z) _ q34 _ q106 q114 q107 :); have q116 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q115 :); have q117 := (@Transfer.Prog.fits q105.stage
          ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) × Shot ρ.1.2.Ω) (fun ρ => Tape ρ.1.1.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (fun ρ =>
          Tape.tap ρ.1.1.2 ρ.1.2 ρ.2.fn) (Transfer.Prog.push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) (scans c) (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q34) c) 1) f) q64 (fun i =>
          ⟨⟨⟨⟨⟨PUnit.unit, q92 (q94.run (q102.run (q105.run i)))⟩, q106 i⟩, q95 (q102.run (q105.run i))⟩, q97 (q102.run (q105.run i))⟩, q103 (q105.run i)⟩) q113 q116 :); (Transfer.doneBase q105.stage _ q117 :) :); (Transfer.discharge _ _
          (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q93 q94) q102))) q118 :) :); (Transfer.discharge _ _
          (scans c) _ _ q101 q120 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q94.stage Type ℝ) q121 :) :); (Transfer.discharge _ _ q19 _ _ (@Transfer.Prog.rep_readType q91 _ _ _ _ (@Transfer.Prog.models_push q91
          (PUnit.{1}) _ _ _ z.f _ q92 (@Transfer.Prog.models_empty q91) q93)) q123 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q91 (Type 2) Frame) q125 :)
        have q152 := fun (q1 : ShelfModel.Stage) => have q150 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q148 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 0) :); have q146 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q4.stage a q6) =>
          have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ a _ q6 q9 q7 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q10 :); have q145 := (fun (q12 : Reidx q4.stage)
          (q13 : ∀ (i : ShelfModel.Sample), 0 ≤ q6 (q12.run i)) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx
          (Rep.reidx q3 q4) q12) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q14 :); have q144 := (fun (q16 : Reidx q12.stage) (q17 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym
          (Catalog.tokens (q2 (q4.run (q12.run (q16.run i)))).C))) (q18 : Rep q16.stage c q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q12.run (q16.run i))))
          (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q19 _ c _ q17 q20 q18 :);
          have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q21 :); have q143 := (fun (q23 : Reidx q16.stage) (q24 : (i : ShelfModel.Sample) → Shot (q17 (q23.run i)).Ω) (q25 : Rep q23.stage f q24) => have q137 := (fun
          (q26 : Obj.El Oracle.Worlds) (q27 : Reidx q23.stage) (q28 : ShelfModel.Sample → Oracle.World) (q29 : Rep q27.stage q26 q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
          (q12.run (q16.run (q23.run (q27.run i)))))) (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q16) q23) q27) :);
          have q31 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q19 _ c _ (fun i => q17 (q23.run (q27.run i))) q30 (Rep.reidx (@Rep.reidx _ q19 _ c q17 q18 q23) q27) :);
          have q32 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ q26 _ q28 q31 q29 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => Window ρ.1.1.2 ρ.1.2 ρ.2) _ _ q32 :);
          have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (cold._proof_1 z) _ q30 :); have q37 := (@Transfer.Prog.models_push q27.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V)
          (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q19 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) c) q34 (fun i =>
          ⟨⟨PUnit.unit, q2 (q4.run (q12.run (q16.run (q23.run (q27.run i)))))⟩, q17 (q23.run (q27.run i))⟩) (fun i => none) q31 q36 :); have q76 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q12) q16) q23) q27 :);
          have q77 := (@Transfer.Prog.models_push q27.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q34 (fun i => ⟨PUnit.unit, q2
          (q4.run (q12.run (q16.run (q23.run (q27.run i)))))⟩) (fun i => none) q30 q36 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q19 _ c _ (fun i => q17 (q23.run (q27.run i))) q77
          (Rep.reidx (@Rep.reidx _ q19 _ c q17 q18 q23) q27) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ a _ (fun i => q6 (q12.run (q16.run (q23.run (q27.run i))))) q78 q76 :); have q80 := (Transfer.Prog.models_push _
          (fun ρ => Shot ρ.1.2.Ω) (scans c) _ f _ (fun i => q24 (q27.run i)) q79 (Rep.reidx q25 q27) :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q75) _ q80 :); have q82 := (@Transfer.Prog.models_push q27.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) q64 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q19 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) c) q34) (tap f q34 a) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q12.run (q16.run (q23.run (q27.run i)))))⟩, q17 (q23.run (q27.run i))⟩, none⟩) (fun i => Tape.tap (q17 (q23.run (q27.run i))) (q6
          (q12.run (q16.run (q23.run (q27.run i))))) (q24 (q27.run i)).fn) q37 q81 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z c q34 (tap f q34 a)) _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q27.stage) (@Transfer.tr_std q27.stage Type Oracle.World) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q8 _ (fun i => ℝ) q84 (@Transfer.tr_std q27.stage Type ℝ) :); have q86 := (@Transfer.Prog.models_push q27.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds q8)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q8) q35 (fun i =>
          ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((q2 (q4.run (q12.run (q16.run (q23.run (q27.run i)))))).reader.table w) none (Tape.tap (q17 (q23.run (q27.run i))) (q6 (q12.run (q16.run (q23.run (q27.run i))))) (q24
          (q27.run i)).fn)) q85 q83 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q26 _ q28 q86 q29 :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds q8 q35 q26) _ q87 :);
          have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q127) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ q78 (@Transfer.tr_std _ ℝ _)) (Rep.reidx q25 q27)) :);
          have q129 := (@Transfer.Prog.models_push q27.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) q64 (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q19
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) c) q34) (one f) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q12.run (q16.run (q23.run (q27.run i)))))⟩, q17 (q23.run (q27.run i))⟩, none⟩) (fun i =>
          Tape.tap (q17 (q23.run (q27.run i))) 1 (q24 (q27.run i)).fn) q37 q128 :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z c q34 (one f)) _ q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q8 _ a _ (fun i => q6 (q12.run (q16.run (q23.run (q27.run i))))) q84 q76 :); have q132 := (@Transfer.Prog.models_push q27.stage ((_ : (_ : PUnit.{1}) × Type) × ℝ) (fun ρ => ρ.1.2 → ℝ) (Arr Oracle.Worlds q8) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => ℝ) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) a) (Reel.reader (one f)) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, q6 (q12.run
          (q16.run (q23.run (q27.run i))))⟩) (fun i w => Db.fare ((q2 (q4.run (q12.run (q16.run (q23.run (q27.run i)))))).reader.table w) none (Tape.tap (q17 (q23.run (q27.run i))) 1 (q24 (q27.run i)).fn)) q131 q130 :);
          have q133 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds q8) _ q89 _ (fun i => q6 (q12.run (q16.run (q23.run (q27.run i)))) • fun w => Db.fare ((q2 (q4.run (q12.run (q16.run (q23.run
          (q27.run i)))))).reader.table w) none (Tape.tap (q17 (q23.run (q27.run i))) 1 (q24 (q27.run i)).fn)) q85 (Transfer.Prog.rep_read _ _ _ _ _ q90 _ q132) :); have q134 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) Oracle.Worlds _ q26 _ q28 q133 q29 :); have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds q8 q89 q26) _ q134 :); have q136 := (Transfer.tr_eq _ _ (ieval q35 q26) (ieval q89 q26) _ _ q88 q135 :);
          (Transfer.tr_arrow (window c q26) _ _ _ q33 q136 :) :); have q138 := (@Transfer.tr_all q23.stage Oracle.Worlds (fun i => Oracle.World) (fun w => window c w → ieval q35 w = ieval q89 w) (fun i w => Window (q2 (q4.run (q12.run
          (q16.run (q23.run i))))) (q17 (q23.run i)) w → Db.fare ((q2 (q4.run (q12.run (q16.run (q23.run i))))).reader.table w) none (Tape.tap (q17 (q23.run i)) (q6 (q12.run (q16.run (q23.run i)))) (q24 i).fn) = (q6 (q12.run (q16.run
          (q23.run i))) • fun w => Db.fare ((q2 (q4.run (q12.run (q16.run (q23.run i))))).reader.table w) none (Tape.tap (q17 (q23.run i)) 1 (q24 i).fn)) w) (@Transfer.tr_std q23.stage Type Oracle.World) q137 :); have q141 := (fun
          (q139 : ShelfModel.Sample) => @q0 (q2 (q4.run (q12.run (q16.run (q23.run q139))))) _ (q13 (q16.run (q23.run q139))) (q17 (q23.run q139)) (q24 q139) :); (Transfer.doneBase q23.stage _ (Transfer.finish _ _ q138 q141) :) :);
          (Transfer.discharge _ _ (scans c) _ _ q22 q143 :) :); (Transfer.discharge _ _ q19 _ _ q15 q144 :) :); (Transfer.dischargeProof _ _ _ l _ q11 q145 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q4.stage Type ℝ) q146 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q148 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q150 :)
        exact Transfer.doneClose _ _ q152); clear c scaled f hc a ha l k; intro F a l c f); exact fun w hw => hw.db.fare_tap _ l _)
  rw [← e]; exact k.reads

theorem inj (f : Scan c) (hc : c.Sound) (hf : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Shot (delta% ρ.2).Ω) (fun ρ => Function.Injective (delta% ρ.2).fn)
  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => Shot (delta% ρ.2).Ω) (scans c) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens
  (delta% ρ.2).C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) c) f))) :
    f.h ω = c.rate ω := by
  have r := hc.step ω (cold z) z.G.mod_one; simp only [Scale.res_one,one_mul] at r
  refine (le_rate ω f hc).antisymm (r.mono (f.recOne ω hc) ?_)
  (suffices q0 : ∀ (capture : Frame) {c : Ctx (W := Catalog.Slot (g := capture.g) (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C))} (f : Shot (c.Ω (α := Catalog.Sym
     (Catalog.tokens capture.C)))), Function.Injective f.fn → LE.le (α := Test (Clock.ports capture.K none) (c.Ω (α := Catalog.Sym (Catalog.tokens capture.C)))) (Tape.scene (α := Catalog.Sym (Catalog.tokens capture.C)) (Tape.step
     (α := Catalog.Sym (Catalog.tokens capture.C)) c (OfNat.ofNat (nat_lit 1)))) (Tape.scene (α := Catalog.Sym (Catalog.tokens capture.C)) (Tape.tap (α := Catalog.Sym (Catalog.tokens capture.C)) c (OfNat.ofNat (nat_lit 1)) f.fn)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q21 := cold z
      have q62 := fun (q26 : ShelfModel.Stage) => have q60 := (fun (q27 : ShelfModel.Sample → Frame) (q28 : Rep q26 z.f q27) => have q58 := (fun (q29 : Reidx q26) (q30 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q27
        (q29.run i)).C))) (q31 : Rep q29.stage c q30) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q27 (q29.run i)) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx q28 q29) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ q30 q34 q31 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q35 :); have q56 := (fun
        (q32 : ShelfModel.Sample → ℝ) (q33 : @Rep q29.stage (fixed ℝ) (fun i => ℝ) 1 q32) => have q55 := (fun (q37 : Reidx q29.stage) (q38 : (i : ShelfModel.Sample) → Shot (q30 (q37.run i)).Ω) (q39 : Rep q37.stage f q38) => have q53 := (fun
        (q40 : Reidx q37.stage) (q41 : (i : ShelfModel.Sample) → Option (q27 (q29.run (q37.run (q40.run i)))).K.V) (q42 : Rep q40.stage q21 q41) => have q43 := (Rep.reidx (Rep.reidx (Rep.reidx q28 q29) q37) q40 :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q27 (q29.run (q37.run (q40.run i)))) (@Transfer.Prog.models_empty q40.stage) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
        Option ρ.2.K.V) (modes z) _ q21 _ q41 q44 q42 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) _ c _ (fun i => q30 (q37.run (q40.run i))) q45 (@Rep.reidx _ _ _ c _
        (@Rep.reidx _ _ _ c q30 q31 q37) q40) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => q32 (q37.run (q40.run i))) q46 (Rep.reidx (Rep.reidx q33 q37) q40) :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) (scans c) _ f _ (fun i => q38 (q40.run i)) q47 (Rep.reidx q39 q40) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
        (contexts z) _ c _ (fun i => q30 (q37.run (q40.run i))) q44 (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q30 q31 q37) q40) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ q21 _ q41 q49 q42 :);
        have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q50 :); have q52 := (@Transfer.Prog.fits q40.stage ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
        (Catalog.tokens ρ.1.2.C))) × ℝ) × Shot ρ.1.2.Ω) (fun ρ => Tape ρ.1.1.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (fun ρ => Tape.tap ρ.1.1.2 ρ.1.2 ρ.2.fn) (Transfer.Prog.push
        ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) (scans c) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx
        (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q21) c) 1) f) (tapes c q21) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q27 (q29.run (q37.run
        (q40.run i)))⟩, q41 i⟩, q30 (q37.run (q40.run i))⟩, q32 (q37.run (q40.run i))⟩, q38 (q40.run i)⟩) q48 q51 :); (Transfer.doneBase q40.stage _ q52 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q28 q29) q37))) q53 :) :); (Transfer.discharge _ _ (scans c) _ _ q36 q55 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29.stage Type ℝ) q56 :) :); (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType q26 _ _ _ _ (@Transfer.Prog.models_push q26 (PUnit.{1}) _ _ _ z.f _ q27
        (@Transfer.Prog.models_empty q26) q28)) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type 2) Frame) q60 :)
      have q75 := fun (q1 : ShelfModel.Stage) => have q73 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q71 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2
        (q4.run i)).C))) (q6 : Rep q4.stage c q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q8 :); have q70 := (fun
        (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Shot (q5 (q10.run i)).Ω) (q12 : Rep q10.stage f q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i)))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ (fun i => q5 (q10.run i)) q13
        (@Rep.reidx _ _ _ c q5 q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.2.Ω) (scans c) _ f _ q11 q14 q12 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => Function.Injective ρ.2.fn) _ _ q15 :);
        have q69 := (fun (q17 : Reidx q10.stage) (q18 : ∀ (i : ShelfModel.Sample), Function.Injective (q11 (q17.run i)).fn) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run
        (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (cold._proof_1 z) _ q19 :); have q22 := (@Transfer.Prog.models_push q17.stage
        ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q21 (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q17.run i)))⟩) (fun i =>
        none) q19 q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) _ c _ (fun i => q5 (q10.run (q17.run i))) q22 (@Rep.reidx _ _ _ c _
        (@Rep.reidx _ _ _ c q5 q6 q10) q17) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.step._proof_1 z c q21 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q23 (@Transfer.tr_std _ ℝ _)) :);
        have q25 := (@Transfer.Prog.models_push q17.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes c q21)
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q21) c) (Reel.step c q21 1) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q17.run i)))⟩, none⟩, q5 (q10.run (q17.run i))⟩) (fun i => Tape.step (q5
        (q10.run (q17.run i))) 1) q23 q24 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q23 (@Transfer.tr_std _ ℝ _))
        (@Rep.reidx _ _ _ f q11 q12 q17)) :); have q64 := (@Transfer.Prog.models_push q17.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Tape ρ.2
        (Clock.ports ρ.1.1.2.K ρ.1.2)) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (tapes c q21) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ =>
        Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes c q21) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q21) c) (Reel.step c q21 1)) (one f) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run
        (q17.run i)))⟩, none⟩, q5 (q10.run (q17.run i))⟩, Tape.step (q5 (q10.run (q17.run i))) 1⟩) (fun i => Tape.tap (q5 (q10.run (q17.run i))) 1 (q11 (q17.run i)).fn) q25 q63 :); have q65 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Tape.scene ρ.1.2 ≤ Tape.scene ρ.2) _ _ q64 :); have q67 := (fun (q66 : ShelfModel.Sample) => q0 _ _ (q18 q66) :); (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q65 q67) :) :); (Transfer.dischargeProof _ _ _ hf _ q16 q69 :) :);
        (Transfer.discharge _ _ (scans c) _ _ q9 q70 :) :); (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
        (@Transfer.Prog.models_empty q1) q3)) q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q73 :)
      exact Transfer.doneClose _ _ q75); clear c inj f hc hf r; intro capture c f hf)
  refine (Tape.step_le ..).trans (Test.exact_le.mpr ?_)
  intro x y hxy; exact hf (hxy.eq (Tape.tap_read ..))

/-- Tap no heating penalty in full-injective case. -/
theorem step_like (f : Scan c) (hc : c.Sound) (hf : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Shot (delta% ρ.2).Ω) (fun ρ => Function.Injective (delta% ρ.2).fn)
  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => Shot (delta% ρ.2).Ω) (scans c) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens
  (delta% ρ.2).C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) c) f))) (v)
    {a} (ha : z.G.Mod a) :
    (f.tap v a).fare ω = z.G.res (max a 0) * c.rate ω := by
  have r := hc.step ω v (ha.max z.G.mod_zero)
  have s := (f.good hc v ha).record ω
  refine (s.mono r ?_).antisymm (r.mono s ?_)
  · (suffices q0 : ∀ (capture : Frame) (v : Option capture.K.V) {c : Ctx (W := Catalog.Slot (g := capture.g) (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C))} {a : ℝ} (f : Shot (c.Ω (α := Catalog.Sym
       (Catalog.tokens capture.C)))), LE.le (α := Test (Clock.ports capture.K v) (c.Ω (α := Catalog.Sym (Catalog.tokens capture.C)))) (Tape.scene (α := Catalog.Sym (Catalog.tokens capture.C)) (Tape.tap (α := Catalog.Sym
       (Catalog.tokens capture.C)) c a f.fn)) (Tape.scene (α := Catalog.Sym (Catalog.tokens capture.C)) (Tape.step (α := Catalog.Sym (Catalog.tokens capture.C)) c (max a (OfNat.ofNat (nat_lit 0))))) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q57 := fun (q21 : ShelfModel.Stage) => have q55 := (fun (q22 : ShelfModel.Sample → Frame) (q23 : Rep q21 z.f q22) => have q53 := (fun (q24 : Reidx q21) (q25 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q22
          (q24.run i)).C))) (q26 : Rep q24.stage c q25) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q22 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q23 q24) :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ q25 q29 q26 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q30 :); have q51 := (fun
          (q27 : ShelfModel.Sample → ℝ) (q28 : Rep q24.stage a q27) => have q50 := (fun (q32 : Reidx q24.stage) (q33 : (i : ShelfModel.Sample) → Shot (q25 (q32.run i)).Ω) (q34 : Rep q32.stage f q33) => have q48 := (fun
          (q35 : Reidx q32.stage) (q36 : (i : ShelfModel.Sample) → Option (q22 (q24.run (q32.run (q35.run i)))).K.V) (q37 : Rep q35.stage v q36) => have q38 := (Rep.reidx (Rep.reidx (Rep.reidx q23 q24) q32) q35 :);
          have q39 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q22 (q24.run (q32.run (q35.run i)))) (@Transfer.Prog.models_empty q35.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
          Option ρ.2.K.V) (modes z) _ v _ q36 q39 q37 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) _ c _ (fun i => q25 (q32.run (q35.run i))) q40 (@Rep.reidx _ _ _ c _
          (@Rep.reidx _ _ _ c q25 q26 q32) q35) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ (fun i => q27 (q32.run (q35.run i))) q41 (Rep.reidx (Rep.reidx q28 q32) q35) :);
          have q43 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) (scans c) _ f _ (fun i => q33 (q35.run i)) q42 (Rep.reidx q34 q35) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
          (contexts z) _ c _ (fun i => q25 (q32.run (q35.run i))) q39 (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q25 q26 q32) q35) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ v _ q36 q44 q37 :);
          have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q45 :); have q47 := (@Transfer.Prog.fits q35.stage ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) × ℝ) × Shot ρ.1.2.Ω) (fun ρ => Tape ρ.1.1.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (fun ρ => Tape.tap ρ.1.1.2 ρ.1.2 ρ.2.fn) (Transfer.Prog.push
          ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) (scans c) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx
          (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) c) a) f) (tapes c v) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q22 (q24.run (q32.run
          (q35.run i)))⟩, q36 i⟩, q25 (q32.run (q35.run i))⟩, q27 (q32.run (q35.run i))⟩, q33 (q35.run i)⟩) q43 q46 :); (Transfer.doneBase q35.stage _ q47 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q23 q24) q32))) q48 :) :); (Transfer.discharge _ _ (scans c) _ _ q31 q50 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24.stage Type ℝ) q51 :) :); (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType q21 _ _ _ _ (@Transfer.Prog.models_push q21 (PUnit.{1}) _ _ _ z.f _ q22
          (@Transfer.Prog.models_empty q21) q23)) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 2) Frame) q55 :)
        have q82 := fun (q1 : ShelfModel.Stage) => have q80 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q78 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V)
          (q6 : Rep q4.stage v q5) => have q76 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run (q7.run i))).C))) (q9 : Rep q7.stage c q8) => have q12 := (Transfer.Prog.models_push _
          (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) (contexts z) _ c _ q8 q12 q9 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q13 :); have q74 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q7.stage a q10) => have q73 := (fun
          (q15 : Reidx q7.stage) (q16 : (i : ShelfModel.Sample) → Shot (q8 (q15.run i)).Ω) (q17 : Rep q15.stage f q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run
          (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run (q15.run i))) q18
          (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q5 q6 q7) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) _ c _ (fun i => q8 (q15.run i)) q19 (Rep.reidx q9 q15) :);
          have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ (fun i => q10 (q15.run i)) q20 (Rep.reidx q11 q15) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) (scans c) _ f _ q16 q58 q17 :);
          have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q59 :); have q61 := (@Transfer.Prog.models_push q15.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes c v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) c) (tap f v a) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run
          (q15.run i)))⟩, q5 (q7.run (q15.run i))⟩, q8 (q15.run i)⟩) (fun i => Tape.tap (q8 (q15.run i)) (q10 (q15.run i)) (q16 i).fn) q20 q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ (fun i => q10
          (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q11 q15) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q62 (@Transfer.tr_std q15.stage ℝ 0) :);
          have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax a 0) _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (max a 0) _ (fun i => max (q10 (q15.run i)) 0) q20 q64 :);
          have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.step._proof_1 z c v (max a 0)) _ q65 :); have q67 := (@Transfer.Prog.models_push q15.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) × Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (tapes c v) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes c v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) c) (tap f v a)) (Reel.step c v (max a 0)) (fun i =>
          ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q15.run i)))⟩, q5 (q7.run (q15.run i))⟩, q8 (q15.run i)⟩, Tape.tap (q8 (q15.run i)) (q10 (q15.run i)) (q16 i).fn⟩) (fun i => Tape.step (q8 (q15.run i)) (max (q10 (q15.run i)) 0)) q61 q66 :);
          have q68 := (Transfer.Prog.tr_readProp _ (fun ρ => Tape.scene ρ.1.2 ≤ Tape.scene ρ.2) _ _ q67 :); have q71 := (fun (q69 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run (q15.run q69)))) (q5 (q7.run (q15.run q69))) (q8
          (q15.run q69)) (q10 (q15.run q69)) (q16 q69) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q68 q71) :) :); (Transfer.discharge _ _ (scans c) _ _ q14 q73 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q7.stage Type ℝ) q74 :) :); (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q76 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q78 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q80 :)
        exact Transfer.doneClose _ _ q82); clear c step_like f hc hf v a ha r s; intro capture v c a f); exact Tape.clamp_upper (Ctx.clamp_tap _ _ _ (le_max_right ..) (le_max_left ..))
  · (suffices q0 : ∀ (capture : Frame) {c : Ctx (W := Catalog.Slot (g := capture.g) (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C))} (f : Shot (c.Ω (α := Catalog.Sym
       (Catalog.tokens capture.C)))), Function.Injective f.fn → ∀ (v : Option capture.K.V) {a : ℝ}, LE.le (α := Test (Clock.ports capture.K v) (c.Ω (α := Catalog.Sym (Catalog.tokens capture.C)))) (Tape.scene (α := Catalog.Sym
       (Catalog.tokens capture.C)) (Tape.step (α := Catalog.Sym (Catalog.tokens capture.C)) c (max a (OfNat.ofNat (nat_lit 0))))) (Tape.scene (α := Catalog.Sym (Catalog.tokens capture.C)) (Tape.tap (α := Catalog.Sym
       (Catalog.tokens capture.C)) c a f.fn)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q70 := fun (q34 : ShelfModel.Stage) => have q68 := (fun (q35 : ShelfModel.Sample → Frame) (q36 : Rep q34 z.f q35) => have q66 := (fun (q37 : Reidx q34) (q38 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q35
          (q37.run i)).C))) (q39 : Rep q37.stage c q38) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q35 (q37.run i)) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q36 q37) :);
          have q43 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ q38 q42 q39 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q43 :); have q64 := (fun
          (q40 : ShelfModel.Sample → ℝ) (q41 : Rep q37.stage a q40) => have q63 := (fun (q45 : Reidx q37.stage) (q46 : (i : ShelfModel.Sample) → Shot (q38 (q45.run i)).Ω) (q47 : Rep q45.stage f q46) => have q61 := (fun
          (q48 : Reidx q45.stage) (q49 : (i : ShelfModel.Sample) → Option (q35 (q37.run (q45.run (q48.run i)))).K.V) (q50 : Rep q48.stage v q49) => have q51 := (Rep.reidx (Rep.reidx (Rep.reidx q36 q37) q45) q48 :);
          have q52 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q35 (q37.run (q45.run (q48.run i)))) (@Transfer.Prog.models_empty q48.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ =>
          Option ρ.2.K.V) (modes z) _ v _ q49 q52 q50 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) _ c _ (fun i => q38 (q45.run (q48.run i))) q53 (@Rep.reidx _ _ _ c _
          (@Rep.reidx _ _ _ c q38 q39 q45) q48) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ (fun i => q40 (q45.run (q48.run i))) q54 (Rep.reidx (Rep.reidx q41 q45) q48) :);
          have q56 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) (scans c) _ f _ (fun i => q46 (q48.run i)) q55 (Rep.reidx q47 q48) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
          (contexts z) _ c _ (fun i => q38 (q45.run (q48.run i))) q52 (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q38 q39 q45) q48) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ v _ q49 q57 q50 :);
          have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q58 :); have q60 := (@Transfer.Prog.fits q48.stage ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) × ℝ) × Shot ρ.1.2.Ω) (fun ρ => Tape ρ.1.1.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (fun ρ => Tape.tap ρ.1.1.2 ρ.1.2 ρ.2.fn) (Transfer.Prog.push
          ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) (scans c) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx
          (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) c) a) f) (tapes c v) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q35 (q37.run (q45.run
          (q48.run i)))⟩, q49 i⟩, q38 (q45.run (q48.run i))⟩, q40 (q45.run (q48.run i))⟩, q46 (q48.run i)⟩) q56 q59 :); (Transfer.doneBase q48.stage _ q60 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q36 q37) q45))) q61 :) :); (Transfer.discharge _ _ (scans c) _ _ q44 q63 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37.stage Type ℝ) q64 :) :); (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType q34 _ _ _ _ (@Transfer.Prog.models_push q34 (PUnit.{1}) _ _ _ z.f _ q35
          (@Transfer.Prog.models_empty q34) q36)) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 (Type 2) Frame) q68 :)
        have q88 := fun (q1 : ShelfModel.Stage) => have q86 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q84 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2
          (q4.run i)).C))) (q6 : Rep q4.stage c q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
          have q8 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q8 :); have q83 := (fun
          (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Shot (q5 (q10.run i)).Ω) (q12 : Rep q10.stage f q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i)))
          (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ (fun i => q5 (q10.run i)) q13
          (@Rep.reidx _ _ _ c q5 q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.2.Ω) (scans c) _ f _ q11 q14 q12 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => Function.Injective ρ.2.fn) _ _ q15 :);
          have q82 := (fun (q17 : Reidx q10.stage) (q18 : ∀ (i : ShelfModel.Sample), Function.Injective (q11 (q17.run i)).fn) => have q80 := (fun (q19 : Reidx q17.stage) (q20 : (i : ShelfModel.Sample) → Option (q2 (q4.run (q10.run (q17.run
          (q19.run i))))).K.V) (q21 : Rep q19.stage v q20) => have q24 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) q19 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
          (q4.run (q10.run (q17.run (q19.run i))))) (@Transfer.Prog.models_empty q19.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ q20 q25 q21 :); have q27 := (Transfer.Prog.models_push _
          (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) _ c _ (fun i => q5 (q10.run (q17.run (q19.run i)))) q26 (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q5 q6 q10) q17) q19) :); have q78 := (fun
          (q22 : ShelfModel.Sample → ℝ) (q23 : Rep q19.stage a q22) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ q22 (@Transfer.Prog.models_empty q19.stage) q23 :); have q29 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q28 (@Transfer.tr_std q19.stage ℝ 0) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax a 0) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) (fixed ℝ) _ (max a 0) _ (fun i => max (q22 i) 0) q27 q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.step._proof_1 z c v (max a 0)) _ q31 :); have q33 := (@Transfer.Prog.models_push q19.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes c v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V)
          (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) v) c) (Reel.step c v (max a 0)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q17.run (q19.run i))))⟩, q20 i⟩, q5 (q10.run (q17.run (q19.run i)))⟩) (fun i => Tape.step (q5 (q10.run (q17.run
          (q19.run i)))) (max (q22 i) 0)) q27 q32 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q70) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ (@Transfer.Prog.models_push _ _ _ _ _ a _ q22 q27 q23)
          (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q11 q12 q17) q19)) :); have q72 := (@Transfer.Prog.models_push q19.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Tape ρ.2
          (Clock.ports ρ.1.1.2.K ρ.1.2)) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (tapes c v) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ =>
          Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes c v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) c) (Reel.step c v (max a 0))) (tap f v a) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run
          (q10.run (q17.run (q19.run i))))⟩, q20 i⟩, q5 (q10.run (q17.run (q19.run i)))⟩, Tape.step (q5 (q10.run (q17.run (q19.run i)))) (max (q22 i) 0)⟩) (fun i => Tape.tap (q5 (q10.run (q17.run (q19.run i)))) (q22 i) (q11 (q17.run
          (q19.run i))).fn) q33 q71 :); have q73 := (Transfer.Prog.tr_readProp _ (fun ρ => Tape.scene ρ.1.2 ≤ Tape.scene ρ.2) _ _ q72 :); have q76 := (fun (q74 : ShelfModel.Sample) => @q0 _ _ _ (q18 (q19.run q74)) (q20 q74) (q22 q74) :);
          (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q73 q76) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19.stage Type ℝ) q78 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q4) q10) q17))) q80 :) :); (Transfer.dischargeProof _ _ _ hf _ q16 q82 :) :);
          (Transfer.discharge _ _ (scans c) _ _ q9 q83 :) :); (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
          (@Transfer.Prog.models_empty q1) q3)) q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q86 :)
        exact Transfer.doneClose _ _ q88); clear c step_like f hc hf v a ha r s; intro capture c f hf v a)
    rcases le_total a 0 with l|l
    · rw [max_eq_right l]; exact Tape.zero_le_tap ..
    · rw [max_eq_left l]
      refine (Tape.step_le ..).trans (Test.exact_le.mpr ?_)
      intro x y hxy; exact hf (hxy.eq (Tape.tap_read ..))

theorem cool (f : Scan c) (hc : c.Sound) (v)
    {a} (ha : z.G.Mod a) (l : 0 ≤ a) :
    (f.tap v a).fare ω ≤ z.G.res a * f.h ω := by
  rw [← zero_add (z.G.res a * _)]
  refine ((good _ hc v ha).record ω).stitch (hc.zero ω v)
    (f.scaled ω hc ha l) ?_
  (suffices q0 : ∀ (F : Frame) {c : Ctx (Catalog.Sym (Catalog.tokens F.C))} (v : Option F.K.V) {a : ℝ} (f : Shot c.Ω) (w : Oracle.World), Window F c w → (fun w => Db.fare (F.reader.table w) v (Tape.tap c a f.fn)) w ≤ (fun w => Db.fare
     (F.reader.table w) v (Tape.step c 0)) w + (fun w => Db.fare (F.reader.table w) none (Tape.tap c a f.fn)) w from (by
      set_option backward.isDefEq.respectTransparency false in
      let q9 := contexts z
      let q17 := fixed ℝ
      let q33 := tap f v a
      have q71 := fun (q35 : ShelfModel.Stage) => have q69 := (fun (q36 : ShelfModel.Sample → Frame) (q37 : Rep q35 z.f q36) => have q67 := (fun (q38 : Reidx q35) (q39 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q36
        (q38.run i)).C))) (q40 : Rep q38.stage c q39) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q36 (q38.run i)) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q37 q38) :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q9 _ c _ q39 q43 q40 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q44 :); have q65 := (fun
        (q41 : ShelfModel.Sample → ℝ) (q42 : Rep q38.stage a q41) => have q64 := (fun (q46 : Reidx q38.stage) (q47 : (i : ShelfModel.Sample) → Shot (q39 (q46.run i)).Ω) (q48 : Rep q46.stage f q47) => have q62 := (fun (q49 : Reidx q46.stage)
        (q50 : (i : ShelfModel.Sample) → Option (q36 (q38.run (q46.run (q49.run i)))).K.V) (q51 : Rep q49.stage v q50) => have q52 := (Rep.reidx (Rep.reidx (Rep.reidx q37 q38) q46) q49 :); have q53 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) (fixed Frame) _ z.f _ (fun i => q36 (q38.run (q46.run (q49.run i)))) (@Transfer.Prog.models_empty q49.stage) q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ q50 q53 q51 :);
        have q55 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q9 _ c _ (fun i => q39 (q46.run (q49.run i))) q54 (@Rep.reidx _ q9 _ c _ (@Rep.reidx _ q9 _ c q39 q40 q46) q49) :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q17 _ a _ (fun i => q41 (q46.run (q49.run i))) q55 (Rep.reidx (Rep.reidx q42 q46) q49) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) (scans c) _ f _
        (fun i => q47 (q49.run i)) q56 (Rep.reidx q48 q49) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q9 _ c _ (fun i => q39 (q46.run (q49.run i))) q53 (@Rep.reidx _ q9 _ c _
        (@Rep.reidx _ q9 _ c q39 q40 q46) q49) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ v _ q50 q58 q51 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2
        (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q59 :); have q61 := (@Transfer.Prog.fits q49.stage ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) × Shot ρ.1.2.Ω) (fun ρ =>
        Tape ρ.1.1.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (fun ρ => Tape.tap ρ.1.1.2 ρ.1.2 ρ.2.fn) (Transfer.Prog.push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ =>
        Shot ρ.1.2.Ω) (scans c) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) q17 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V)
        (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q9 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
        (fixed Frame) Transfer.Prog.empty z.f) v) c) a) f) (tapes c v) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q36 (q38.run (q46.run (q49.run i)))⟩, q50 i⟩, q39 (q46.run (q49.run i))⟩, q41 (q46.run (q49.run i))⟩, q47 (q49.run i)⟩) q57 q60 :);
        (Transfer.doneBase q49.stage _ q61 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _
        (Rep.reidx q37 q38) q46))) q62 :) :); (Transfer.discharge _ _ (scans c) _ _ q45 q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38.stage Type ℝ) q65 :) :); (Transfer.discharge _ _ q9 _ _
        (@Transfer.Prog.rep_readType q35 _ _ _ _ (@Transfer.Prog.models_push q35 (PUnit.{1}) _ _ _ z.f _ q36 (@Transfer.Prog.models_empty q35) q37)) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 (Type 2) Frame) q69 :)
      let q85 := Reel.reader (Reel.step c v 0)
      let q87 := cold z
      let q88 := Reel.reader (tap f q87 a)
      have q135 := fun (q99 : ShelfModel.Stage) => have q133 := (fun (q100 : ShelfModel.Sample → Frame) (q101 : Rep q99 z.f q100) => have q131 := (fun (q102 : Reidx q99) (q103 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens
        (q100 (q102.run i)).C))) (q104 : Rep q102.stage c q103) => have q107 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q100 (q102.run i)) (@Transfer.Prog.models_empty q102.stage)
        (Rep.reidx q101 q102) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q9 _ c _ q103 q107 q104 :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q108 :);
        have q129 := (fun (q105 : ShelfModel.Sample → ℝ) (q106 : Rep q102.stage a q105) => have q128 := (fun (q110 : Reidx q102.stage) (q111 : (i : ShelfModel.Sample) → Shot (q103 (q110.run i)).Ω) (q112 : Rep q110.stage f q111) =>
        have q126 := (fun (q113 : Reidx q110.stage) (q114 : (i : ShelfModel.Sample) → Option (q100 (q102.run (q110.run (q113.run i)))).K.V) (q115 : Rep q113.stage q87 q114) => have q116 := (Rep.reidx (Rep.reidx
        (Rep.reidx q101 q102) q110) q113 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q100 (q102.run (q110.run (q113.run i)))) (@Transfer.Prog.models_empty q113.stage) q116 :);
        have q118 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ q87 _ q114 q117 q115 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q9 _ c _ (fun i => q103
        (q110.run (q113.run i))) q118 (@Rep.reidx _ q9 _ c _ (@Rep.reidx _ q9 _ c q103 q104 q110) q113) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q17 _ a _ (fun i => q105 (q110.run (q113.run i))) q119 (Rep.reidx
        (Rep.reidx q106 q110) q113) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) (scans c) _ f _ (fun i => q111 (q113.run i)) q120 (Rep.reidx q112 q113) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Ctx
        (Catalog.Sym (Catalog.tokens ρ.2.C))) q9 _ c _ (fun i => q103 (q110.run (q113.run i))) q117 (@Rep.reidx _ q9 _ c _ (@Rep.reidx _ q9 _ c q103 q104 q110) q113) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V)
        (modes z) _ q87 _ q114 q122 q115 :); have q124 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q123 :); have q125 := (@Transfer.Prog.fits q113.stage
        ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) × Shot ρ.1.2.Ω) (fun ρ => Tape ρ.1.1.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (fun ρ =>
        Tape.tap ρ.1.1.2 ρ.1.2 ρ.2.fn) (Transfer.Prog.push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) (scans c) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) q17 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym
        (Catalog.tokens ρ.1.2.C))) q9 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q87) c) a) f) (tapes c q87)
        (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q100 (q102.run (q110.run (q113.run i)))⟩, q114 i⟩, q103 (q110.run (q113.run i))⟩, q105 (q110.run (q113.run i))⟩, q111 (q113.run i)⟩) q121 q124 :); (Transfer.doneBase q113.stage _ q125 :) :);
        (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q101 q102) q110))) q126 :) :);
        (Transfer.discharge _ _ (scans c) _ _ q109 q128 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q102.stage Type ℝ) q129 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType q99 _ _ _ _
        (@Transfer.Prog.models_push q99 (PUnit.{1}) _ _ _ z.f _ q100 (@Transfer.Prog.models_empty q99) q101)) q131 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q99 (Type 2) Frame) q133 :)
      have q166 := fun (q1 : ShelfModel.Stage) => have q164 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q162 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q160 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run i))).C))) (q8 : Rep q6.stage c q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Option ρ.2.K.V) _ _ q10 :); have q159 := (fun
        (q12 : Reidx q6.stage) (q13 : (i : ShelfModel.Sample) → Option (q2 (q4.run (q6.run (q12.run i)))).K.V) (q14 : Rep q12.stage v q13) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
        (q4.run (q6.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q12) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q9 _ c _
        (fun i => q7 (q12.run i)) q18 (@Rep.reidx _ q9 _ c q7 q8 q12) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q19 :); have q157 := (fun (q15 : ShelfModel.Sample → ℝ) (q16 : Rep q12.stage a q15) =>
        have q156 := (fun (q21 : Reidx q12.stage) (q22 : (i : ShelfModel.Sample) → Shot (q7 (q12.run (q21.run i))).Ω) (q23 : Rep q21.stage f q22) =>
        have q150 : (∀ (q24 : Obj.El Oracle.Worlds), ∀ (q25 : Reidx q21.stage), ∀ (q26 : ShelfModel.Sample → Oracle.World), (Rep q25.stage q24 q26) → @Transfer.Tr q25.stage (window c q24 → Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ)
          (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q17 (Transfer.Prog.push Unit (fun ρ => ℝ) q17 Transfer.Prog.empty (ieval (Reel.reader q33) q24)) (ieval q85 q24 + ieval q88 q24))) (fun
          (i : ShelfModel.Sample) => (@Window (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst ((_ : Unit) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.snd.C))) (@Sigma.fst ((ρ : (_ : Unit) × Frame) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.snd.C))) (fun ρ => Oracle.World) (⟨⟨⟨(), q2 (q4.run (q6.run (q12.run (q21.run (q25.run i)))))⟩, q7 (q12.run (q21.run (q25.run i)))⟩, q26 i⟩)))) (@Sigma.snd ((_ : Unit) × Frame) (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.snd.C))) (@Sigma.fst ((ρ : (_ : Unit) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.snd.C))) (fun ρ => Oracle.World) (⟨⟨⟨(), q2 (q4.run (q6.run (q12.run (q21.run (q25.run i)))))⟩, q7 (q12.run (q21.run
          (q25.run i)))⟩, q26 i⟩))) (@Sigma.snd ((ρ : (_ : Unit) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.snd.C))) (fun ρ => Oracle.World) (⟨⟨⟨(), q2 (q4.run (q6.run (q12.run (q21.run (q25.run i)))))⟩, q7 (q12.run (q21.run
          (q25.run i)))⟩, q26 i⟩))) → @LE.le ℝ _ (@Sigma.snd Unit (fun ρ => ℝ) (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), Db.fare ((q2 (q4.run (q6.run (q12.run (q21.run (q25.run i)))))).reader.table (q26 i)) (q13 (q21.run
          (q25.run i))) (Tape.tap (q7 (q12.run (q21.run (q25.run i)))) (q15 (q21.run (q25.run i))) (q22 (q25.run i)).fn)⟩, Db.fare ((q2 (q4.run (q6.run (q12.run (q21.run (q25.run i)))))).reader.table (q26 i)) (q13 (q21.run (q25.run i)))
          (Tape.step (q7 (q12.run (q21.run (q25.run i)))) 0) + Db.fare ((q2 (q4.run (q6.run (q12.run (q21.run (q25.run i)))))).reader.table (q26 i)) none (Tape.tap (q7 (q12.run (q21.run (q25.run i)))) (q15 (q21.run (q25.run i))) (q22
          (q25.run i)).fn)⟩))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), Db.fare ((q2 (q4.run (q6.run (q12.run (q21.run (q25.run i)))))).reader.table (q26 i)) (q13 (q21.run (q25.run i))) (Tape.tap (q7 (q12.run (q21.run (q25.run i))))
          (q15 (q21.run (q25.run i))) (q22 (q25.run i)).fn)⟩, Db.fare ((q2 (q4.run (q6.run (q12.run (q21.run (q25.run i)))))).reader.table (q26 i)) (q13 (q21.run (q25.run i))) (Tape.step (q7 (q12.run (q21.run (q25.run i)))) 0) + Db.fare
          ((q2 (q4.run (q6.run (q12.run (q21.run (q25.run i)))))).reader.table (q26 i)) none (Tape.tap (q7 (q12.run (q21.run (q25.run i)))) (q15 (q21.run (q25.run i))) (q22 (q25.run i)).fn)⟩)))) := (fun (q24 : Obj.El Oracle.Worlds)
        (q25 : Reidx q21.stage) (q26 : ShelfModel.Sample → Oracle.World) (q27 : Rep q25.stage q24 q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q12.run (q21.run
        (q25.run i)))))) (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q12) q21) q25) :); have q29 := (Rep.reidx (@Rep.reidx _ q9 _ c _
        (@Rep.reidx _ q9 _ c q7 q8 q12) q21) q25 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q9 _ c _ (fun i => q7 (q12.run (q21.run (q25.run i)))) q28 q29 :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ q24 _ q26 q30 q27 :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => Window ρ.1.1.2 ρ.1.2 ρ.2) _ _ q31 :);
        have q34 := (@ieval._proof_1 Oracle.Worlds q17 (Reel.reader q33) q24 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q13 (q21.run (q25.run i))) q28 (@Rep.reidx _ _ _ v _
        (@Rep.reidx _ _ _ v q13 q14 q21) q25) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q9 _ c _ (fun i => q7 (q12.run (q21.run (q25.run i)))) q72 q29 :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q17 _ a _ (fun i => q15 (q21.run (q25.run i))) q73 (Rep.reidx (Rep.reidx q16 q21) q25) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) (scans c) _ f _
        (fun i => q22 (q25.run i)) q74 (@Rep.reidx _ _ _ f q22 q23 q25) :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q71) _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V)
        (modes z) _ v _ (fun i => q13 (q21.run (q25.run i))) q30 (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q13 q14 q21) q25) :); have q78 := (@Transfer.Prog.models_push q25.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
        (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes c v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V)
        (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) c) v) q33 (fun i =>
        ⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q21.run (q25.run i)))))⟩, q7 (q12.run (q21.run (q25.run i)))⟩, q13 (q21.run (q25.run i))⟩) (fun i => Tape.tap (q7 (q12.run (q21.run (q25.run i)))) (q15 (q21.run (q25.run i))) (q22
        (q25.run i)).fn) q77 q76 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z c v q33) _ q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i =>
        Oracle.World) (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std q25.stage Type Oracle.World) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q17 _ (fun i => ℝ) q80
        (@Transfer.tr_std q25.stage Type ℝ) :); have q82 := (@Transfer.Prog.models_push q25.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds q17) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q17) (Reel.reader q33) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((q2
        (q4.run (q6.run (q12.run (q21.run (q25.run i)))))).reader.table w) (q13 (q21.run (q25.run i))) (Tape.tap (q7 (q12.run (q21.run (q25.run i)))) (q15 (q21.run (q25.run i))) (q22 (q25.run i)).fn)) q81 q79 :);
        have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q24 _ q26 q82 q27 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q17 _ (ieval (Reel.reader q33) q24) _ (fun i => Db.fare ((q2 (q4.run (q6.run
        (q12.run (q21.run (q25.run i)))))).reader.table (q26 i)) (q13 (q21.run (q25.run i))) (Tape.tap (q7 (q12.run (q21.run (q25.run i)))) (q15 (q21.run (q25.run i))) (q22 (q25.run i)).fn)) (@Transfer.Prog.models_empty q25.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q34 _ q83) :); let q86 := (ieval q85 q24 :); let q89 := (ieval q88 q24 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.step._proof_1 z c v 0) _
        (@Transfer.Prog.models_push _ _ _ q17 _ _ _ _ q73 (@Transfer.tr_std _ ℝ _)) :); have q91 := (@Transfer.Prog.models_push q25.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V)
        (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes c v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) c) v) (Reel.step c v 0) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run
        (q6.run (q12.run (q21.run (q25.run i)))))⟩, q7 (q12.run (q21.run (q25.run i)))⟩, q13 (q21.run (q25.run i))⟩) (fun i => Tape.step (q7 (q12.run (q21.run (q25.run i)))) 0) q77 q90 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Reel.reader._proof_1 z c v (Reel.step c v 0)) _ q91 :); have q93 := (@Transfer.Prog.models_push q25.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds q17) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q17) q85 (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩)
        (fun i w => Db.fare ((q2 (q4.run (q6.run (q12.run (q21.run (q25.run i)))))).reader.table w) (q13 (q21.run (q25.run i))) (Tape.step (q7 (q12.run (q21.run (q25.run i)))) 0)) q81 q92 :); have q94 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) Oracle.Worlds _ q24 _ q26 q93 q27 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds q17 q85 q24) _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q17 _ q86 _ (fun i =>
        Db.fare ((q2 (q4.run (q6.run (q12.run (q21.run (q25.run i)))))).reader.table (q26 i)) (q13 (q21.run (q25.run i))) (Tape.step (q7 (q12.run (q21.run (q25.run i)))) 0)) (@Transfer.Prog.models_empty q25.stage) q95 :);
        have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (cold._proof_1 z) _ q28 :); have q98 := (@Transfer.Prog.models_push q25.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V)
        (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) c) q87 (fun i => ⟨⟨PUnit.unit, q2
        (q4.run (q6.run (q12.run (q21.run (q25.run i)))))⟩, q7 (q12.run (q21.run (q25.run i)))⟩) (fun i => none) q30 q97 :); have q136 := (@Transfer.Prog.models_push q25.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q87 (fun i => ⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q21.run (q25.run i)))))⟩) (fun i => none) q28 q97 :);
        have q137 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q9 _ c _ (fun i => q7 (q12.run (q21.run (q25.run i)))) q136 q29 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q17 _ a _
        (fun i => q15 (q21.run (q25.run i))) q137 (Rep.reidx (Rep.reidx q16 q21) q25) :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) (scans c) _ f _ (fun i => q22 (q25.run i)) q138 (Rep.reidx q23 q25) :);
        have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q135) _ q139 :); have q141 := (@Transfer.Prog.models_push q25.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
        (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes c q87) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V)
        (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) c) q87) (tap f q87 a) (fun i =>
        ⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q21.run (q25.run i)))))⟩, q7 (q12.run (q21.run (q25.run i)))⟩, none⟩) (fun i => Tape.tap (q7 (q12.run (q21.run (q25.run i)))) (q15 (q21.run (q25.run i))) (q22 (q25.run i)).fn) q98 q140 :);
        have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z c q87 (tap f q87 a)) _ q141 :); have q143 := (@Transfer.Prog.models_push q25.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
        (Arr Oracle.Worlds q17) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q17) q88
        (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((q2 (q4.run (q6.run (q12.run (q21.run (q25.run i)))))).reader.table w) none (Tape.tap (q7 (q12.run (q21.run (q25.run i)))) (q15 (q21.run (q25.run i))) (q22
        (q25.run i)).fn)) q81 q142 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q24 _ q26 q143 q27 :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds q17 q88 q24) _ q144 :);
        have q146 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q17 _ q89 _ (fun i => Db.fare ((q2 (q4.run (q6.run (q12.run (q21.run (q25.run i)))))).reader.table (q26 i)) none (Tape.tap (q7 (q12.run (q21.run (q25.run i)))) (q15 (q21.run
        (q25.run i))) (q22 (q25.run i)).fn)) q96 q145 :); have q147 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q86 q89) _ q146 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q17 _ (q86 + q89) _
        (fun i => Db.fare ((q2 (q4.run (q6.run (q12.run (q21.run (q25.run i)))))).reader.table (q26 i)) (q13 (q21.run (q25.run i))) (Tape.step (q7 (q12.run (q21.run (q25.run i)))) 0) + Db.fare ((q2 (q4.run (q6.run (q12.run (q21.run
        (q25.run i)))))).reader.table (q26 i)) none (Tape.tap (q7 (q12.run (q21.run (q25.run i)))) (q15 (q21.run (q25.run i))) (q22 (q25.run i)).fn)) q84 q147 :); have q149 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q148 :);
        (Transfer.tr_arrow (window c q24) _ _ _ q32 q149 :) :); have q151 := (@Transfer.tr_all q21.stage Oracle.Worlds (fun i => Oracle.World) (fun w => window c w → ieval (Reel.reader q33) w ≤ ieval q85 w + ieval q88 w) (fun i w => Window
        (q2 (q4.run (q6.run (q12.run (q21.run i))))) (q7 (q12.run (q21.run i))) w → Db.fare ((q2 (q4.run (q6.run (q12.run (q21.run i))))).reader.table w) (q13 (q21.run i)) (Tape.tap (q7 (q12.run (q21.run i))) (q15 (q21.run i))
        (q22 i).fn) ≤ Db.fare ((q2 (q4.run (q6.run (q12.run (q21.run i))))).reader.table w) (q13 (q21.run i)) (Tape.step (q7 (q12.run (q21.run i))) 0) + Db.fare ((q2 (q4.run (q6.run (q12.run (q21.run i))))).reader.table w) none (Tape.tap
        (q7 (q12.run (q21.run i))) (q15 (q21.run i)) (q22 i).fn)) (@Transfer.tr_std q21.stage Type Oracle.World) q150 :); have q154 := (fun (q152 : ShelfModel.Sample) => @q0 (q2 (q4.run (q6.run (q12.run (q21.run q152))))) (q7 (q12.run
        (q21.run q152))) (q13 (q21.run q152)) (q15 (q21.run q152)) (q22 q152) :); (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q151 q154) :) :); (Transfer.discharge _ _ (scans c) _ _ q20 q156 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q12.stage Type ℝ) q157 :) :); (Transfer.discharge _ _ (modes z) _ _ q11 q159 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q160 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q162 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q164 :)
      exact Transfer.doneClose _ _ q166); clear c cool f hc v a ha l; intro F c v a f)
  exact fun w hw => hw.db.merge (Tape.tap_stitch ..)

/-- On nonnegative depths, says that cold minus hot price is monotone in depth.
Stitch hot with cold at difference depth. -/
theorem gap (f : Scan c) (hc : c.Sound) (v) {a b}
    (ha : z.G.Mod a) (hb : z.G.Mod b) (l : a ≤ b) :
    z.G.res a * f.h ω - (f.tap v a).fare ω ≤
      z.G.res b * f.h ω - (f.tap v b).fare ω := by
  have t := ((good f hc v hb).record ω).stitch ((good f hc v ha).record ω)
    (f.scaled ω hc (hb.sub ha) (sub_nonneg.mpr l)) (by
      (suffices q0 : ∀ (F : Frame) {c : Ctx (Catalog.Sym (Catalog.tokens F.C))} (v : Option F.K.V) {b : ℝ} (f : Shot c.Ω) {a : ℝ} (w : Oracle.World), Window F c w → (fun w => Db.fare (F.reader.table w) v (Tape.tap c b f.fn)) w ≤ (fun w =>
         Db.fare (F.reader.table w) v (Tape.tap c a f.fn)) w + (fun w => Db.fare (F.reader.table w) none (Tape.tap c (b - a) f.fn)) w from (by
          set_option backward.isDefEq.respectTransparency false in
          let q9 := contexts z
          let q15 := modes z
          let q18 := fixed ℝ
          let q25 := scans c
          let q37 := tap f v b
          have q75 := fun (q39 : ShelfModel.Stage) => have q73 := (fun (q40 : ShelfModel.Sample → Frame) (q41 : Rep q39 z.f q40) => have q71 := (fun (q42 : Reidx q39) (q43 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q40
            (q42.run i)).C))) (q44 : Rep q42.stage c q43) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q40 (q42.run i)) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx q41 q42) :);
            have q48 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q9 _ c _ q43 q47 q44 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q48 :); have q69 := (fun
            (q45 : ShelfModel.Sample → ℝ) (q46 : Rep q42.stage b q45) => have q68 := (fun (q50 : Reidx q42.stage) (q51 : (i : ShelfModel.Sample) → Shot (q43 (q50.run i)).Ω) (q52 : Rep q50.stage f q51) => have q66 := (fun
            (q53 : Reidx q50.stage) (q54 : (i : ShelfModel.Sample) → Option (q40 (q42.run (q50.run (q53.run i)))).K.V) (q55 : Rep q53.stage v q54) => have q56 := (Rep.reidx (Rep.reidx (Rep.reidx q41 q42) q50) q53 :);
            have q57 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q40 (q42.run (q50.run (q53.run i)))) (@Transfer.Prog.models_empty q53.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ =>
            Option ρ.2.K.V) q15 _ v _ q54 q57 q55 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q9 _ c _ (fun i => q43 (q50.run (q53.run i))) q58 (@Rep.reidx _ q9 _ c _
            (@Rep.reidx _ q9 _ c q43 q44 q50) q53) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ b _ (fun i => q45 (q50.run (q53.run i))) q59 (Rep.reidx (Rep.reidx q46 q50) q53) :); have q61 := (Transfer.Prog.models_push _
            (fun ρ => Shot ρ.1.2.Ω) q25 _ f _ (fun i => q51 (q53.run i)) q60 (Rep.reidx q52 q53) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q9 _ c _ (fun i => q43 (q50.run
            (q53.run i))) q57 (@Rep.reidx _ q9 _ c _ (@Rep.reidx _ q9 _ c q43 q44 q50) q53) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q15 _ v _ q54 q62 q55 :); have q64 := (Transfer.Prog.rep_readType _
            (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q63 :); have q65 := (@Transfer.Prog.fits q53.stage ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
            (Catalog.tokens ρ.1.2.C))) × ℝ) × Shot ρ.1.2.Ω) (fun ρ => Tape ρ.1.1.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (fun ρ => Tape.tap ρ.1.1.2 ρ.1.2 ρ.2.fn) (Transfer.Prog.push
            ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) q25 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx
            (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) q18 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q9 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
            (fun ρ => Option ρ.2.K.V) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) c) b) f) (tapes c v) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q40 (q42.run (q50.run (q53.run i)))⟩, q54 i⟩, q43 (q50.run
            (q53.run i))⟩, q45 (q50.run (q53.run i))⟩, q51 (q53.run i)⟩) q61 q64 :); (Transfer.doneBase q53.stage _ q65 :) :); (Transfer.discharge _ _ q15 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q41 q42) q50))) q66 :) :); (Transfer.discharge _ _ q25 _ _ q49 q68 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q42.stage Type ℝ) q69 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType q39 _ _ _ _ (@Transfer.Prog.models_push q39 (PUnit.{1}) _ _ _ z.f _ q40
            (@Transfer.Prog.models_empty q39) q41)) q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 (Type 2) Frame) q73 :)
          let q89 := tap f v a
          let q91 := tap f (cold z) (b - a)
          let q92 := Reel.reader q91
          have q131 := fun (q95 : ShelfModel.Stage) => have q129 := (fun (q96 : ShelfModel.Sample → Frame) (q97 : Rep q95 z.f q96) => have q127 := (fun (q98 : Reidx q95) (q99 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q96
            (q98.run i)).C))) (q100 : Rep q98.stage c q99) => have q103 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q96 (q98.run i)) (@Transfer.Prog.models_empty q98.stage) (Rep.reidx q97 q98) :);
            have q104 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q9 _ c _ q99 q103 q100 :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q104 :); have q125 := (fun
            (q101 : ShelfModel.Sample → ℝ) (q102 : Rep q98.stage a q101) => have q124 := (fun (q106 : Reidx q98.stage) (q107 : (i : ShelfModel.Sample) → Shot (q99 (q106.run i)).Ω) (q108 : Rep q106.stage f q107) => have q122 := (fun
            (q109 : Reidx q106.stage) (q110 : (i : ShelfModel.Sample) → Option (q96 (q98.run (q106.run (q109.run i)))).K.V) (q111 : Rep q109.stage v q110) => have q112 := (Rep.reidx (Rep.reidx (Rep.reidx q97 q98) q106) q109 :);
            have q113 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q96 (q98.run (q106.run (q109.run i)))) (@Transfer.Prog.models_empty q109.stage) q112 :); have q114 := (Transfer.Prog.models_push _
            (fun ρ => Option ρ.2.K.V) q15 _ v _ q110 q113 q111 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q9 _ c _ (fun i => q99 (q106.run (q109.run i))) q114 (@Rep.reidx _ q9 _ c _
            (@Rep.reidx _ q9 _ c q99 q100 q106) q109) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ a _ (fun i => q101 (q106.run (q109.run i))) q115 (Rep.reidx (Rep.reidx q102 q106) q109) :);
            have q117 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) q25 _ f _ (fun i => q107 (q109.run i)) q116 (Rep.reidx q108 q109) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
            (Catalog.tokens ρ.2.C))) q9 _ c _ (fun i => q99 (q106.run (q109.run i))) q113 (@Rep.reidx _ q9 _ c _ (@Rep.reidx _ q9 _ c q99 q100 q106) q109) :); have q119 := (Transfer.Prog.models_push _ (fun ρ =>
            Option ρ.1.2.K.V) q15 _ v _ q110 q118 q111 :); have q120 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q119 :); have q121 := (@Transfer.Prog.fits q109.stage
            ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) × Shot ρ.1.2.Ω) (fun ρ => Tape ρ.1.1.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (fun ρ =>
            Tape.tap ρ.1.1.2 ρ.1.2 ρ.2.fn) (Transfer.Prog.push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) q25 (Transfer.Prog.push
            ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) q18 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym
            (Catalog.tokens ρ.1.2.C))) q9 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) c) a) f) (tapes c v) (fun i =>
            ⟨⟨⟨⟨⟨PUnit.unit, q96 (q98.run (q106.run (q109.run i)))⟩, q110 i⟩, q99 (q106.run (q109.run i))⟩, q101 (q106.run (q109.run i))⟩, q107 (q109.run i)⟩) q117 q120 :); (Transfer.doneBase q109.stage _ q121 :) :);
            (Transfer.discharge _ _ q15 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q97 q98) q106))) q122 :) :);
            (Transfer.discharge _ _ q25 _ _ q105 q124 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q98.stage Type ℝ) q125 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType q95 _ _ _ _
            (@Transfer.Prog.models_push q95 (PUnit.{1}) _ _ _ z.f _ q96 (@Transfer.Prog.models_empty q95) q97)) q127 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q95 (Type 2) Frame) q129 :)
          have q176 := fun (q140 : ShelfModel.Stage) => have q174 := (fun (q141 : ShelfModel.Sample → Frame) (q142 : Rep q140 z.f q141) => have q172 := (fun (q143 : Reidx q140) (q144 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym
            (Catalog.tokens (q141 (q143.run i)).C))) (q145 : Rep q143.stage c q144) => have q148 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q141 (q143.run i)) (@Transfer.Prog.models_empty q143.stage)
            (Rep.reidx q142 q143) :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q9 _ c _ q144 q148 q145 :); have q150 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q149 :);
            have q170 := (fun (q146 : ShelfModel.Sample → ℝ) (q147 : Rep q143.stage (b - a) q146) => have q169 := (fun (q151 : Reidx q143.stage) (q152 : (i : ShelfModel.Sample) → Shot (q144 (q151.run i)).Ω) (q153 : Rep q151.stage f q152) =>
            have q167 := (fun (q154 : Reidx q151.stage) (q155 : (i : ShelfModel.Sample) → Option (q141 (q143.run (q151.run (q154.run i)))).K.V) (q156 : Rep q154.stage (cold z) q155) => have q157 := (Rep.reidx (Rep.reidx
            (Rep.reidx q142 q143) q151) q154 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q141 (q143.run (q151.run (q154.run i)))) (@Transfer.Prog.models_empty q154.stage) q157 :);
            have q159 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q15 _ (cold z) _ q155 q158 q156 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q9 _ c _ (fun i => q144
            (q151.run (q154.run i))) q159 (@Rep.reidx _ q9 _ c _ (@Rep.reidx _ q9 _ c q144 q145 q151) q154) :); have q161 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ (b - a) _ (fun i => q146 (q151.run (q154.run i))) q160 (Rep.reidx
            (Rep.reidx q147 q151) q154) :); have q162 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) q25 _ f _ (fun i => q152 (q154.run i)) q161 (Rep.reidx q153 q154) :); have q163 := (Transfer.Prog.models_push _ (fun ρ => Ctx
            (Catalog.Sym (Catalog.tokens ρ.2.C))) q9 _ c _ (fun i => q144 (q151.run (q154.run i))) q158 (@Rep.reidx _ q9 _ c _ (@Rep.reidx _ q9 _ c q144 q145 q151) q154) :); have q164 := (Transfer.Prog.models_push _ (fun ρ =>
            Option ρ.1.2.K.V) q15 _ (cold z) _ q155 q163 q156 :); have q165 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q164 :); have q166 := (@Transfer.Prog.fits q154.stage
            ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) × Shot ρ.1.2.Ω) (fun ρ => Tape ρ.1.1.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (fun ρ =>
            Tape.tap ρ.1.1.2 ρ.1.2 ρ.2.fn) (Transfer.Prog.push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) q25 (Transfer.Prog.push
            ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) q18 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym
            (Catalog.tokens ρ.1.2.C))) q9 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (cold z)) c) (b - a)) f) (tapes c
            (cold z)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q141 (q143.run (q151.run (q154.run i)))⟩, q155 i⟩, q144 (q151.run (q154.run i))⟩, q146 (q151.run (q154.run i))⟩, q152 (q154.run i)⟩) q162 q165 :); (Transfer.doneBase q154.stage _ q166 :) :);
            (Transfer.discharge _ _ q15 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q142 q143) q151))) q167 :) :);
            (Transfer.discharge _ _ q25 _ _ q150 q169 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q143.stage Type ℝ) q170 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType q140 _ _ _ _
            (@Transfer.Prog.models_push q140 (PUnit.{1}) _ _ _ z.f _ q141 (@Transfer.Prog.models_empty q140) q142)) q172 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q140 (Type 2) Frame) q174 :)
          have q210 := fun (q1 : ShelfModel.Stage) => have q208 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q206 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
            have q204 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run i))).C))) (q8 : Rep q6.stage c q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame)
            (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Option ρ.2.K.V) _ _ q10 :);
            have q203 := (fun (q12 : Reidx q6.stage) (q13 : (i : ShelfModel.Sample) → Option (q2 (q4.run (q6.run (q12.run i)))).K.V) (q14 : Rep q12.stage v q13) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame)
            (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q12) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
            (Catalog.tokens ρ.2.C))) q9 _ c _ (fun i => q7 (q12.run i)) q19 (@Rep.reidx _ q9 _ c q7 q8 q12) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q20 :); have q201 := (fun (q16 : ShelfModel.Sample → ℝ)
            (q17 : Rep q12.stage b q16) => have q200 := (fun (q22 : Reidx q12.stage) (q23 : (i : ShelfModel.Sample) → Shot (q7 (q12.run (q22.run i))).Ω) (q24 : Rep q22.stage f q23) => have q198 := (fun (q26 : ShelfModel.Sample → ℝ)
            (q27 : Rep q22.stage a q26) => have q192 : (∀ (q28 : Obj.El Oracle.Worlds), ∀ (q29 : Reidx q22.stage), ∀ (q30 : ShelfModel.Sample → Oracle.World), (Rep q29.stage q28 q30) → @Transfer.Tr q29.stage
                                             (window c q28 → Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q18 (Transfer.Prog.push Unit (fun ρ =>
                                             ℝ) q18 Transfer.Prog.empty (ieval (Reel.reader q37) q28)) (ieval (Reel.reader q89) q28 + ieval q92 q28))) (fun (i : ShelfModel.Sample) => (@Window (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst
                                             ((_ : Unit) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.snd.C))) (@Sigma.fst ((ρ : (_ : Unit) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.snd.C))) (fun ρ => Oracle.World) (⟨⟨⟨(), q2
                                             (q4.run (q6.run (q12.run (q22.run (q29.run i)))))⟩, q7 (q12.run (q22.run (q29.run i)))⟩, q30 i⟩)))) (@Sigma.snd ((_ : Unit) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.snd.C)))
                                             (@Sigma.fst ((ρ : (_ : Unit) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.snd.C))) (fun ρ => Oracle.World) (⟨⟨⟨(), q2 (q4.run (q6.run (q12.run (q22.run (q29.run i)))))⟩, q7 (q12.run (q22.run
                                             (q29.run i)))⟩, q30 i⟩))) (@Sigma.snd ((ρ : (_ : Unit) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.snd.C))) (fun ρ => Oracle.World) (⟨⟨⟨(), q2 (q4.run (q6.run (q12.run (q22.run
                                             (q29.run i)))))⟩, q7 (q12.run (q22.run (q29.run i)))⟩, q30 i⟩))) → @LE.le ℝ _ (@Sigma.snd Unit (fun ρ => ℝ) (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), Db.fare ((q2 (q4.run (q6.run (q12.run
                                             (q22.run (q29.run i)))))).reader.table (q30 i)) (q13 (q22.run (q29.run i))) (Tape.tap (q7 (q12.run (q22.run (q29.run i)))) (q16 (q22.run (q29.run i))) (q23 (q29.run i)).fn)⟩, Db.fare ((q2 (q4.run
                                             (q6.run (q12.run (q22.run (q29.run i)))))).reader.table (q30 i)) (q13 (q22.run (q29.run i))) (Tape.tap (q7 (q12.run (q22.run (q29.run i)))) (q26 (q29.run i)) (q23 (q29.run i)).fn) + Db.fare ((q2
                                             (q4.run (q6.run (q12.run (q22.run (q29.run i)))))).reader.table (q30 i)) none (Tape.tap (q7 (q12.run (q22.run (q29.run i)))) (q16 (q22.run (q29.run i)) - q26 (q29.run i)) (q23
                                             (q29.run i)).fn)⟩))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), Db.fare ((q2 (q4.run (q6.run (q12.run (q22.run (q29.run i)))))).reader.table (q30 i)) (q13 (q22.run (q29.run i))) (Tape.tap
                                             (q7 (q12.run (q22.run (q29.run i)))) (q16 (q22.run (q29.run i))) (q23 (q29.run i)).fn)⟩, Db.fare ((q2 (q4.run (q6.run (q12.run (q22.run (q29.run i)))))).reader.table (q30 i)) (q13 (q22.run
                                             (q29.run i))) (Tape.tap (q7 (q12.run (q22.run (q29.run i)))) (q26 (q29.run i)) (q23 (q29.run i)).fn) + Db.fare ((q2 (q4.run (q6.run (q12.run (q22.run (q29.run i)))))).reader.table (q30 i)) none
                                             (Tape.tap (q7 (q12.run (q22.run (q29.run i)))) (q16 (q22.run (q29.run i)) - q26 (q29.run i)) (q23 (q29.run i)).fn)⟩)))) := (fun (q28 : Obj.El Oracle.Worlds) (q29 : Reidx q22.stage)
            (q30 : ShelfModel.Sample → Oracle.World) (q31 : Rep q29.stage q28 q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q12.run (q22.run (q29.run i))))))
            (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q12) q22) q29) :); have q33 := (Rep.reidx (@Rep.reidx _ q9 _ c _
            (@Rep.reidx _ q9 _ c q7 q8 q12) q22) q29 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q9 _ c _ (fun i => q7 (q12.run (q22.run (q29.run i)))) q32 q33 :);
            have q35 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ q28 _ q30 q34 q31 :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => Window ρ.1.1.2 ρ.1.2 ρ.2) _ _ q35 :);
            have q38 := (@ieval._proof_1 Oracle.Worlds q18 (Reel.reader q37) q28 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q15 _ v _ (fun i => q13 (q22.run (q29.run i))) q32 (@Rep.reidx _ q15 _ v _
            (@Rep.reidx _ q15 _ v q13 q14 q22) q29) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q9 _ c _ (fun i => q7 (q12.run (q22.run (q29.run i)))) q76 q33 :);
            have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ b _ (fun i => q16 (q22.run (q29.run i))) q77 (Rep.reidx (Rep.reidx q17 q22) q29) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) q25 _ f _
            (fun i => q23 (q29.run i)) q78 (@Rep.reidx _ q25 _ f q23 q24 q29) :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q75) _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ =>
            Option ρ.1.2.K.V) q15 _ v _ (fun i => q13 (q22.run (q29.run i))) q34 (@Rep.reidx _ q15 _ v _ (@Rep.reidx _ q15 _ v q13 q14 q22) q29) :); have q82 := (@Transfer.Prog.models_push q29.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx
            (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes c v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ =>
            Option ρ.1.2.K.V) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) c) v) q37 (fun i =>
            ⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q22.run (q29.run i)))))⟩, q7 (q12.run (q22.run (q29.run i)))⟩, q13 (q22.run (q29.run i))⟩) (fun i => Tape.tap (q7 (q12.run (q22.run (q29.run i)))) (q16 (q22.run (q29.run i))) (q23
            (q29.run i)).fn) q81 q80 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z c v q37) _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _
            (fun i => Oracle.World) (@Transfer.Prog.models_empty q29.stage) (@Transfer.tr_std q29.stage Type Oracle.World) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q18 _ (fun i => ℝ) q84
            (@Transfer.tr_std q29.stage Type ℝ) :); have q86 := (@Transfer.Prog.models_push q29.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds q18) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
            (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q18) (Reel.reader q37) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w =>
            Db.fare ((q2 (q4.run (q6.run (q12.run (q22.run (q29.run i)))))).reader.table w) (q13 (q22.run (q29.run i))) (Tape.tap (q7 (q12.run (q22.run (q29.run i)))) (q16 (q22.run (q29.run i))) (q23 (q29.run i)).fn)) q85 q83 :);
            have q87 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q28 _ q30 q86 q31 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ (ieval (Reel.reader q37) q28) _ (fun i => Db.fare ((q2 (q4.run (q6.run
            (q12.run (q22.run (q29.run i)))))).reader.table (q30 i)) (q13 (q22.run (q29.run i))) (Tape.tap (q7 (q12.run (q22.run (q29.run i)))) (q16 (q22.run (q29.run i))) (q23 (q29.run i)).fn)) (@Transfer.Prog.models_empty q29.stage)
            (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q87) :); let q90 := (ieval (Reel.reader q89) q28 :); let q93 := (ieval q92 q28 :); have q94 := (@ieval._proof_1 Oracle.Worlds q18 (Reel.reader q89) q28 :);
            have q132 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q131) _ (@Transfer.Prog.models_push _ _ _ q25 _ f _ _ (@Transfer.Prog.models_push _ _ _ q18 _ a _ _ q77 (@Rep.reidx _ q18 _ a q26 q27 q29))
            (@Rep.reidx _ q25 _ f q23 q24 q29)) :); have q133 := (@Transfer.Prog.models_push q29.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2
            (Clock.ports ρ.1.1.2.K ρ.2)) (tapes c v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx
            (Catalog.Sym (Catalog.tokens ρ.2.C))) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) c) v) q89 (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q22.run (q29.run i)))))⟩, q7 (q12.run
            (q22.run (q29.run i)))⟩, q13 (q22.run (q29.run i))⟩) (fun i => Tape.tap (q7 (q12.run (q22.run (q29.run i)))) (q26 (q29.run i)) (q23 (q29.run i)).fn) q81 q132 :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _
            (@Reel.reader._proof_1 z c v q89) _ q133 :); have q135 := (@Transfer.Prog.models_push q29.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds q18) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
            (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q18) (Reel.reader q89) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w =>
            Db.fare ((q2 (q4.run (q6.run (q12.run (q22.run (q29.run i)))))).reader.table w) (q13 (q22.run (q29.run i))) (Tape.tap (q7 (q12.run (q22.run (q29.run i)))) (q26 (q29.run i)) (q23 (q29.run i)).fn)) q85 q134 :);
            have q136 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q28 _ q30 q135 q31 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ q90 _ (fun i => Db.fare ((q2 (q4.run (q6.run (q12.run (q22.run
            (q29.run i)))))).reader.table (q30 i)) (q13 (q22.run (q29.run i))) (Tape.tap (q7 (q12.run (q22.run (q29.run i)))) (q26 (q29.run i)) (q23 (q29.run i)).fn)) (@Transfer.Prog.models_empty q29.stage)
            (Transfer.Prog.rep_read _ _ _ _ _ q94 _ q136) :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (cold._proof_1 z) _ q32 :); have q139 := (@Transfer.Prog.models_push q29.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
            (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
            (fixed Frame) Transfer.Prog.empty z.f) c) (cold z) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q22.run (q29.run i)))))⟩, q7 (q12.run (q22.run (q29.run i)))⟩) (fun i => none) q34 q138 :);
            have q177 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub b a) _ (@Transfer.Prog.models_push _ _ _ q18 _ a _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q18 _ b _ _
            (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx q17 q22) q29)) (@Rep.reidx _ q18 _ a q26 q27 q29)) :); have q178 := (@Transfer.Prog.models_push q29.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q15
            (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (cold z) (fun i => ⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q22.run (q29.run i)))))⟩) (fun i => none) q32 q138 :);
            have q179 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q9 _ c _ (fun i => q7 (q12.run (q22.run (q29.run i)))) q178 q33 :); have q180 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _
            (b - a) _ (fun i => q16 (q22.run (q29.run i)) - q26 (q29.run i)) q179 q177 :); have q181 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) q25 _ f _ (fun i => q23 (q29.run i)) q180 (@Rep.reidx _ q25 _ f q23 q24 q29) :);
            have q182 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q176) _ q181 :); have q183 := (@Transfer.Prog.models_push q29.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
            (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes c (cold z)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ =>
            Option ρ.1.2.K.V) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) c) (cold z)) q91
            (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q22.run (q29.run i)))))⟩, q7 (q12.run (q22.run (q29.run i)))⟩, none⟩) (fun i => Tape.tap (q7 (q12.run (q22.run (q29.run i)))) (q16 (q22.run (q29.run i)) - q26 (q29.run i))
            (q23 (q29.run i)).fn) q139 q182 :); have q184 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z c (cold z) q91) _ q183 :); have q185 := (@Transfer.Prog.models_push q29.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
            (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds q18) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
            (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q18) q92 (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((q2 (q4.run (q6.run (q12.run (q22.run (q29.run i)))))).reader.table w) none (Tape.tap (q7
            (q12.run (q22.run (q29.run i)))) (q16 (q22.run (q29.run i)) - q26 (q29.run i)) (q23 (q29.run i)).fn)) q85 q184 :); have q186 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q28 _ q30 q185 q31 :);
            have q187 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds q18 q92 q28) _ q186 :); have q188 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ q93 _ (fun i => Db.fare ((q2 (q4.run (q6.run (q12.run (q22.run
            (q29.run i)))))).reader.table (q30 i)) none (Tape.tap (q7 (q12.run (q22.run (q29.run i)))) (q16 (q22.run (q29.run i)) - q26 (q29.run i)) (q23 (q29.run i)).fn)) q137 q187 :); have q189 := (Transfer.Prog.rep_read _ _ _ _ _
            (@instAddHy._proof_1 ℝ Real.instAdd q90 q93) _ q188 :); have q190 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ (q90 + q93) _ (fun i => Db.fare ((q2 (q4.run (q6.run (q12.run (q22.run (q29.run i)))))).reader.table (q30 i))
            (q13 (q22.run (q29.run i))) (Tape.tap (q7 (q12.run (q22.run (q29.run i)))) (q26 (q29.run i)) (q23 (q29.run i)).fn) + Db.fare ((q2 (q4.run (q6.run (q12.run (q22.run (q29.run i)))))).reader.table (q30 i)) none (Tape.tap (q7
            (q12.run (q22.run (q29.run i)))) (q16 (q22.run (q29.run i)) - q26 (q29.run i)) (q23 (q29.run i)).fn)) q88 q189 :); have q191 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q190 :); (Transfer.tr_arrow
            (window c q28) _ _ _ q36 q191 :) :); have q193 := (@Transfer.tr_all q22.stage Oracle.Worlds (fun i => Oracle.World) (fun w => window c w → ieval (Reel.reader q37) w ≤ ieval (Reel.reader q89) w + ieval q92 w) (fun i w => Window
            (q2 (q4.run (q6.run (q12.run (q22.run i))))) (q7 (q12.run (q22.run i))) w → Db.fare ((q2 (q4.run (q6.run (q12.run (q22.run i))))).reader.table w) (q13 (q22.run i)) (Tape.tap (q7 (q12.run (q22.run i))) (q16 (q22.run i))
            (q23 i).fn) ≤ Db.fare ((q2 (q4.run (q6.run (q12.run (q22.run i))))).reader.table w) (q13 (q22.run i)) (Tape.tap (q7 (q12.run (q22.run i))) (q26 i) (q23 i).fn) + Db.fare ((q2 (q4.run (q6.run (q12.run
            (q22.run i))))).reader.table w) none (Tape.tap (q7 (q12.run (q22.run i))) (q16 (q22.run i) - q26 i) (q23 i).fn)) (@Transfer.tr_std q22.stage Type Oracle.World) q192 :); have q196 := (fun (q194 : ShelfModel.Sample) => @q0 (q2
            (q4.run (q6.run (q12.run (q22.run q194))))) (q7 (q12.run (q22.run q194))) (q13 (q22.run q194)) (q16 (q22.run q194)) (q23 q194) (q26 q194) :); (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q193 q196) :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22.stage Type ℝ) q198 :) :); (Transfer.discharge _ _ q25 _ _ q21 q200 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type ℝ) q201 :) :);
            (Transfer.discharge _ _ q15 _ _ q11 q203 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
            (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q204 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q206 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q208 :)
          exact Transfer.doneClose _ _ q210); clear c gap f hc v a b ha hb l; intro F c v b f a)
      intro w hw
      apply hw.db.merge
      rw [Tape.tap_scene c b]
      exact .add
        ((Tape.step_stitch c 0 0 0 (by simp)).up (Tape.zero_le_tap ..) (Tape.zero_le_tap ..))
        (.tap a (b-a) (Tape.tap_read ..) (Tape.tap_read ..) (by linarith)))
  rw [Scale.res_sub hb ha] at t
  linarith
