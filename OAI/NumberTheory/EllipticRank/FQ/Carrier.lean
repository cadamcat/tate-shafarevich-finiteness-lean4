-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FQ.Input
public import OAI.NumberTheory.RankCircuits.HX.Signature

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
set_option synthInstance.maxSize 4096

namespace Input

variable (z : Input)

def shapes : NSA.Obj.{1} := Transfer.Prog.readType ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2))
def vol (a : z.shapes) : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => ℝ) (fun ρ => Shape.vol (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) a) (fixed ℝ) (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2
                                      (q4.run i)).g) (q6 : Rep q4.stage a q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                      (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Shape.vol ρ.2) _ (fixed ℝ) _ q8
                                      (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                      (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q12 :)
                                    exact Transfer.doneClose _ _ q14))

def Active (a : z.shapes) : Prop := z.G.Mod (z.vol a)

/-- FQ wires. -/
abbrev Reg := {a : z.shapes // z.Active a}

/-- Arrow object (internal). -/
def Map (a b : z.Reg) : NSA.Obj.{0} :=
  Transfer.Prog.readType ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Shape.Hom (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape
    (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
    (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (delta% b.1))

/-- Volume on wires. -/
def sz (a : z.Reg) := z.vol a

theorem sz_mod (a : z.Reg) : 0 ≤ z.sz a ∧ z.G.Mod (z.sz a) :=
  ⟨by (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g), 0 ≤ Shape.vol capture_1 from (by
          set_option backward.isDefEq.respectTransparency false in
          have q21 := fun (q8 : ShelfModel.Stage) => have q19 := (fun (q9 : ShelfModel.Sample → Frame) (q10 : Rep q8 z.f q9) => have q17 := (fun (q11 : Reidx q8) (q12 : (i : ShelfModel.Sample) → Shape (q9 (q11.run i)).g)
            (q13 : Rep q11.stage a.val q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q9 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q10 q11) :);
            have q15 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ q12 q14 q13 :); have q16 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Shape.vol ρ.2) _ (fixed ℝ) _ q15
            (@Transfer.tr_std q11.stage Type ℝ) :); (Transfer.doneBase q11.stage _ q16 :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType q8 _ _ _ _ (@Transfer.Prog.models_push q8 (PUnit.{1}) _ _ _ z.f _ q9
            (@Transfer.Prog.models_empty q8) q10)) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 (Type 2) Frame) q19 :)
          have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q30 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
            (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 0) :);
            have q22 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
            Shape ρ.2.g) (shapes z) _ a.val _ q5 q22 q6 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q21) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (sz z a) _ (fun i =>
            Shape.vol (q5 i)) q7 q24 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q25 :); have q28 := (fun (q27 : ShelfModel.Sample) => q0 (q2 (q4.run q27)) (q5 q27) :); (Transfer.doneBase q4.stage _
            (Transfer.finish _ _ q26 q28) :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q30 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q32 :)
          exact Transfer.doneClose _ _ q34); intro capture capture); exact Shape.vol_nonneg _,a.property⟩

section
variable (a b : z.Reg)
instance : Zero (z.Map a b) := ⟨(Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Shape.Hom (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => 0) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (delta% b.1)) (Map z a b) (by
                                    (set_option backward.isDefEq.respectTransparency false in
                                     have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2
                                       (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q15 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q7.run i))).g) (q9 : Rep q7.stage b.val q8) =>
                                       have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :);
                                       have q11 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q5 (q7.run i)) q10 (@Rep.reidx _ _ _ a.val q5 q6 q7) :); have q12 := (Transfer.Prog.models_push _
                                       (fun ρ => Shape ρ.1.2.g) (shapes z) _ b.val _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q12 :); have q14 := (@Transfer.Prog.fits q7.stage
                                       ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (fun ρ => 0) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
                                       Shape ρ.1.2.g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                       (fixed Frame) Transfer.Prog.empty z.f) a.val) b.val) (Map z a b) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5 (q7.run i)⟩, q8 i⟩) q12 q13 :); (Transfer.doneBase q7.stage _ q14 :) :);
                                       (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
                                       (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q15 :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                       (@Transfer.Prog.models_empty q1) q3)) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q19 :)
                                     exact Transfer.doneClose _ _ q21)))⟩
instance : Add (z.Map a b) := ⟨fun x y => Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape.Hom (delta% (delta% ρ.1).2) (delta% ρ.2)) × Shape.Hom
  (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (fun ρ => Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => (delta% (delta% ρ.1).2) + (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape.Hom (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => Shape.Hom (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2))
  (Map z a b) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Shape.Hom (delta% (delta% ρ.1).2) (delta% ρ.2)) (Map z a b) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (delta% b.1)) x) y) (Map z a b) (by
                                              (set_option backward.isDefEq.respectTransparency false in
                                               let q7 := shapes z
                                               let q18 := Map z a b
                                               have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q39 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2
                                                 (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q37 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q8.run i))).g) (q10 : Rep q8.stage b.val q9) =>
                                                 have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :);
                                                 have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run i)) q11 (@Rep.reidx _ q7 _ a.val q5 q6 q8) :); have q13 := (Transfer.Prog.models_push _
                                                 (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q13 :); have q36 := (fun (q15 : Reidx q8.stage)
                                                 (q16 : (i : ShelfModel.Sample) → Shape.Hom (q5 (q8.run (q15.run i))) (q9 (q15.run i))) (q17 : Rep q15.stage x q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                 (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q15) :);
                                                 have q20 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q15.run i))) q19 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q15) :);
                                                 have q21 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q15.run i)) q20 (Rep.reidx q10 q15) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                 Shape.Hom ρ.1.2 ρ.2) _ _ q21 :); have q35 := (fun (q23 : Reidx q15.stage) (q24 : (i : ShelfModel.Sample) → Shape.Hom (q5 (q8.run (q15.run (q23.run i)))) (q9 (q15.run (q23.run i))))
                                                 (q25 : Rep q23.stage y q24) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q15) q23 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
                                                 (fun i => q2 (q4.run (q8.run (q15.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q26 :); have q28 := (Rep.reidx (@Rep.reidx _ q7 _ a.val _
                                                 (@Rep.reidx _ q7 _ a.val q5 q6 q8) q15) q23 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q15.run (q23.run i)))) q27 q28 :);
                                                 have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q15.run (q23.run i))) q29 (@Rep.reidx _ q7 _ b.val _ (Rep.reidx q10 q15) q23) :);
                                                 have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) q18 _ x _ (fun i => q16 (q23.run i)) q30 (@Rep.reidx _ q18 _ x q16 q17 q23) :);
                                                 have q32 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q18 _ y _ q24 q31 q25 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q30 :);
                                                 have q34 := (@Transfer.Prog.fits q23.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) × Shape.Hom ρ.1.1.2 ρ.1.2) (fun ρ =>
                                                 Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ =>
                                                 Shape.Hom ρ.1.1.2 ρ.1.2) q18 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q18 (Transfer.Prog.push
                                                 ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                 Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) b.val) x) y) q18 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q15.run (q23.run i))))⟩, q5 (q8.run (q15.run (q23.run i)))⟩, q9 (q15.run
                                                 (q23.run i))⟩, q16 (q23.run i)⟩, q24 i⟩) q32 q33 :); (Transfer.doneBase q23.stage _ q34 :) :); (Transfer.discharge _ _ q18 _ _ q22 q35 :) :); (Transfer.discharge _ _ q18 _ _ q14 q36 :) :);
                                                 (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
                                                 (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q37 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                                 (@Transfer.Prog.models_empty q1) q3)) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q41 :)
                                               exact Transfer.doneClose _ _ q43))⟩
instance : Neg (z.Map a b) := ⟨fun x => Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape.Hom (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => Shape.Hom
  (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (fun ρ => -(delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Shape.Hom
  (delta% (delta% ρ.1).2) (delta% ρ.2)) (Map z a b) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
  Shape (delta% ρ.2).g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (delta% b.1)) x) (Map z a b) (by
                                            (set_option backward.isDefEq.respectTransparency false in
                                             have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q26 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2
                                               (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q24 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q7.run i))).g) (q9 : Rep q7.stage b.val q8) =>
                                               have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :);
                                               have q11 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q5 (q7.run i)) q10 (@Rep.reidx _ _ _ a.val q5 q6 q7) :); have q12 := (Transfer.Prog.models_push _
                                               (fun ρ => Shape ρ.1.2.g) (shapes z) _ b.val _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q12 :); have q23 := (fun (q14 : Reidx q7.stage)
                                               (q15 : (i : ShelfModel.Sample) → Shape.Hom (q5 (q7.run (q14.run i))) (q8 (q14.run i))) (q16 : Rep q14.stage x q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                               (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) :);
                                               have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q5 (q7.run (q14.run i))) q17 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q7) q14) :);
                                               have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (shapes z) _ b.val _ (fun i => q8 (q14.run i)) q18 (Rep.reidx q9 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                                               Shape.Hom ρ.1.2 ρ.2) (Map z a b) _ x _ q15 q19 q16 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q19 :); have q22 := (@Transfer.Prog.fits q14.stage
                                               ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (fun ρ => -ρ.2) (Transfer.Prog.push
                                               ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Map z a b) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
                                               Shape ρ.1.2.g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                               (fixed Frame) Transfer.Prog.empty z.f) a.val) b.val) x) (Map z a b) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q14.run i)))⟩, q5 (q7.run (q14.run i))⟩, q8 (q14.run i)⟩, q15 i⟩) q20 q21 :);
                                               (Transfer.doneBase q14.stage _ q22 :) :); (Transfer.discharge _ _ (Map z a b) _ _ q13 q23 :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                               (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q24 :) :); (Transfer.discharge _ _ (shapes z) _ _
                                               (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q26 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q28 :)
                                             exact Transfer.doneClose _ _ q30))⟩
instance : Sub (z.Map a b) := ⟨fun x y => Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape.Hom (delta% (delta% ρ.1).2) (delta% ρ.2)) × Shape.Hom
  (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (fun ρ => Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => (delta% (delta% ρ.1).2) - (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape.Hom (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => Shape.Hom (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2))
  (Map z a b) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Shape.Hom (delta% (delta% ρ.1).2) (delta% ρ.2)) (Map z a b) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (delta% b.1)) x) y) (Map z a b) (by
                                              (set_option backward.isDefEq.respectTransparency false in
                                               let q7 := shapes z
                                               let q18 := Map z a b
                                               have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q39 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2
                                                 (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q37 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q8.run i))).g) (q10 : Rep q8.stage b.val q9) =>
                                                 have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :);
                                                 have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run i)) q11 (@Rep.reidx _ q7 _ a.val q5 q6 q8) :); have q13 := (Transfer.Prog.models_push _
                                                 (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q13 :); have q36 := (fun (q15 : Reidx q8.stage)
                                                 (q16 : (i : ShelfModel.Sample) → Shape.Hom (q5 (q8.run (q15.run i))) (q9 (q15.run i))) (q17 : Rep q15.stage x q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                 (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q15) :);
                                                 have q20 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q15.run i))) q19 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q15) :);
                                                 have q21 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q15.run i)) q20 (Rep.reidx q10 q15) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                 Shape.Hom ρ.1.2 ρ.2) _ _ q21 :); have q35 := (fun (q23 : Reidx q15.stage) (q24 : (i : ShelfModel.Sample) → Shape.Hom (q5 (q8.run (q15.run (q23.run i)))) (q9 (q15.run (q23.run i))))
                                                 (q25 : Rep q23.stage y q24) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q15) q23 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
                                                 (fun i => q2 (q4.run (q8.run (q15.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q26 :); have q28 := (Rep.reidx (@Rep.reidx _ q7 _ a.val _
                                                 (@Rep.reidx _ q7 _ a.val q5 q6 q8) q15) q23 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q15.run (q23.run i)))) q27 q28 :);
                                                 have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q15.run (q23.run i))) q29 (@Rep.reidx _ q7 _ b.val _ (Rep.reidx q10 q15) q23) :);
                                                 have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) q18 _ x _ (fun i => q16 (q23.run i)) q30 (@Rep.reidx _ q18 _ x q16 q17 q23) :);
                                                 have q32 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q18 _ y _ q24 q31 q25 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q30 :);
                                                 have q34 := (@Transfer.Prog.fits q23.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) × Shape.Hom ρ.1.1.2 ρ.1.2) (fun ρ =>
                                                 Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ =>
                                                 Shape.Hom ρ.1.1.2 ρ.1.2) q18 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q18 (Transfer.Prog.push
                                                 ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                 Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) b.val) x) y) q18 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q15.run (q23.run i))))⟩, q5 (q8.run (q15.run (q23.run i)))⟩, q9 (q15.run
                                                 (q23.run i))⟩, q16 (q23.run i)⟩, q24 i⟩) q32 q33 :); (Transfer.doneBase q23.stage _ q34 :) :); (Transfer.discharge _ _ q18 _ _ q22 q35 :) :); (Transfer.discharge _ _ q18 _ _ q14 q36 :) :);
                                                 (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
                                                 (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q37 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                                 (@Transfer.Prog.models_empty q1) q3)) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q41 :)
                                               exact Transfer.doneClose _ _ q43))⟩

set_option maxHeartbeats 4000000 in
instance : AddCommGroup (z.Map a b) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg := by (suffices q0 : ∀ (capture : Frame) (capture_1 capture_2 : Shape capture.g) (a b : Shape.Hom capture_1 capture_2), a - b = a + -b from (by
                           set_option backward.isDefEq.respectTransparency false in
                           let q4 := fixed Frame
                           let q8 := shapes z
                           let q17 := Map z a b
                           let q60 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8
                             (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) b.val
                           have q169 := fun (q1 : ShelfModel.Stage) => have q167 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q165 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Shape (q2 (q5.run i)).g)
                             (q7 : Rep q5.stage a.val q6) => have q163 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q9.run i))).g) (q11 : Rep q9.stage b.val q10) =>
                             have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :);
                             have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q9.run i)) q12 (@Rep.reidx _ q8 _ a.val q6 q7 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                             Shape ρ.1.2.g) q8 _ b.val _ q10 q13 q11 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q14 :);
                             have q157 : (∀ (q16 : Obj.El q17) (q18 : Reidx q9.stage) (q19 : (i : ShelfModel.Sample) → Shape.Hom (q6 (q9.run (q18.run i))) (q10 (q18.run i))), Rep q18.stage q16 q19 → Transfer.Tr q18.stage
                               (∀ (x : Obj.El q17), q16 - x = q16 + -x) fun i => ∀ (y : Shape.Hom (q6 (q9.run (q18.run i))) (q10 (q18.run i))), q19 i - y = q19 i + -y) := (fun (q16 : Obj.El q17) (q18 : Reidx q9.stage)
                             (q19 : (i : ShelfModel.Sample) → Shape.Hom (q6 (q9.run (q18.run i))) (q10 (q18.run i))) (q20 : Rep q18.stage q16 q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run
                             (q9.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6
                             (q9.run (q18.run i))) q21 (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q6 q7 q9) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10 (q18.run i)) q22
                             (Rep.reidx q11 q18) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q23 :); let q61 := (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g)
                             (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 q60 q16 :); have q155 := (fun (q25 : Obj.El q17) (q26 : Reidx q18.stage) (q27 : (i : ShelfModel.Sample) → Shape.Hom (q6 (q9.run (q18.run (q26.run i)))) (q10 (q18.run
                             (q26.run i)))) (q28 : Rep q26.stage q25 q27) => have q71 := (fun (q29 : ShelfModel.Stage) => have q69 := (fun (q30 : ShelfModel.Sample → Frame) (q31 : Rep q29 z.f q30) => have q67 := (fun (q32 : Reidx q29)
                             (q33 : (i : ShelfModel.Sample) → Shape (q30 (q32.run i)).g) (q34 : Rep q32.stage a.val q33) => have q65 := (fun (q35 : Reidx q32.stage) (q36 : (i : ShelfModel.Sample) → Shape (q30 (q32.run (q35.run i))).g)
                             (q37 : Rep q35.stage b.val q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q30 (q32.run (q35.run i))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx
                             (Rep.reidx q31 q32) q35) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q33 (q35.run i)) q38 (@Rep.reidx _ q8 _ a.val q33 q34 q35) :);
                             have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ q36 q39 q37 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q40 :); have q64 := (fun
                             (q42 : Reidx q35.stage) (q43 : (i : ShelfModel.Sample) → Shape.Hom (q33 (q35.run (q42.run i))) (q36 (q42.run i))) (q44 : Rep q42.stage q16 q43) => have q45 := (Rep.reidx (Rep.reidx
                             (Rep.reidx q31 q32) q35) q42 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q30 (q32.run (q35.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) q45 :);
                             have q47 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q33 (q35.run (q42.run i))) q46 (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q33 q34 q35) q42) :);
                             have q48 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q36 (q42.run i)) q47 (Rep.reidx q37 q42) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ =>
                             Shape.Hom ρ.1.2 ρ.2) _ _ q48 :); have q63 := (fun (q50 : Reidx q42.stage) (q51 : (i : ShelfModel.Sample) → Shape.Hom (q33 (q35.run (q42.run (q50.run i)))) (q36 (q42.run (q50.run i))))
                             (q52 : Rep q50.stage q25 q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q30 (q32.run (q35.run (q42.run (q50.run i))))) (@Transfer.Prog.models_empty q50.stage)
                             (Rep.reidx q45 q50) :); have q54 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q33 q34 q35) q42) q50 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i =>
                             q33 (q35.run (q42.run (q50.run i)))) q53 q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q36 (q42.run (q50.run i))) q55 (@Rep.reidx _ q8 _ b.val _
                             (Rep.reidx q37 q42) q50) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 _ q16 _ (fun i => q43 (q50.run i)) q56 (@Rep.reidx _ q17 _ q16 q43 q44 q50) :);
                             have q58 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q17 _ q25 _ q51 q57 q52 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q56 :);
                             have q62 := (@Transfer.Prog.fits q50.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) × Shape.Hom ρ.1.1.2 ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2)
                             (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q17 q61 q25) q17 (fun i =>
                             ⟨⟨⟨⟨⟨PUnit.unit, q30 (q32.run (q35.run (q42.run (q50.run i))))⟩, q33 (q35.run (q42.run (q50.run i)))⟩, q36 (q42.run (q50.run i))⟩, q43 (q50.run i)⟩, q51 i⟩) q58 q59 :); (Transfer.doneBase q50.stage _ q62 :) :);
                             (Transfer.discharge _ _ q17 _ _ q49 q63 :) :); (Transfer.discharge _ _ q17 _ _ q41 q64 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                             (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q29 q4 _ z.f q30 q31 q32))) q65 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q29 _ _ _ _
                             (@Transfer.Prog.models_push q29 (PUnit.{1}) _ q4 _ z.f _ q30 (@Transfer.Prog.models_empty q29) q31)) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type 2) Frame) q69 :) :);
                             have q72 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q18) q26 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q18.run (q26.run i)))))
                             (@Transfer.Prog.models_empty q26.stage) q72 :); have q74 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q6 q7 q9) q18) q26 :); have q75 := (Transfer.Prog.models_push _ (fun ρ =>
                             Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q9.run (q18.run (q26.run i)))) q73 q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10 (q18.run (q26.run i))) q75
                             (@Rep.reidx _ q8 _ b.val _ (Rep.reidx q11 q18) q26) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 _ q16 _ (fun i => q19 (q26.run i)) q76 (@Rep.reidx _ q17 _ q16 q19 q20 q26) :);
                             have q78 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q17 _ q25 _ q27 q77 q28 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q71) _ q78 :); have q120 := (fun
                             (q80 : ShelfModel.Stage) => have q118 := (fun (q81 : ShelfModel.Sample → Frame) (q82 : Rep q80 z.f q81) => have q116 := (fun (q83 : Reidx q80) (q84 : (i : ShelfModel.Sample) → Shape (q81 (q83.run i)).g)
                             (q85 : Rep q83.stage a.val q84) => have q114 := (fun (q86 : Reidx q83.stage) (q87 : (i : ShelfModel.Sample) → Shape (q81 (q83.run (q86.run i))).g) (q88 : Rep q86.stage b.val q87) =>
                             have q89 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q81 (q83.run (q86.run i))) (@Transfer.Prog.models_empty q86.stage) (Rep.reidx (Rep.reidx q82 q83) q86) :);
                             have q90 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q84 (q86.run i)) q89 (@Rep.reidx _ q8 _ a.val q84 q85 q86) :); have q91 := (Transfer.Prog.models_push _ (fun ρ =>
                             Shape ρ.1.2.g) q8 _ b.val _ q87 q90 q88 :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q91 :); have q113 := (fun (q93 : Reidx q86.stage)
                             (q94 : (i : ShelfModel.Sample) → Shape.Hom (q84 (q86.run (q93.run i))) (q87 (q93.run i))) (q95 : Rep q93.stage q16 q94) => have q96 := (Rep.reidx (Rep.reidx (Rep.reidx q82 q83) q86) q93 :);
                             have q97 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q81 (q83.run (q86.run (q93.run i)))) (@Transfer.Prog.models_empty q93.stage) q96 :); have q98 := (Transfer.Prog.models_push _
                             (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q84 (q86.run (q93.run i))) q97 (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q84 q85 q86) q93) :); have q99 := (Transfer.Prog.models_push _ (fun ρ =>
                             Shape ρ.1.2.g) q8 _ b.val _ (fun i => q87 (q93.run i)) q98 (Rep.reidx q88 q93) :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q99 :); have q112 := (fun (q101 : Reidx q93.stage)
                             (q102 : (i : ShelfModel.Sample) → Shape.Hom (q84 (q86.run (q93.run (q101.run i)))) (q87 (q93.run (q101.run i)))) (q103 : Rep q101.stage (-q25) q102) => have q104 := (Transfer.Prog.models_push _ (fun ρ =>
                             Frame) q4 _ z.f _ (fun i => q81 (q83.run (q86.run (q93.run (q101.run i))))) (@Transfer.Prog.models_empty q101.stage) (Rep.reidx q96 q101) :); have q105 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _
                             (@Rep.reidx _ q8 _ a.val q84 q85 q86) q93) q101 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q84 (q86.run (q93.run (q101.run i)))) q104 q105 :);
                             have q107 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q87 (q93.run (q101.run i))) q106 (@Rep.reidx _ q8 _ b.val _ (Rep.reidx q88 q93) q101) :);
                             have q108 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 _ q16 _ (fun i => q94 (q101.run i)) q107 (@Rep.reidx _ q17 _ q16 q94 q95 q101) :); have q109 := (Transfer.Prog.models_push _ (fun ρ =>
                             Shape.Hom ρ.1.1.2 ρ.1.2) q17 _ (-q25) _ q102 q108 q103 :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q107 :); have q111 := (@Transfer.Prog.fits q101.stage
                             ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) × Shape.Hom ρ.1.1.2 ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push
                             ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q17 q61 (-q25)) q17 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q81 (q83.run (q86.run (q93.run
                             (q101.run i))))⟩, q84 (q86.run (q93.run (q101.run i)))⟩, q87 (q93.run (q101.run i))⟩, q94 (q101.run i)⟩, q102 i⟩) q109 q110 :); (Transfer.doneBase q101.stage _ q111 :) :);
                             (Transfer.discharge _ _ q17 _ _ q100 q112 :) :); (Transfer.discharge _ _ q17 _ _ q92 q113 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                             (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q80 q4 _ z.f q81 q82 q83))) q114 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q80 _ _ _ _
                             (@Transfer.Prog.models_push q80 (PUnit.{1}) _ q4 _ z.f _ q81 (@Transfer.Prog.models_empty q80) q82)) q116 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q80 (Type 2) Frame) q118 :) :);
                             have q151 := (fun (q121 : ShelfModel.Stage) => have q149 := (fun (q122 : ShelfModel.Sample → Frame) (q123 : Rep q121 z.f q122) => have q147 := (fun (q124 : Reidx q121) (q125 : (i : ShelfModel.Sample) → Shape
                             (q122 (q124.run i)).g) (q126 : Rep q124.stage a.val q125) => have q145 := (fun (q127 : Reidx q124.stage) (q128 : (i : ShelfModel.Sample) → Shape (q122 (q124.run (q127.run i))).g)
                             (q129 : Rep q127.stage b.val q128) => have q130 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q122 (q124.run (q127.run i))) (@Transfer.Prog.models_empty q127.stage) (Rep.reidx
                             (Rep.reidx q123 q124) q127) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q125 (q127.run i)) q130 (@Rep.reidx _ q8 _ a.val q125 q126 q127) :);
                             have q132 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ q128 q131 q129 :); have q133 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q132 :); have q144 := (fun
                             (q134 : Reidx q127.stage) (q135 : (i : ShelfModel.Sample) → Shape.Hom (q125 (q127.run (q134.run i))) (q128 (q134.run i))) (q136 : Rep q134.stage q25 q135) => have q137 := (Rep.reidx (Rep.reidx
                             (Rep.reidx q123 q124) q127) q134 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q122 (q124.run (q127.run (q134.run i)))) (@Transfer.Prog.models_empty q134.stage) q137 :);
                             have q139 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q125 (q127.run (q134.run i))) q138 (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q125 q126 q127) q134) :);
                             have q140 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q128 (q134.run i)) q139 (Rep.reidx q129 q134) :); have q141 := (Transfer.Prog.models_push _ (fun ρ =>
                             Shape.Hom ρ.1.2 ρ.2) q17 _ q25 _ q135 q140 q136 :); have q142 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q140 :); have q143 := (@Transfer.Prog.fits q134.stage
                             ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (fun ρ => -ρ.2) (Transfer.Prog.push
                             ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 q60 q25) q17 (fun i => ⟨⟨⟨⟨PUnit.unit, q122 (q124.run (q127.run (q134.run i)))⟩, q125 (q127.run
                             (q134.run i))⟩, q128 (q134.run i)⟩, q135 i⟩) q141 q142 :); (Transfer.doneBase q134.stage _ q143 :) :); (Transfer.discharge _ _ q17 _ _ q133 q144 :) :); (Transfer.discharge _ _ q8 _ _
                             (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q121 q4 _ z.f q122 q123 q124))) q145 :) :);
                             (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q121 _ _ _ _ (@Transfer.Prog.models_push q121 (PUnit.{1}) _ q4 _ z.f _ q122 (@Transfer.Prog.models_empty q121) q123)) q147 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q121 (Type 2) Frame) q149 :) :); have q152 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q151) _
                             (@Transfer.Prog.models_push _ _ _ q17 q60 q25 _ q27 q76 q28) :); have q153 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q17 _ (-q25) _ (fun i => -q27 i) q77 q152 :);
                             have q154 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q120) _ q153 :); (Transfer.tr_eq _ _ _ _ _ _ q79 q154 :) :); (@Transfer.tr_all q18.stage q17 (fun i => Shape.Hom (q6 (q9.run (q18.run i)))
                             (q10 (q18.run i))) (fun b_1 => q16 - b_1 = q16 + -b_1) (fun i b => q19 i - b = q19 i + -b) q24 q155 :) :); have q158 := (Transfer.tr_all q17 _ (fun a_1 => ∀ (b_1 : Obj.El q17), a_1 - b_1 = a_1 + -b_1)
                             (fun i a => ∀ (b : Shape.Hom (q6 (q9.run i)) (q10 i)), a - b = a + -b) q15 q157 :); have q161 := (fun (q159 : ShelfModel.Sample) => q0 (q2 (q5.run (q9.run q159))) (q6 (q9.run q159)) (q10 q159) :);
                             (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q158 q161) :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
                             (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q163 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2
                             (@Transfer.Prog.models_empty q1) q3)) q165 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q167 :)
                           exact Transfer.doneClose _ _ q169); intro capture capture capture); exact sub_eq_add_neg
  zero_add := by (suffices q0 : ∀ (capture : Frame) (capture_1 capture_2 : Shape capture.g) (a : Shape.Hom capture_1 capture_2), 0 + a = a from (by
                     set_option backward.isDefEq.respectTransparency false in
                     let q4 := fixed Frame
                     let q8 := shapes z
                     let q17 := Map z a b
                     let q52 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                       Frame) q4 Transfer.Prog.empty z.f) a.val) b.val
                     have q86 := fun (q66 : ShelfModel.Stage) => have q84 := (fun (q67 : ShelfModel.Sample → Frame) (q68 : Rep q66 z.f q67) => have q82 := (fun (q69 : Reidx q66) (q70 : (i : ShelfModel.Sample) → Shape (q67 (q69.run i)).g)
                       (q71 : Rep q69.stage a.val q70) => have q80 := (fun (q72 : Reidx q69.stage) (q73 : (i : ShelfModel.Sample) → Shape (q67 (q69.run (q72.run i))).g) (q74 : Rep q72.stage b.val q73) =>
                       have q75 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q67 (q69.run (q72.run i))) (@Transfer.Prog.models_empty q72.stage) (Rep.reidx (Rep.reidx q68 q69) q72) :);
                       have q76 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q70 (q72.run i)) q75 (@Rep.reidx _ q8 _ a.val q70 q71 q72) :); have q77 := (Transfer.Prog.models_push _ (fun ρ =>
                       Shape ρ.1.2.g) q8 _ b.val _ q73 q76 q74 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q77 :); have q79 := (@Transfer.Prog.fits q72.stage
                       ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (fun ρ => 0) q52 q17 (fun i => ⟨⟨⟨PUnit.unit, q67 (q69.run (q72.run i))⟩, q70 (q72.run i)⟩, q73 i⟩) q77 q78 :);
                       (Transfer.doneBase q72.stage _ q79 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _)
                       (@Rep.reidx q66 q4 _ z.f q67 q68 q69))) q80 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q66 _ _ _ _ (@Transfer.Prog.models_push q66 (PUnit.{1}) _ q4 _ z.f _ q67
                       (@Transfer.Prog.models_empty q66) q68)) q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q66 (Type 2) Frame) q84 :)
                     have q103 := fun (q1 : ShelfModel.Stage) => have q101 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q99 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Shape (q2 (q5.run i)).g)
                       (q7 : Rep q5.stage a.val q6) => have q97 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q9.run i))).g) (q11 : Rep q9.stage b.val q10) => have q12 := (Transfer.Prog.models_push _
                       (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _
                       (fun i => q6 (q9.run i)) q12 (@Rep.reidx _ q8 _ a.val q6 q7 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ q10 q13 q11 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
                       Shape.Hom ρ.1.2 ρ.2) _ _ q14 :); have q91 := (fun (q16 : Obj.El q17) (q18 : Reidx q9.stage) (q19 : (i : ShelfModel.Sample) → Shape.Hom (q6 (q9.run (q18.run i))) (q10 (q18.run i))) (q20 : Rep q18.stage q16 q19) =>
                       have q62 := (fun (q21 : ShelfModel.Stage) => have q60 := (fun (q22 : ShelfModel.Sample → Frame) (q23 : Rep q21 z.f q22) => have q58 := (fun (q24 : Reidx q21) (q25 : (i : ShelfModel.Sample) → Shape (q22 (q24.run i)).g)
                       (q26 : Rep q24.stage a.val q25) => have q56 := (fun (q27 : Reidx q24.stage) (q28 : (i : ShelfModel.Sample) → Shape (q22 (q24.run (q27.run i))).g) (q29 : Rep q27.stage b.val q28) =>
                       have q30 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q22 (q24.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q23 q24) q27) :);
                       have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q25 (q27.run i)) q30 (@Rep.reidx _ q8 _ a.val q25 q26 q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
                       Shape ρ.1.2.g) q8 _ b.val _ q28 q31 q29 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q32 :); have q55 := (fun (q34 : Reidx q27.stage) (q35 : (i : ShelfModel.Sample) → Shape.Hom (q25
                       (q27.run (q34.run i))) (q28 (q34.run i))) (q36 : @Rep q34.stage q17 (fun i => Shape.Hom (q25 (q27.run (q34.run i))) (q28 (q34.run i))) 0 q35) => have q37 := (Rep.reidx (Rep.reidx (Rep.reidx q23 q24) q27) q34 :);
                       have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q22 (q24.run (q27.run (q34.run i)))) (@Transfer.Prog.models_empty q34.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
                       Shape ρ.2.g) q8 _ a.val _ (fun i => q25 (q27.run (q34.run i))) q38 (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q25 q26 q27) q34) :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
                       Shape ρ.1.2.g) q8 _ b.val _ (fun i => q28 (q34.run i)) q39 (Rep.reidx q29 q34) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q40 :); have q54 := (fun (q42 : Reidx q34.stage)
                       (q43 : (i : ShelfModel.Sample) → Shape.Hom (q25 (q27.run (q34.run (q42.run i)))) (q28 (q34.run (q42.run i)))) (q44 : Rep q42.stage q16 q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
                       (fun i => q22 (q24.run (q27.run (q34.run (q42.run i))))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx q37 q42) :); have q46 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _
                       (@Rep.reidx _ q8 _ a.val q25 q26 q27) q34) q42 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q25 (q27.run (q34.run (q42.run i)))) q45 q46 :);
                       have q48 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q28 (q34.run (q42.run i))) q47 (@Rep.reidx _ q8 _ b.val _ (Rep.reidx q29 q34) q42) :); have q49 := (Transfer.Prog.models_push _
                       (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 _ 0 _ (fun i => q35 (q42.run i)) q48 (@Rep.reidx _ q17 _ _ q35 q36 q42) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q17 _ q16 _ q43 q49 q44 :);
                       have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q48 :); have q53 := (@Transfer.Prog.fits q42.stage
                       ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) × Shape.Hom ρ.1.1.2 ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push
                       ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q17 (Transfer.Prog.push
                       ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 q52 0) q16) q17 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q22 (q24.run (q27.run (q34.run (q42.run i))))⟩, q25 (q27.run (q34.run
                       (q42.run i)))⟩, q28 (q34.run (q42.run i))⟩, q35 (q42.run i)⟩, q43 i⟩) q50 q51 :); (Transfer.doneBase q42.stage _ q53 :) :); (Transfer.discharge _ _ q17 _ _ q41 q54 :) :); (Transfer.discharge _ _ q17 _ _ q33 q55 :) :);
                       (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q21 q4 _ z.f q22 q23 q24))) q56 :) :);
                       (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q21 _ _ _ _ (@Transfer.Prog.models_push q21 (PUnit.{1}) _ q4 _ z.f _ q22 (@Transfer.Prog.models_empty q21) q23)) q58 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 2) Frame) q60 :) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q18.run i))))
                       (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q18) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q9.run (q18.run i))) q63
                       (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q6 q7 q9) q18) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10 (q18.run i)) q64 (Rep.reidx q11 q18) :);
                       have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q86) _ q65 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 _ 0 _ (fun i => 0) q65 q87 :);
                       have q89 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q17 _ q16 _ q19 q88 q20 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ q89 :);
                       (Transfer.tr_eq _ _ _ _ _ _ q90 q20 :) :); have q92 := (@Transfer.tr_all q9.stage q17 (fun i => Shape.Hom (q6 (q9.run i)) (q10 i)) (fun a_1 => 0 + a_1 = a_1) (fun i a => 0 + a = a) q15 q91 :); have q95 := (fun
                       (q93 : ShelfModel.Sample) => q0 (q2 (q5.run (q9.run q93))) (q6 (q9.run q93)) (q10 q93) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q92 q95) :) :); (Transfer.discharge _ _ q8 _ _
                       (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q97 :) :); (Transfer.discharge _ _ q8 _ _
                       (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q99 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q101 :)
                     exact Transfer.doneClose _ _ q103); intro capture capture capture); exact zero_add
  add_zero := by (suffices q0 : ∀ (capture : Frame) (capture_1 capture_2 : Shape capture.g) (a : Shape.Hom capture_1 capture_2), a + 0 = a from (by
                     set_option backward.isDefEq.respectTransparency false in
                     let q4 := fixed Frame
                     let q8 := shapes z
                     let q17 := Map z a b
                     let q52 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                       Frame) q4 Transfer.Prog.empty z.f) a.val) b.val
                     have q87 := fun (q67 : ShelfModel.Stage) => have q85 := (fun (q68 : ShelfModel.Sample → Frame) (q69 : Rep q67 z.f q68) => have q83 := (fun (q70 : Reidx q67) (q71 : (i : ShelfModel.Sample) → Shape (q68 (q70.run i)).g)
                       (q72 : Rep q70.stage a.val q71) => have q81 := (fun (q73 : Reidx q70.stage) (q74 : (i : ShelfModel.Sample) → Shape (q68 (q70.run (q73.run i))).g) (q75 : Rep q73.stage b.val q74) =>
                       have q76 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q68 (q70.run (q73.run i))) (@Transfer.Prog.models_empty q73.stage) (Rep.reidx (Rep.reidx q69 q70) q73) :);
                       have q77 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q71 (q73.run i)) q76 (@Rep.reidx _ q8 _ a.val q71 q72 q73) :); have q78 := (Transfer.Prog.models_push _ (fun ρ =>
                       Shape ρ.1.2.g) q8 _ b.val _ q74 q77 q75 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q78 :); have q80 := (@Transfer.Prog.fits q73.stage
                       ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (fun ρ => 0) q52 q17 (fun i => ⟨⟨⟨PUnit.unit, q68 (q70.run (q73.run i))⟩, q71 (q73.run i)⟩, q74 i⟩) q78 q79 :);
                       (Transfer.doneBase q73.stage _ q80 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _)
                       (@Rep.reidx q67 q4 _ z.f q68 q69 q70))) q81 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q67 _ _ _ _ (@Transfer.Prog.models_push q67 (PUnit.{1}) _ q4 _ z.f _ q68
                       (@Transfer.Prog.models_empty q67) q69)) q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67 (Type 2) Frame) q85 :)
                     have q103 := fun (q1 : ShelfModel.Stage) => have q101 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q99 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Shape (q2 (q5.run i)).g)
                       (q7 : Rep q5.stage a.val q6) => have q97 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q9.run i))).g) (q11 : Rep q9.stage b.val q10) => have q12 := (Transfer.Prog.models_push _
                       (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _
                       (fun i => q6 (q9.run i)) q12 (@Rep.reidx _ q8 _ a.val q6 q7 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ q10 q13 q11 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
                       Shape.Hom ρ.1.2 ρ.2) _ _ q14 :); have q91 := (fun (q16 : Obj.El q17) (q18 : Reidx q9.stage) (q19 : (i : ShelfModel.Sample) → Shape.Hom (q6 (q9.run (q18.run i))) (q10 (q18.run i))) (q20 : Rep q18.stage q16 q19) =>
                       have q62 := (fun (q21 : ShelfModel.Stage) => have q60 := (fun (q22 : ShelfModel.Sample → Frame) (q23 : Rep q21 z.f q22) => have q58 := (fun (q24 : Reidx q21) (q25 : (i : ShelfModel.Sample) → Shape (q22 (q24.run i)).g)
                       (q26 : Rep q24.stage a.val q25) => have q56 := (fun (q27 : Reidx q24.stage) (q28 : (i : ShelfModel.Sample) → Shape (q22 (q24.run (q27.run i))).g) (q29 : Rep q27.stage b.val q28) =>
                       have q30 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q22 (q24.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q23 q24) q27) :);
                       have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q25 (q27.run i)) q30 (@Rep.reidx _ q8 _ a.val q25 q26 q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
                       Shape ρ.1.2.g) q8 _ b.val _ q28 q31 q29 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q32 :); have q55 := (fun (q34 : Reidx q27.stage) (q35 : (i : ShelfModel.Sample) → Shape.Hom (q25
                       (q27.run (q34.run i))) (q28 (q34.run i))) (q36 : Rep q34.stage q16 q35) => have q37 := (Rep.reidx (Rep.reidx (Rep.reidx q23 q24) q27) q34 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
                       (fun i => q22 (q24.run (q27.run (q34.run i)))) (@Transfer.Prog.models_empty q34.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q25 (q27.run (q34.run i))) q38
                       (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q25 q26 q27) q34) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q28 (q34.run i)) q39 (Rep.reidx q29 q34) :);
                       have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q40 :); have q54 := (fun (q42 : Reidx q34.stage) (q43 : (i : ShelfModel.Sample) → Shape.Hom (q25 (q27.run (q34.run (q42.run i)))) (q28
                       (q34.run (q42.run i)))) (q44 : @Rep q42.stage q17 (fun i => Shape.Hom (q25 (q27.run (q34.run (q42.run i)))) (q28 (q34.run (q42.run i)))) 0 q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
                       (fun i => q22 (q24.run (q27.run (q34.run (q42.run i))))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx q37 q42) :); have q46 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _
                       (@Rep.reidx _ q8 _ a.val q25 q26 q27) q34) q42 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q25 (q27.run (q34.run (q42.run i)))) q45 q46 :);
                       have q48 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q28 (q34.run (q42.run i))) q47 (@Rep.reidx _ q8 _ b.val _ (Rep.reidx q29 q34) q42) :); have q49 := (Transfer.Prog.models_push _
                       (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 _ q16 _ (fun i => q35 (q42.run i)) q48 (@Rep.reidx _ q17 _ q16 q35 q36 q42) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q17 _ 0 _ q43 q49 q44 :);
                       have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q48 :); have q53 := (@Transfer.Prog.fits q42.stage
                       ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) × Shape.Hom ρ.1.1.2 ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push
                       ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q17 (Transfer.Prog.push
                       ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 q52 q16) 0) q17 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q22 (q24.run (q27.run (q34.run (q42.run i))))⟩, q25 (q27.run (q34.run
                       (q42.run i)))⟩, q28 (q34.run (q42.run i))⟩, q35 (q42.run i)⟩, q43 i⟩) q50 q51 :); (Transfer.doneBase q42.stage _ q53 :) :); (Transfer.discharge _ _ q17 _ _ q41 q54 :) :); (Transfer.discharge _ _ q17 _ _ q33 q55 :) :);
                       (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q21 q4 _ z.f q22 q23 q24))) q56 :) :);
                       (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q21 _ _ _ _ (@Transfer.Prog.models_push q21 (PUnit.{1}) _ q4 _ z.f _ q22 (@Transfer.Prog.models_empty q21) q23)) q58 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 2) Frame) q60 :) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q18.run i))))
                       (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q18) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q9.run (q18.run i))) q63
                       (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q6 q7 q9) q18) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10 (q18.run i)) q64 (Rep.reidx q11 q18) :);
                       have q66 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 _ q16 _ q19 q65 q20 :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q87) _ q65 :);
                       have q89 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q17 _ 0 _ (fun i => 0) q66 q88 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ q89 :);
                       (Transfer.tr_eq _ _ _ _ _ _ q90 q20 :) :); have q92 := (@Transfer.tr_all q9.stage q17 (fun i => Shape.Hom (q6 (q9.run i)) (q10 i)) (fun a_1 => a_1 + 0 = a_1) (fun i a => a + 0 = a) q15 q91 :); have q95 := (fun
                       (q93 : ShelfModel.Sample) => q0 (q2 (q5.run (q9.run q93))) (q6 (q9.run q93)) (q10 q93) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q92 q95) :) :); (Transfer.discharge _ _ q8 _ _
                       (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q97 :) :); (Transfer.discharge _ _ q8 _ _
                       (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q99 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q101 :)
                     exact Transfer.doneClose _ _ q103); intro capture capture capture); exact add_zero
  add_assoc := by (suffices q0 : ∀ (capture : Frame) (capture_1 capture_2 : Shape capture.g) (a b c : Shape.Hom capture_1 capture_2), a + b + c = a + (b + c) from (by
                      set_option backward.isDefEq.respectTransparency false in
                      let q4 := fixed Frame
                      let q8 := shapes z
                      let q17 := Map z a b
                      let q70 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                        Frame) q4 Transfer.Prog.empty z.f) a.val) b.val
                      have q234 := fun (q1 : ShelfModel.Stage) => have q232 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q230 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Shape (q2 (q5.run i)).g)
                        (q7 : Rep q5.stage a.val q6) => have q228 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q9.run i))).g) (q11 : Rep q9.stage b.val q10) => have q12 := (Transfer.Prog.models_push _
                        (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _
                        (fun i => q6 (q9.run i)) q12 (@Rep.reidx _ q8 _ a.val q6 q7 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ q10 q13 q11 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
                        Shape.Hom ρ.1.2 ρ.2) _ _ q14 :); have q222 : (∀ (q16 : Obj.El q17) (q18 : Reidx q9.stage) (q19 : (i : ShelfModel.Sample) → Shape.Hom (q6 (q9.run (q18.run i))) (q10
                                                           (q18.run i))), Rep q18.stage q16 q19 → Transfer.Tr q18.stage (∀ (x c : Obj.El q17), q16 + x + c = q16 + (x + c)) fun i => ∀ (y c : Shape.Hom (q6 (q9.run (q18.run i))) (q10
                                                           (q18.run i))), q19 i + y + c = q19 i + (y + c)) := (fun (q16 : Obj.El q17) (q18 : Reidx q9.stage) (q19 : (i : ShelfModel.Sample) → Shape.Hom (q6 (q9.run (q18.run i))) (q10
                        (q18.run i))) (q20 : Rep q18.stage q16 q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx
                        (Rep.reidx (Rep.reidx q3 q5) q9) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q9.run (q18.run i))) q21 (@Rep.reidx _ q8 _ a.val _
                        (@Rep.reidx _ q8 _ a.val q6 q7 q9) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10 (q18.run i)) q22 (Rep.reidx q11 q18) :);
                        have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q23 :); let q116 := (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
                        Shape.Hom ρ.1.2 ρ.2) q17 q70 q16 :); have q220 := (fun (q25 : Obj.El q17) (q26 : Reidx q18.stage) (q27 : (i : ShelfModel.Sample) → Shape.Hom (q6 (q9.run (q18.run (q26.run i)))) (q10 (q18.run (q26.run i))))
                        (q28 : Rep q26.stage q25 q27) => have q29 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q18) q26 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run
                        (q18.run (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q29 :); have q31 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q6 q7 q9) q18) q26 :); have q32 := (Transfer.Prog.models_push _
                        (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q9.run (q18.run (q26.run i)))) q30 q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10 (q18.run (q26.run i))) q32
                        (@Rep.reidx _ q8 _ b.val _ (Rep.reidx q11 q18) q26) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q33 :); have q126 := (fun (q85 : ShelfModel.Stage) => have q124 := (fun
                        (q86 : ShelfModel.Sample → Frame) (q87 : Rep q85 z.f q86) => have q122 := (fun (q88 : Reidx q85) (q89 : (i : ShelfModel.Sample) → Shape (q86 (q88.run i)).g) (q90 : Rep q88.stage a.val q89) => have q120 := (fun
                        (q91 : Reidx q88.stage) (q92 : (i : ShelfModel.Sample) → Shape (q86 (q88.run (q91.run i))).g) (q93 : Rep q91.stage b.val q92) => have q94 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q86
                        (q88.run (q91.run i))) (@Transfer.Prog.models_empty q91.stage) (Rep.reidx (Rep.reidx q87 q88) q91) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q89 (q91.run i)) q94
                        (@Rep.reidx _ q8 _ a.val q89 q90 q91) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ q92 q95 q93 :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ =>
                        Shape.Hom ρ.1.2 ρ.2) _ _ q96 :); have q119 := (fun (q98 : Reidx q91.stage) (q99 : (i : ShelfModel.Sample) → Shape.Hom (q89 (q91.run (q98.run i))) (q92 (q98.run i))) (q100 : Rep q98.stage q16 q99) =>
                        have q101 := (Rep.reidx (Rep.reidx (Rep.reidx q87 q88) q91) q98 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q86 (q88.run (q91.run (q98.run i))))
                        (@Transfer.Prog.models_empty q98.stage) q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q89 (q91.run (q98.run i))) q102 (@Rep.reidx _ q8 _ a.val _
                        (@Rep.reidx _ q8 _ a.val q89 q90 q91) q98) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q92 (q98.run i)) q103 (Rep.reidx q93 q98) :);
                        have q105 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q104 :); have q118 := (fun (q106 : Reidx q98.stage) (q107 : (i : ShelfModel.Sample) → Shape.Hom (q89 (q91.run (q98.run (q106.run i))))
                        (q92 (q98.run (q106.run i)))) (q108 : Rep q106.stage q25 q107) => have q109 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q86 (q88.run (q91.run (q98.run (q106.run i)))))
                        (@Transfer.Prog.models_empty q106.stage) (Rep.reidx q101 q106) :); have q110 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q89 q90 q91) q98) q106 :); have q111 := (Transfer.Prog.models_push _
                        (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q89 (q91.run (q98.run (q106.run i)))) q109 q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q92 (q98.run
                        (q106.run i))) q111 (@Rep.reidx _ q8 _ b.val _ (Rep.reidx q93 q98) q106) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 _ q16 _ (fun i => q99 (q106.run i)) q112
                        (@Rep.reidx _ q17 _ q16 q99 q100 q106) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q17 _ q25 _ q107 q113 q108 :); have q115 := (Transfer.Prog.rep_readType _ (fun ρ =>
                        Shape.Hom ρ.1.2 ρ.2) _ _ q112 :); have q117 := (@Transfer.Prog.fits q106.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) × Shape.Hom ρ.1.1.2 ρ.1.2) (fun ρ =>
                        Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ =>
                        Shape.Hom ρ.1.1.2 ρ.1.2) q17 q116 q25) q17 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q86 (q88.run (q91.run (q98.run (q106.run i))))⟩, q89 (q91.run (q98.run (q106.run i)))⟩, q92 (q98.run (q106.run i))⟩, q99
                        (q106.run i)⟩, q107 i⟩) q114 q115 :); (Transfer.doneBase q106.stage _ q117 :) :); (Transfer.discharge _ _ q17 _ _ q105 q118 :) :); (Transfer.discharge _ _ q17 _ _ q97 q119 :) :); (Transfer.discharge _ _ q8 _ _
                        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q85 q4 _ z.f q86 q87 q88))) q120 :) :); (Transfer.discharge _ _ q8 _ _
                        (@Transfer.Prog.rep_readType q85 _ _ _ _ (@Transfer.Prog.models_push q85 (PUnit.{1}) _ q4 _ z.f _ q86 (@Transfer.Prog.models_empty q85) q87)) q122 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q85
                        (Type 2) Frame) q124 :) :); have q218 := (fun (q35 : Obj.El q17) (q36 : Reidx q26.stage) (q37 : (i : ShelfModel.Sample) → Shape.Hom (q6 (q9.run (q18.run (q26.run (q36.run i))))) (q10 (q18.run (q26.run (q36.run i)))))
                        (q38 : Rep q36.stage q35 q37) => have q80 := (fun (q39 : ShelfModel.Stage) => have q78 := (fun (q40 : ShelfModel.Sample → Frame) (q41 : Rep q39 z.f q40) => have q76 := (fun (q42 : Reidx q39)
                        (q43 : (i : ShelfModel.Sample) → Shape (q40 (q42.run i)).g) (q44 : Rep q42.stage a.val q43) => have q74 := (fun (q45 : Reidx q42.stage) (q46 : (i : ShelfModel.Sample) → Shape (q40 (q42.run (q45.run i))).g)
                        (q47 : Rep q45.stage b.val q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q40 (q42.run (q45.run i))) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx
                        (Rep.reidx q41 q42) q45) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q43 (q45.run i)) q48 (@Rep.reidx _ q8 _ a.val q43 q44 q45) :);
                        have q50 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ q46 q49 q47 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q50 :); have q73 := (fun
                        (q52 : Reidx q45.stage) (q53 : (i : ShelfModel.Sample) → Shape.Hom (q43 (q45.run (q52.run i))) (q46 (q52.run i))) (q54 : Rep q52.stage (q16 + q25) q53) => have q55 := (Rep.reidx (Rep.reidx
                        (Rep.reidx q41 q42) q45) q52 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q40 (q42.run (q45.run (q52.run i)))) (@Transfer.Prog.models_empty q52.stage) q55 :);
                        have q57 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q43 (q45.run (q52.run i))) q56 (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q43 q44 q45) q52) :);
                        have q58 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q46 (q52.run i)) q57 (Rep.reidx q47 q52) :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ =>
                        Shape.Hom ρ.1.2 ρ.2) _ _ q58 :); have q72 := (fun (q60 : Reidx q52.stage) (q61 : (i : ShelfModel.Sample) → Shape.Hom (q43 (q45.run (q52.run (q60.run i)))) (q46 (q52.run (q60.run i)))) (q62 : Rep q60.stage q35 q61) =>
                        have q63 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q40 (q42.run (q45.run (q52.run (q60.run i))))) (@Transfer.Prog.models_empty q60.stage) (Rep.reidx q55 q60) :); have q64 := (Rep.reidx
                        (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q43 q44 q45) q52) q60 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q43 (q45.run (q52.run (q60.run i)))) q63 q64 :);
                        have q66 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q46 (q52.run (q60.run i))) q65 (@Rep.reidx _ q8 _ b.val _ (Rep.reidx q47 q52) q60) :); have q67 := (Transfer.Prog.models_push _
                        (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 _ (q16 + q25) _ (fun i => q53 (q60.run i)) q66 (@Rep.reidx _ q17 _ _ q53 q54 q60) :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
                        Shape.Hom ρ.1.1.2 ρ.1.2) q17 _ q35 _ q61 q67 q62 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q66 :); have q71 := (@Transfer.Prog.fits q60.stage
                        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) × Shape.Hom ρ.1.1.2 ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push
                        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q17 (Transfer.Prog.push
                        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 q70 (q16 + q25)) q35) q17 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q40 (q42.run (q45.run (q52.run (q60.run i))))⟩, q43 (q45.run
                        (q52.run (q60.run i)))⟩, q46 (q52.run (q60.run i))⟩, q53 (q60.run i)⟩, q61 i⟩) q68 q69 :); (Transfer.doneBase q60.stage _ q71 :) :); (Transfer.discharge _ _ q17 _ _ q59 q72 :) :);
                        (Transfer.discharge _ _ q17 _ _ q51 q73 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _)
                        (@Rep.reidx q39 q4 _ z.f q40 q41 q42))) q74 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q39 _ _ _ _ (@Transfer.Prog.models_push q39 (PUnit.{1}) _ q4 _ z.f _ q40
                        (@Transfer.Prog.models_empty q39) q41)) q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 (Type 2) Frame) q78 :) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2
                        (q5.run (q9.run (q18.run (q26.run (q36.run i)))))) (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ q4 _ z.f _ q29 q36) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i =>
                        q6 (q9.run (q18.run (q26.run (q36.run i))))) q81 (Rep.reidx q31 q36) :); have q83 := (Rep.reidx (@Rep.reidx _ q8 _ b.val _ (Rep.reidx q11 q18) q26) q36 :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
                        Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10 (q18.run (q26.run (q36.run i)))) q82 q83 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 _ q16 _ (fun i => q19 (q26.run (q36.run i))) q84
                        (@Rep.reidx _ q17 _ q16 _ (@Rep.reidx _ q17 _ q16 q19 q20 q26) q36) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q17 _ q25 _ (fun i => q27 (q36.run i)) q127 (Rep.reidx q28 q36) :);
                        have q129 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q126) _ q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 _ (q16 + q25) _ (fun i => q19 (q26.run
                        (q36.run i)) + q27 (q36.run i)) q84 q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q17 _ q35 _ q37 q130 q38 :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _
                        (Transfer.doneClose _ _ q80) _ q131 :); have q173 := (fun (q133 : ShelfModel.Stage) => have q171 := (fun (q134 : ShelfModel.Sample → Frame) (q135 : Rep q133 z.f q134) => have q169 := (fun (q136 : Reidx q133)
                        (q137 : (i : ShelfModel.Sample) → Shape (q134 (q136.run i)).g) (q138 : Rep q136.stage a.val q137) => have q167 := (fun (q139 : Reidx q136.stage) (q140 : (i : ShelfModel.Sample) → Shape (q134 (q136.run
                        (q139.run i))).g) (q141 : Rep q139.stage b.val q140) => have q142 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q134 (q136.run (q139.run i))) (@Transfer.Prog.models_empty q139.stage)
                        (Rep.reidx (Rep.reidx q135 q136) q139) :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q137 (q139.run i)) q142 (@Rep.reidx _ q8 _ a.val q137 q138 q139) :);
                        have q144 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ q140 q143 q141 :); have q145 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q144 :); have q166 := (fun
                        (q146 : Reidx q139.stage) (q147 : (i : ShelfModel.Sample) → Shape.Hom (q137 (q139.run (q146.run i))) (q140 (q146.run i))) (q148 : Rep q146.stage q16 q147) => have q149 := (Rep.reidx (Rep.reidx
                        (Rep.reidx q135 q136) q139) q146 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q134 (q136.run (q139.run (q146.run i)))) (@Transfer.Prog.models_empty q146.stage) q149 :);
                        have q151 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q137 (q139.run (q146.run i))) q150 (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q137 q138 q139) q146) :);
                        have q152 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q140 (q146.run i)) q151 (Rep.reidx q141 q146) :); have q153 := (Transfer.Prog.rep_readType _ (fun ρ =>
                        Shape.Hom ρ.1.2 ρ.2) _ _ q152 :); have q165 := (fun (q154 : Reidx q146.stage) (q155 : (i : ShelfModel.Sample) → Shape.Hom (q137 (q139.run (q146.run (q154.run i)))) (q140 (q146.run (q154.run i))))
                        (q156 : Rep q154.stage (q25 + q35) q155) => have q157 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q134 (q136.run (q139.run (q146.run (q154.run i))))) (@Transfer.Prog.models_empty q154.stage)
                        (Rep.reidx q149 q154) :); have q158 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q137 q138 q139) q146) q154 :); have q159 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _
                        (fun i => q137 (q139.run (q146.run (q154.run i)))) q157 q158 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q140 (q146.run (q154.run i))) q159 (@Rep.reidx _ q8 _ b.val _
                        (Rep.reidx q141 q146) q154) :); have q161 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 _ q16 _ (fun i => q147 (q154.run i)) q160 (@Rep.reidx _ q17 _ q16 q147 q148 q154) :);
                        have q162 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q17 _ (q25 + q35) _ q155 q161 q156 :); have q163 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q160 :);
                        have q164 := (@Transfer.Prog.fits q154.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) × Shape.Hom ρ.1.1.2 ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2)
                        (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q17 q116 (q25 + q35)) q17 (fun i =>
                        ⟨⟨⟨⟨⟨PUnit.unit, q134 (q136.run (q139.run (q146.run (q154.run i))))⟩, q137 (q139.run (q146.run (q154.run i)))⟩, q140 (q146.run (q154.run i))⟩, q147 (q154.run i)⟩, q155 i⟩) q162 q163 :);
                        (Transfer.doneBase q154.stage _ q164 :) :); (Transfer.discharge _ _ q17 _ _ q153 q165 :) :); (Transfer.discharge _ _ q17 _ _ q145 q166 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q133 q4 _ z.f q134 q135 q136))) q167 :) :); (Transfer.discharge _ _ q8 _ _
                        (@Transfer.Prog.rep_readType q133 _ _ _ _ (@Transfer.Prog.models_push q133 (PUnit.{1}) _ q4 _ z.f _ q134 (@Transfer.Prog.models_empty q133) q135)) q169 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q133
                        (Type 2) Frame) q171 :) :); have q214 := (fun (q174 : ShelfModel.Stage) => have q212 := (fun (q175 : ShelfModel.Sample → Frame) (q176 : Rep q174 z.f q175) => have q210 := (fun (q177 : Reidx q174)
                        (q178 : (i : ShelfModel.Sample) → Shape (q175 (q177.run i)).g) (q179 : Rep q177.stage a.val q178) => have q208 := (fun (q180 : Reidx q177.stage) (q181 : (i : ShelfModel.Sample) → Shape (q175 (q177.run
                        (q180.run i))).g) (q182 : Rep q180.stage b.val q181) => have q183 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q175 (q177.run (q180.run i))) (@Transfer.Prog.models_empty q180.stage)
                        (Rep.reidx (Rep.reidx q176 q177) q180) :); have q184 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q178 (q180.run i)) q183 (@Rep.reidx _ q8 _ a.val q178 q179 q180) :);
                        have q185 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ q181 q184 q182 :); have q186 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q185 :); have q207 := (fun
                        (q187 : Reidx q180.stage) (q188 : (i : ShelfModel.Sample) → Shape.Hom (q178 (q180.run (q187.run i))) (q181 (q187.run i))) (q189 : Rep q187.stage q25 q188) => have q190 := (Rep.reidx (Rep.reidx
                        (Rep.reidx q176 q177) q180) q187 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q175 (q177.run (q180.run (q187.run i)))) (@Transfer.Prog.models_empty q187.stage) q190 :);
                        have q192 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q178 (q180.run (q187.run i))) q191 (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q178 q179 q180) q187) :);
                        have q193 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q181 (q187.run i)) q192 (Rep.reidx q182 q187) :); have q194 := (Transfer.Prog.rep_readType _ (fun ρ =>
                        Shape.Hom ρ.1.2 ρ.2) _ _ q193 :); have q206 := (fun (q195 : Reidx q187.stage) (q196 : (i : ShelfModel.Sample) → Shape.Hom (q178 (q180.run (q187.run (q195.run i)))) (q181 (q187.run (q195.run i))))
                        (q197 : Rep q195.stage q35 q196) => have q198 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q175 (q177.run (q180.run (q187.run (q195.run i))))) (@Transfer.Prog.models_empty q195.stage)
                        (Rep.reidx q190 q195) :); have q199 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q178 q179 q180) q187) q195 :); have q200 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _
                        (fun i => q178 (q180.run (q187.run (q195.run i)))) q198 q199 :); have q201 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q181 (q187.run (q195.run i))) q200 (@Rep.reidx _ q8 _ b.val _
                        (Rep.reidx q182 q187) q195) :); have q202 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 _ q25 _ (fun i => q188 (q195.run i)) q201 (@Rep.reidx _ q17 _ q25 q188 q189 q195) :);
                        have q203 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q17 _ q35 _ q196 q202 q197 :); have q204 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q201 :);
                        have q205 := (@Transfer.Prog.fits q195.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) × Shape.Hom ρ.1.1.2 ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2)
                        (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q17 (Transfer.Prog.push
                        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 q70 q25) q35) q17 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q175 (q177.run (q180.run (q187.run (q195.run i))))⟩, q178 (q180.run
                        (q187.run (q195.run i)))⟩, q181 (q187.run (q195.run i))⟩, q188 (q195.run i)⟩, q196 i⟩) q203 q204 :); (Transfer.doneBase q195.stage _ q205 :) :); (Transfer.discharge _ _ q17 _ _ q194 q206 :) :);
                        (Transfer.discharge _ _ q17 _ _ q186 q207 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _)
                        (@Rep.reidx q174 q4 _ z.f q175 q176 q177))) q208 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q174 _ _ _ _ (@Transfer.Prog.models_push q174 (PUnit.{1}) _ q4 _ z.f _ q175
                        (@Transfer.Prog.models_empty q174) q176)) q210 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q174 (Type 2) Frame) q212 :) :); have q215 := (Transfer.Prog.rep_read _ _ _ _ _
                        (Transfer.doneClose _ _ q214) _ (@Transfer.Prog.models_push _ _ _ q17 _ q35 _ q37 (@Transfer.Prog.models_push _ _ _ q17 q70 q25 _ _ q84 (Rep.reidx q28 q36)) q38) :); have q216 := (Transfer.Prog.models_push _
                        (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q17 _ (q25 + q35) _ (fun i => q27 (q36.run i) + q37 i) q127 q215 :); have q217 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q173) _ q216 :);
                        (Transfer.tr_eq _ _ _ _ _ _ q132 q217 :) :); (@Transfer.tr_all q26.stage q17 (fun i => Shape.Hom (q6 (q9.run (q18.run (q26.run i)))) (q10 (q18.run (q26.run i)))) (fun c => q16 + q25 + c = q16 + (q25 + c)) (fun i c =>
                        q19 (q26.run i) + q27 i + c = q19 (q26.run i) + (q27 i + c)) q34 q218 :) :); (Transfer.tr_all q17 _ (fun b_1 => ∀ (c : Obj.El q17), q16 + b_1 + c = q16 + (b_1 + c)) (fun i b => ∀ (c : Shape.Hom (q6 (q9.run
                        (q18.run i))) (q10 (q18.run i))), q19 i + b + c = q19 i + (b + c)) q24 q220 :) :); have q223 := (Transfer.tr_all q17 _ (fun a_1 => ∀ (b_1 c : Obj.El q17), a_1 + b_1 + c = a_1 + (b_1 + c)) (fun i a =>
                        ∀ (b c : Shape.Hom (q6 (q9.run i)) (q10 i)), a + b + c = a + (b + c)) q15 q222 :); have q226 := (fun (q224 : ShelfModel.Sample) => q0 (q2 (q5.run (q9.run q224))) (q6 (q9.run q224)) (q10 q224) :);
                        (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q223 q226) :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
                        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q228 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2
                        (@Transfer.Prog.models_empty q1) q3)) q230 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q232 :)
                      exact Transfer.doneClose _ _ q234); intro capture capture capture); exact add_assoc
  add_comm := by (suffices q0 : ∀ (capture : Frame) (capture_1 capture_2 : Shape capture.g) (a b : Shape.Hom capture_1 capture_2), a + b = b + a from (by
                     set_option backward.isDefEq.respectTransparency false in
                     let q4 := fixed Frame
                     let q8 := shapes z
                     let q17 := Map z a b
                     let q60 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                       Frame) q4 Transfer.Prog.empty z.f) a.val) b.val
                     have q135 := fun (q1 : ShelfModel.Stage) => have q133 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q131 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Shape (q2 (q5.run i)).g)
                       (q7 : Rep q5.stage a.val q6) => have q129 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q9.run i))).g) (q11 : Rep q9.stage b.val q10) => have q12 := (Transfer.Prog.models_push _
                       (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _
                       (fun i => q6 (q9.run i)) q12 (@Rep.reidx _ q8 _ a.val q6 q7 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ q10 q13 q11 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
                       Shape.Hom ρ.1.2 ρ.2) _ _ q14 :); have q123 := (fun (q16 : Obj.El q17) (q18 : Reidx q9.stage) (q19 : (i : ShelfModel.Sample) → Shape.Hom (q6 (q9.run (q18.run i))) (q10 (q18.run i))) (q20 : Rep q18.stage q16 q19) =>
                       have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q18) :);
                       have q22 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q9.run (q18.run i))) q21 (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q6 q7 q9) q18) :);
                       have q23 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10 (q18.run i)) q22 (Rep.reidx q11 q18) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ =>
                       Shape.Hom ρ.1.2 ρ.2) _ _ q23 :); have q121 := (fun (q25 : Obj.El q17) (q26 : Reidx q18.stage) (q27 : (i : ShelfModel.Sample) → Shape.Hom (q6 (q9.run (q18.run (q26.run i)))) (q10 (q18.run (q26.run i))))
                       (q28 : Rep q26.stage q25 q27) => have q70 := (fun (q29 : ShelfModel.Stage) => have q68 := (fun (q30 : ShelfModel.Sample → Frame) (q31 : Rep q29 z.f q30) => have q66 := (fun (q32 : Reidx q29)
                       (q33 : (i : ShelfModel.Sample) → Shape (q30 (q32.run i)).g) (q34 : Rep q32.stage a.val q33) => have q64 := (fun (q35 : Reidx q32.stage) (q36 : (i : ShelfModel.Sample) → Shape (q30 (q32.run (q35.run i))).g)
                       (q37 : Rep q35.stage b.val q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q30 (q32.run (q35.run i))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx
                       (Rep.reidx q31 q32) q35) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q33 (q35.run i)) q38 (@Rep.reidx _ q8 _ a.val q33 q34 q35) :);
                       have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ q36 q39 q37 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q40 :); have q63 := (fun
                       (q42 : Reidx q35.stage) (q43 : (i : ShelfModel.Sample) → Shape.Hom (q33 (q35.run (q42.run i))) (q36 (q42.run i))) (q44 : Rep q42.stage q16 q43) => have q45 := (Rep.reidx (Rep.reidx (Rep.reidx q31 q32) q35) q42 :);
                       have q46 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q30 (q32.run (q35.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
                       Shape ρ.2.g) q8 _ a.val _ (fun i => q33 (q35.run (q42.run i))) q46 (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q33 q34 q35) q42) :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
                       Shape ρ.1.2.g) q8 _ b.val _ (fun i => q36 (q42.run i)) q47 (Rep.reidx q37 q42) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q48 :); have q62 := (fun (q50 : Reidx q42.stage)
                       (q51 : (i : ShelfModel.Sample) → Shape.Hom (q33 (q35.run (q42.run (q50.run i)))) (q36 (q42.run (q50.run i)))) (q52 : Rep q50.stage q25 q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
                       (fun i => q30 (q32.run (q35.run (q42.run (q50.run i))))) (@Transfer.Prog.models_empty q50.stage) (Rep.reidx q45 q50) :); have q54 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _
                       (@Rep.reidx _ q8 _ a.val q33 q34 q35) q42) q50 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q33 (q35.run (q42.run (q50.run i)))) q53 q54 :);
                       have q56 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q36 (q42.run (q50.run i))) q55 (@Rep.reidx _ q8 _ b.val _ (Rep.reidx q37 q42) q50) :); have q57 := (Transfer.Prog.models_push _
                       (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 _ q16 _ (fun i => q43 (q50.run i)) q56 (@Rep.reidx _ q17 _ q16 q43 q44 q50) :); have q58 := (Transfer.Prog.models_push _ (fun ρ =>
                       Shape.Hom ρ.1.1.2 ρ.1.2) q17 _ q25 _ q51 q57 q52 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q56 :); have q61 := (@Transfer.Prog.fits q50.stage
                       ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) × Shape.Hom ρ.1.1.2 ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push
                       ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q17 (Transfer.Prog.push
                       ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 q60 q16) q25) q17 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q30 (q32.run (q35.run (q42.run (q50.run i))))⟩, q33 (q35.run (q42.run
                       (q50.run i)))⟩, q36 (q42.run (q50.run i))⟩, q43 (q50.run i)⟩, q51 i⟩) q58 q59 :); (Transfer.doneBase q50.stage _ q61 :) :); (Transfer.discharge _ _ q17 _ _ q49 q62 :) :); (Transfer.discharge _ _ q17 _ _ q41 q63 :) :);
                       (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q29 q4 _ z.f q30 q31 q32))) q64 :) :);
                       (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q29 _ _ _ _ (@Transfer.Prog.models_push q29 (PUnit.{1}) _ q4 _ z.f _ q30 (@Transfer.Prog.models_empty q29) q31)) q66 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type 2) Frame) q68 :) :); have q71 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q18) q26 :); have q72 := (Transfer.Prog.models_push _ (fun ρ =>
                       Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q18.run (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q71 :); have q73 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q6 q7 q9) q18) q26 :);
                       have q74 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q9.run (q18.run (q26.run i)))) q72 q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _
                       (fun i => q10 (q18.run (q26.run i))) q74 (@Rep.reidx _ q8 _ b.val _ (Rep.reidx q11 q18) q26) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 _ q16 _ (fun i => q19 (q26.run i)) q75
                       (@Rep.reidx _ q17 _ q16 q19 q20 q26) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q17 _ q25 _ q27 q76 q28 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _
                       (Transfer.doneClose _ _ q70) _ q77 :); have q119 := (fun (q79 : ShelfModel.Stage) => have q117 := (fun (q80 : ShelfModel.Sample → Frame) (q81 : Rep q79 z.f q80) => have q115 := (fun (q82 : Reidx q79)
                       (q83 : (i : ShelfModel.Sample) → Shape (q80 (q82.run i)).g) (q84 : Rep q82.stage a.val q83) => have q113 := (fun (q85 : Reidx q82.stage) (q86 : (i : ShelfModel.Sample) → Shape (q80 (q82.run (q85.run i))).g)
                       (q87 : Rep q85.stage b.val q86) => have q88 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q80 (q82.run (q85.run i))) (@Transfer.Prog.models_empty q85.stage) (Rep.reidx
                       (Rep.reidx q81 q82) q85) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q83 (q85.run i)) q88 (@Rep.reidx _ q8 _ a.val q83 q84 q85) :);
                       have q90 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ q86 q89 q87 :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q90 :); have q112 := (fun
                       (q92 : Reidx q85.stage) (q93 : (i : ShelfModel.Sample) → Shape.Hom (q83 (q85.run (q92.run i))) (q86 (q92.run i))) (q94 : Rep q92.stage q25 q93) => have q95 := (Rep.reidx (Rep.reidx (Rep.reidx q81 q82) q85) q92 :);
                       have q96 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q80 (q82.run (q85.run (q92.run i)))) (@Transfer.Prog.models_empty q92.stage) q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ =>
                       Shape ρ.2.g) q8 _ a.val _ (fun i => q83 (q85.run (q92.run i))) q96 (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q83 q84 q85) q92) :); have q98 := (Transfer.Prog.models_push _ (fun ρ =>
                       Shape ρ.1.2.g) q8 _ b.val _ (fun i => q86 (q92.run i)) q97 (Rep.reidx q87 q92) :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q98 :); have q111 := (fun (q100 : Reidx q92.stage)
                       (q101 : (i : ShelfModel.Sample) → Shape.Hom (q83 (q85.run (q92.run (q100.run i)))) (q86 (q92.run (q100.run i)))) (q102 : Rep q100.stage q16 q101) => have q103 := (Transfer.Prog.models_push _ (fun ρ =>
                       Frame) q4 _ z.f _ (fun i => q80 (q82.run (q85.run (q92.run (q100.run i))))) (@Transfer.Prog.models_empty q100.stage) (Rep.reidx q95 q100) :); have q104 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _
                       (@Rep.reidx _ q8 _ a.val q83 q84 q85) q92) q100 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q83 (q85.run (q92.run (q100.run i)))) q103 q104 :);
                       have q106 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q86 (q92.run (q100.run i))) q105 (@Rep.reidx _ q8 _ b.val _ (Rep.reidx q87 q92) q100) :);
                       have q107 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 _ q25 _ (fun i => q93 (q100.run i)) q106 (@Rep.reidx _ q17 _ q25 q93 q94 q100) :); have q108 := (Transfer.Prog.models_push _ (fun ρ =>
                       Shape.Hom ρ.1.1.2 ρ.1.2) q17 _ q16 _ q101 q107 q102 :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q106 :); have q110 := (@Transfer.Prog.fits q100.stage
                       ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) × Shape.Hom ρ.1.1.2 ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push
                       ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q17 (Transfer.Prog.push
                       ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 q60 q25) q16) q17 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q80 (q82.run (q85.run (q92.run (q100.run i))))⟩, q83 (q85.run
                       (q92.run (q100.run i)))⟩, q86 (q92.run (q100.run i))⟩, q93 (q100.run i)⟩, q101 i⟩) q108 q109 :); (Transfer.doneBase q100.stage _ q110 :) :); (Transfer.discharge _ _ q17 _ _ q99 q111 :) :);
                       (Transfer.discharge _ _ q17 _ _ q91 q112 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _)
                       (@Rep.reidx q79 q4 _ z.f q80 q81 q82))) q113 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q79 _ _ _ _ (@Transfer.Prog.models_push q79 (PUnit.{1}) _ q4 _ z.f _ q80
                       (@Transfer.Prog.models_empty q79) q81)) q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q79 (Type 2) Frame) q117 :) :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q119) _
                       (@Transfer.Prog.models_push _ _ _ q17 _ q16 _ _ (@Transfer.Prog.models_push _ _ _ q17 q60 q25 _ q27 q75 q28) (@Rep.reidx _ q17 _ q16 q19 q20 q26)) :); (Transfer.tr_eq _ _ _ _ _ _ q78 q120 :) :);
                       (@Transfer.tr_all q18.stage q17 (fun i => Shape.Hom (q6 (q9.run (q18.run i))) (q10 (q18.run i))) (fun b_1 => q16 + b_1 = b_1 + q16) (fun i b => q19 i + b = b + q19 i) q24 q121 :) :);
                       have q124 := (Transfer.tr_all q17 _ (fun a_1 => ∀ (b_1 : Obj.El q17), a_1 + b_1 = b_1 + a_1) (fun i a => ∀ (b : Shape.Hom (q6 (q9.run i)) (q10 i)), a + b = b + a) q15 q123 :); have q127 := (fun
                       (q125 : ShelfModel.Sample) => q0 (q2 (q5.run (q9.run q125))) (q6 (q9.run q125)) (q10 q125) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q124 q127) :) :); (Transfer.discharge _ _ q8 _ _
                       (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q129 :) :); (Transfer.discharge _ _ q8 _ _
                       (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q131 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q133 :)
                     exact Transfer.doneClose _ _ q135); intro capture capture capture); exact add_comm
  neg_add_cancel := by (suffices q0 : ∀ (capture : Frame) (capture_1 capture_2 : Shape capture.g) (a : Shape.Hom capture_1 capture_2), -a + a = 0 from (by
                           set_option backward.isDefEq.respectTransparency false in
                           let q4 := fixed Frame
                           let q8 := shapes z
                           let q17 := Map z a b
                           let q52 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8
                             (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) b.val
                           have q121 := fun (q101 : ShelfModel.Stage) => have q119 := (fun (q102 : ShelfModel.Sample → Frame) (q103 : Rep q101 z.f q102) => have q117 := (fun (q104 : Reidx q101) (q105 : (i : ShelfModel.Sample) → Shape (q102
                             (q104.run i)).g) (q106 : Rep q104.stage a.val q105) => have q115 := (fun (q107 : Reidx q104.stage) (q108 : (i : ShelfModel.Sample) → Shape (q102 (q104.run (q107.run i))).g) (q109 : Rep q107.stage b.val q108) =>
                             have q110 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q102 (q104.run (q107.run i))) (@Transfer.Prog.models_empty q107.stage) (Rep.reidx (Rep.reidx q103 q104) q107) :);
                             have q111 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q105 (q107.run i)) q110 (@Rep.reidx _ q8 _ a.val q105 q106 q107) :); have q112 := (Transfer.Prog.models_push _ (fun ρ =>
                             Shape ρ.1.2.g) q8 _ b.val _ q108 q111 q109 :); have q113 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q112 :); have q114 := (@Transfer.Prog.fits q107.stage
                             ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (fun ρ => 0) q52 q17 (fun i => ⟨⟨⟨PUnit.unit, q102 (q104.run (q107.run i))⟩, q105
                             (q107.run i)⟩, q108 i⟩) q112 q113 :); (Transfer.doneBase q107.stage _ q114 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
                             (@Transfer.Prog.models_empty _) (@Rep.reidx q101 q4 _ z.f q102 q103 q104))) q115 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q101 _ _ _ _ (@Transfer.Prog.models_push q101
                             (PUnit.{1}) _ q4 _ z.f _ q102 (@Transfer.Prog.models_empty q101) q103)) q117 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q101 (Type 2) Frame) q119 :)
                           have q135 := fun (q1 : ShelfModel.Stage) => have q133 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q131 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Shape (q2 (q5.run i)).g)
                             (q7 : Rep q5.stage a.val q6) => have q129 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q9.run i))).g) (q11 : Rep q9.stage b.val q10) =>
                             have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :);
                             have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q9.run i)) q12 (@Rep.reidx _ q8 _ a.val q6 q7 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                             Shape ρ.1.2.g) q8 _ b.val _ q10 q13 q11 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q14 :); have q123 := (fun (q16 : Obj.El q17) (q18 : Reidx q9.stage)
                             (q19 : (i : ShelfModel.Sample) → Shape.Hom (q6 (q9.run (q18.run i))) (q10 (q18.run i))) (q20 : Rep q18.stage q16 q19) => have q62 := (fun (q21 : ShelfModel.Stage) => have q60 := (fun
                             (q22 : ShelfModel.Sample → Frame) (q23 : Rep q21 z.f q22) => have q58 := (fun (q24 : Reidx q21) (q25 : (i : ShelfModel.Sample) → Shape (q22 (q24.run i)).g) (q26 : Rep q24.stage a.val q25) => have q56 := (fun
                             (q27 : Reidx q24.stage) (q28 : (i : ShelfModel.Sample) → Shape (q22 (q24.run (q27.run i))).g) (q29 : Rep q27.stage b.val q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q22
                             (q24.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q23 q24) q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q25 (q27.run i)) q30
                             (@Rep.reidx _ q8 _ a.val q25 q26 q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ q28 q31 q29 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ =>
                             Shape.Hom ρ.1.2 ρ.2) _ _ q32 :); have q55 := (fun (q34 : Reidx q27.stage) (q35 : (i : ShelfModel.Sample) → Shape.Hom (q25 (q27.run (q34.run i))) (q28 (q34.run i))) (q36 : Rep q34.stage (-q16) q35) =>
                             have q37 := (Rep.reidx (Rep.reidx (Rep.reidx q23 q24) q27) q34 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q22 (q24.run (q27.run (q34.run i))))
                             (@Transfer.Prog.models_empty q34.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q25 (q27.run (q34.run i))) q38 (@Rep.reidx _ q8 _ a.val _
                             (@Rep.reidx _ q8 _ a.val q25 q26 q27) q34) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q28 (q34.run i)) q39 (Rep.reidx q29 q34) :);
                             have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q40 :); have q54 := (fun (q42 : Reidx q34.stage) (q43 : (i : ShelfModel.Sample) → Shape.Hom (q25 (q27.run (q34.run (q42.run i)))) (q28
                             (q34.run (q42.run i)))) (q44 : Rep q42.stage q16 q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q22 (q24.run (q27.run (q34.run (q42.run i)))))
                             (@Transfer.Prog.models_empty q42.stage) (Rep.reidx q37 q42) :); have q46 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q25 q26 q27) q34) q42 :); have q47 := (Transfer.Prog.models_push _
                             (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q25 (q27.run (q34.run (q42.run i)))) q45 q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q28 (q34.run
                             (q42.run i))) q47 (@Rep.reidx _ q8 _ b.val _ (Rep.reidx q29 q34) q42) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 _ (-q16) _ (fun i => q35 (q42.run i)) q48
                             (@Rep.reidx _ q17 _ _ q35 q36 q42) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q17 _ q16 _ q43 q49 q44 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ =>
                             Shape.Hom ρ.1.2 ρ.2) _ _ q48 :); have q53 := (@Transfer.Prog.fits q42.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) × Shape.Hom ρ.1.1.2 ρ.1.2)
                             (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ =>
                             Shape.Hom ρ.1.1.2 ρ.1.2) q17 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 q52 (-q16)) q16) q17 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q22
                             (q24.run (q27.run (q34.run (q42.run i))))⟩, q25 (q27.run (q34.run (q42.run i)))⟩, q28 (q34.run (q42.run i))⟩, q35 (q42.run i)⟩, q43 i⟩) q50 q51 :); (Transfer.doneBase q42.stage _ q53 :) :);
                             (Transfer.discharge _ _ q17 _ _ q41 q54 :) :); (Transfer.discharge _ _ q17 _ _ q33 q55 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                             (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q21 q4 _ z.f q22 q23 q24))) q56 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q21 _ _ _ _
                             (@Transfer.Prog.models_push q21 (PUnit.{1}) _ q4 _ z.f _ q22 (@Transfer.Prog.models_empty q21) q23)) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 2) Frame) q60 :) :);
                             have q63 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q18) :);
                             have q64 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q9.run (q18.run i))) q63 (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q6 q7 q9) q18) :);
                             have q65 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10 (q18.run i)) q64 (Rep.reidx q11 q18) :); have q96 := (fun (q66 : ShelfModel.Stage) => have q94 := (fun
                             (q67 : ShelfModel.Sample → Frame) (q68 : Rep q66 z.f q67) => have q92 := (fun (q69 : Reidx q66) (q70 : (i : ShelfModel.Sample) → Shape (q67 (q69.run i)).g) (q71 : Rep q69.stage a.val q70) => have q90 := (fun
                             (q72 : Reidx q69.stage) (q73 : (i : ShelfModel.Sample) → Shape (q67 (q69.run (q72.run i))).g) (q74 : Rep q72.stage b.val q73) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q67
                             (q69.run (q72.run i))) (@Transfer.Prog.models_empty q72.stage) (Rep.reidx (Rep.reidx q68 q69) q72) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q70 (q72.run i)) q75
                             (@Rep.reidx _ q8 _ a.val q70 q71 q72) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ q73 q76 q74 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ =>
                             Shape.Hom ρ.1.2 ρ.2) _ _ q77 :); have q89 := (fun (q79 : Reidx q72.stage) (q80 : (i : ShelfModel.Sample) → Shape.Hom (q70 (q72.run (q79.run i))) (q73 (q79.run i))) (q81 : Rep q79.stage q16 q80) =>
                             have q82 := (Rep.reidx (Rep.reidx (Rep.reidx q68 q69) q72) q79 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q67 (q69.run (q72.run (q79.run i))))
                             (@Transfer.Prog.models_empty q79.stage) q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q70 (q72.run (q79.run i))) q83 (@Rep.reidx _ q8 _ a.val _
                             (@Rep.reidx _ q8 _ a.val q70 q71 q72) q79) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q73 (q79.run i)) q84 (Rep.reidx q74 q79) :);
                             have q86 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 _ q16 _ q80 q85 q81 :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q85 :);
                             have q88 := (@Transfer.Prog.fits q79.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (fun ρ => -ρ.2) (Transfer.Prog.push
                             ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q17 q52 q16) q17 (fun i => ⟨⟨⟨⟨PUnit.unit, q67 (q69.run (q72.run (q79.run i)))⟩, q70 (q72.run (q79.run i))⟩, q73
                             (q79.run i)⟩, q80 i⟩) q86 q87 :); (Transfer.doneBase q79.stage _ q88 :) :); (Transfer.discharge _ _ q17 _ _ q78 q89 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                             (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q66 q4 _ z.f q67 q68 q69))) q90 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q66 _ _ _ _
                             (@Transfer.Prog.models_push q66 (PUnit.{1}) _ q4 _ z.f _ q67 (@Transfer.Prog.models_empty q66) q68)) q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q66 (Type 2) Frame) q94 :) :);
                             have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q96) _ (@Transfer.Prog.models_push _ _ _ q17 q52 q16 _ q19 q65 q20) :); have q98 := (Transfer.Prog.models_push _ (fun ρ =>
                             Shape.Hom ρ.1.2 ρ.2) q17 _ (-q16) _ (fun i => -q19 i) q65 q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q17 _ q16 _ q19 q98 q20 :);
                             have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ q99 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q121) _ q65 :);
                             (Transfer.tr_eq _ _ _ _ _ _ q100 q122 :) :); have q124 := (@Transfer.tr_all q9.stage q17 (fun i => Shape.Hom (q6 (q9.run i)) (q10 i)) (fun a_1 => -a_1 + a_1 = 0) (fun i a => -a + a = 0) q15 q123 :);
                             have q127 := (fun (q125 : ShelfModel.Sample) => q0 (q2 (q5.run (q9.run q125))) (q6 (q9.run q125)) (q10 q125) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q124 q127) :) :);
                             (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q129 :) :);
                             (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q131 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q133 :)
                           exact Transfer.doneClose _ _ q135); intro capture capture capture); exact neg_add_cancel
end

def empty : z.Reg :=
  ⟨(Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (fun ρ => Shape.empty (delta% ρ.2).g) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (shapes z) (by
       (set_option backward.isDefEq.respectTransparency false in
        have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q4 :); have q6 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (fun ρ => Shape.empty ρ.2.g)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (shapes z) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q5 :); (Transfer.doneBase q1 _ q6 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q7 :)
        exact Transfer.doneClose _ _ q9))), by
    have : z.vol ((Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (fun ρ => Shape.empty (delta% ρ.2).g) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (shapes z)
      (by
                      (set_option backward.isDefEq.respectTransparency false in
                       have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
                         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q4 :); have q6 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (fun ρ =>
                         Shape.empty ρ.2.g) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (shapes z) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q5 :); (Transfer.doneBase q1 _ q6 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q7 :)
                       exact Transfer.doneClose _ _ q9)))) = 0 := by (suffices q0 : ∀ (capture : Frame), Shape.vol (Shape.empty capture.g) = 0 from (by
                                                                         set_option backward.isDefEq.respectTransparency false in
                                                                         let q10 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f
                                                                         have q19 := fun (q11 : ShelfModel.Stage) => have q17 := (fun (q12 : ShelfModel.Sample → Frame) (q13 : Rep q11 z.f q12) => have q14 := (Transfer.Prog.models_push _
                                                                           (fun ρ => Frame) (fixed Frame) _ z.f _ q12 (@Transfer.Prog.models_empty q11) q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q14 :);
                                                                           have q16 := (@Transfer.Prog.fits q11 ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (fun ρ => Shape.empty ρ.2.g) q10 (shapes z) (fun i =>
                                                                           ⟨PUnit.unit, q12 i⟩) q14 q15 :); (Transfer.doneBase q11 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type 2) Frame) q17 :)
                                                                         have q20 := Transfer.doneClose _ _ q19
                                                                         let q21 := Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (fun ρ => Shape.empty ρ.2.g) q10 (shapes z) q20
                                                                         have q29 := fun (q4 : ShelfModel.Stage) => have q27 := (fun (q5 : ShelfModel.Sample → Frame) (q6 : Rep q4 z.f q5) => have q25 := (fun (q7 : Reidx q4)
                                                                           (q8 : (i : ShelfModel.Sample) → Shape (q5 (q7.run i)).g) (q9 : Rep q7.stage q21 q8) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                                           (fixed Frame) _ z.f _ (fun i => q5 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q6 q7) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           Shape ρ.2.g) (shapes z) _ q21 _ q8 q22 q9 :); have q24 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Shape.vol ρ.2) _ (fixed ℝ) _ q23
                                                                           (@Transfer.tr_std q7.stage Type ℝ) :); (Transfer.doneBase q7.stage _ q24 :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType q4 _ _ _ _
                                                                           (@Transfer.Prog.models_push q4 (PUnit.{1}) _ _ _ z.f _ q5 (@Transfer.Prog.models_empty q4) q6)) q25 :) :);
                                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 (Type 2) Frame) q27 :)
                                                                         have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q30 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           Frame) (fixed Frame) _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ q21 _ (fun i =>
                                                                           Shape.empty (q2 i).g) q30 (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q30) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q29) _ q31 :);
                                                                           have q33 := (Transfer.tr_eq _ _ (vol z q21) _ _ _ q32 (@Transfer.tr_std q1 ℝ 0) :); have q35 := (Transfer.finish _ _ q33 (fun (q34 : ShelfModel.Sample) => q0
                                                                           (q2 q34)) :); (Transfer.doneBase q1 _ q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q36 :)
                                                                         exact Transfer.doneClose _ _ q38); intro capture); simp
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f
     have q11 := fun (q3 : ShelfModel.Stage) => have q9 := (fun (q4 : ShelfModel.Sample → Frame) (q5 : Rep q3 z.f q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q4
       (@Transfer.Prog.models_empty q3) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q6 :); have q8 := (@Transfer.Prog.fits q3 ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (fun ρ => Shape.empty ρ.2.g) q2
       (shapes z) (fun i => ⟨PUnit.unit, q4 i⟩) q6 q7 :); (Transfer.doneBase q3 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q3 (Type 2) Frame) q9 :)
     have q12 := Transfer.doneClose _ _ q11
     let q13 := Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (fun ρ => Shape.empty ρ.2.g) q2 (shapes z) q12
     have q15 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q16 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q15 }
     have q17 := fun (q14 : ¬Tropic.Cmp q16 (Scale.v z.G) (vol z q13) (Tropic.Step.one q16)) => Tropic.Step.cmp_z _ _ _ _ q14 this
     have q18 := fun (q1 : ¬Active z q13) => q1 (Classical.byContradiction q17)
     exact Classical.byContradiction q18)⟩

def pairShape (a b : z.shapes) : z.shapes := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Shape (delta% (delta% (delta% ρ.1).1).2).g) (fun ρ => Shape.prod
  (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape
  (delta% ρ.2).g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) a) b) (shapes z) (by
                                                 (set_option backward.isDefEq.respectTransparency false in
                                                  have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape
                                                    (q2 (q4.run i)).g) (q6 : Rep q4.stage a q5) => have q15 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q7.run i))).g) (q9 : Rep q7.stage b q8) =>
                                                    have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx
                                                    (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a _ (fun i => q5 (q7.run i)) q10 (@Rep.reidx _ _ _ a q5 q6 q7) :);
                                                    have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (shapes z) _ b _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q10 :);
                                                    have q14 := (@Transfer.Prog.fits q7.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) (fun ρ => Shape.prod ρ.1.2 ρ.2) (Transfer.Prog.push
                                                    ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (shapes z)
                                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a) b) (shapes z) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5 (q7.run i)⟩, q8 i⟩) q12 q13 :);
                                                    (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
                                                    (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q15 :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                    (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q19 :)
                                                  exact Transfer.doneClose _ _ q21))

@[implicit_reducible] def pair (a b : z.Reg) : z.Reg :=
  ⟨z.pairShape a.val b.val, by
    have : z.vol (z.pairShape a.val b.val) = z.sz a + z.sz b := by
      (suffices q0 : ∀ (capture : Frame) (capture_1 capture_2 : Shape capture.g), Shape.vol (Shape.prod capture_1 capture_2) = Shape.vol capture_1 + Shape.vol capture_2 from (by
          set_option backward.isDefEq.respectTransparency false in
          let q7 := shapes z
          let q17 := pairShape z a.val b.val
          have q25 := fun (q11 : ShelfModel.Stage) => have q23 := (fun (q12 : ShelfModel.Sample → Frame) (q13 : Rep q11 z.f q12) => have q21 := (fun (q14 : Reidx q11) (q15 : (i : ShelfModel.Sample) → Shape (q12 (q14.run i)).g)
            (q16 : Rep q14.stage q17 q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q12 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q13 q14) :);
            have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q17 _ q15 q18 q16 :); have q20 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Shape.vol ρ.2) _ (fixed ℝ) _ q19 (@Transfer.tr_std q14.stage Type ℝ) :);
            (Transfer.doneBase q14.stage _ q20 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q11 _ _ _ _ (@Transfer.Prog.models_push q11 (PUnit.{1}) _ _ _ z.f _ q12 (@Transfer.Prog.models_empty q11) q13)) q21 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type 2) Frame) q23 :)
          have q47 := fun (q27 : ShelfModel.Stage) => have q45 := (fun (q28 : ShelfModel.Sample → Frame) (q29 : Rep q27 z.f q28) => have q43 := (fun (q30 : Reidx q27) (q31 : (i : ShelfModel.Sample) → Shape (q28 (q30.run i)).g)
            (q32 : Rep q30.stage a.val q31) => have q41 := (fun (q33 : Reidx q30.stage) (q34 : (i : ShelfModel.Sample) → Shape (q28 (q30.run (q33.run i))).g) (q35 : Rep q33.stage b.val q34) => have q36 := (Transfer.Prog.models_push _
            (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q28 (q30.run (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q29 q30) q33) :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
            Shape ρ.2.g) q7 _ a.val _ (fun i => q31 (q33.run i)) q36 (@Rep.reidx _ q7 _ _ q31 q32 q33) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ q34 q37 q35 :);
            have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q36 :); have q40 := (@Transfer.Prog.fits q33.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) (fun ρ =>
            Shape.prod ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) b.val) q7 (fun i => ⟨⟨⟨PUnit.unit, q28 (q30.run (q33.run i))⟩, q31 (q33.run i)⟩, q34 i⟩) q38 q39 :); (Transfer.doneBase q33.stage _ q40 :) :); (Transfer.discharge _ _ q7 _ _
            (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q27 _ _ z.f q28 q29 q30))) q41 :) :); (Transfer.discharge _ _ q7 _ _
            (@Transfer.Prog.rep_readType q27 _ _ _ _ (@Transfer.Prog.models_push q27 (PUnit.{1}) _ _ _ z.f _ q28 (@Transfer.Prog.models_empty q27) q29)) q43 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 (Type 2) Frame) q45 :)
          have q53 := @instAddHy._proof_1 ℝ Real.instAdd (sz z a) (sz z b)
          have q67 := fun (q54 : ShelfModel.Stage) => have q65 := (fun (q55 : ShelfModel.Sample → Frame) (q56 : Rep q54 z.f q55) => have q63 := (fun (q57 : Reidx q54) (q58 : (i : ShelfModel.Sample) → Shape (q55 (q57.run i)).g)
            (q59 : Rep q57.stage a.val q58) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q55 (q57.run i)) (@Transfer.Prog.models_empty q57.stage) (Rep.reidx q56 q57) :);
            have q61 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ q58 q60 q59 :); have q62 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Shape.vol ρ.2) _ (fixed ℝ) _ q61 (@Transfer.tr_std q57.stage Type ℝ) :);
            (Transfer.doneBase q57.stage _ q62 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q54 _ _ _ _ (@Transfer.Prog.models_push q54 (PUnit.{1}) _ _ _ z.f _ q55 (@Transfer.Prog.models_empty q54) q56)) q63 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q54 (Type 2) Frame) q65 :)
          have q83 := fun (q70 : ShelfModel.Stage) => have q81 := (fun (q71 : ShelfModel.Sample → Frame) (q72 : Rep q70 z.f q71) => have q79 := (fun (q73 : Reidx q70) (q74 : (i : ShelfModel.Sample) → Shape (q71 (q73.run i)).g)
            (q75 : Rep q73.stage b.val q74) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q71 (q73.run i)) (@Transfer.Prog.models_empty q73.stage) (Rep.reidx q72 q73) :);
            have q77 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ q74 q76 q75 :); have q78 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Shape.vol ρ.2) _ (fixed ℝ) _ q77 (@Transfer.tr_std q73.stage Type ℝ) :);
            (Transfer.doneBase q73.stage _ q78 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q70 _ _ _ _ (@Transfer.Prog.models_push q70 (PUnit.{1}) _ _ _ z.f _ q71 (@Transfer.Prog.models_empty q70) q72)) q79 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 (Type 2) Frame) q81 :)
          have q98 := fun (q1 : ShelfModel.Stage) => have q96 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q94 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
            (q6 : Rep q4.stage a.val q5) => have q92 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q8.run i))).g) (q10 : Rep q8.stage b.val q9) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame)
            (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5
            (q8.run i)) q26 (@Rep.reidx _ q7 _ a.val q5 q6 q8) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ q9 q48 q10 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _
            (Transfer.doneClose _ _ q47) _ q49 :); have q51 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
            (fixed Frame) Transfer.Prog.empty z.f) q17 (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run i))⟩) (fun i => Shape.prod (q5 (q8.run i)) (q9 i)) q26 q50 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _
            (Transfer.doneClose _ _ q25) _ q51 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q67) _ q48 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (sz z a) _ (fun i => Shape.vol (q5
            (q8.run i))) (@Transfer.Prog.models_empty q8.stage) q68 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ q9 q26 q10 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _
            (Transfer.doneClose _ _ q83) _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (sz z b) _ (fun i => Shape.vol (q9 i)) q69 q85 :); have q87 := (Transfer.tr_eq _ _ (vol z q17) _ _ _ q52
            (Transfer.Prog.rep_read _ _ _ _ _ q53 _ q86) :); have q90 := (fun (q88 : ShelfModel.Sample) => q0 (q2 (q4.run (q8.run q88))) (q5 (q8.run q88)) (q9 q88) :); (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q87 q90) :) :);
            (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q92 :) :);
            (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q94 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q96 :)
          exact Transfer.doneClose _ _ q98); intro capture capture capture); simp
    (set_option backward.isDefEq.respectTransparency false in
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.one q4
     have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
     let q9 := Tropic.Step.two q4
     let q10 := vol z (pairShape z a.val b.val)
     let q11 := sz z a + sz z b
     let q12 := Tropic.Op.sub q4 q10 q11
     let q13 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q10) fun h => sz z b)) (Tropic.fork q4 3 (fun h => sz z a) (Tropic.fork q4 4 (fun h => q11) fun h =>
       q12)) }
     have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 3 (sz z a) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 (sz z b) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 4 q11 11 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q11)
     have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 5 q12 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 4 q11 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q10 11 rfl rfl) (Tropic.Op.subRow q4 q10 q11)
     have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (Tropic.Lin.rzNeg _ _ _ q15)
     have q21 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
     have q27 := @Iff.mp _ (Tropic.Good q4 false false q12) (Tropic.Op.eqSub q4 q10 q11) this
     have q28 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q4 q13 5 q12 11 rfl rfl) q27
     have q35 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
     have q37 := fun (q1 : ¬Active z (pairShape z a.val b.val)) => have q23 := (fun (q17 : Tropic.Cmp q4 q9 q10 (sz z a)) => have q18 := (Tropic.Step.cmp_link _ _ _ _ q17 (Tropic.Step.cmp_z q4 (Scale.v z.G) q10 q5 q1) :);
       have q19 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 3 (sz z a) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 0 q5 11 rfl rfl) (And.right (sz_mod z a)) q18 (Tropic.Mag.rootMark q4 (Scale.v z.G)) :);
       have q20 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 3 (sz z a) 11 rfl rfl) q17 (Tropic.Step.cmp_z q4 (Scale.v z.G) q10 q5 q1) (Tropic.Mag.twoMark q4 (Scale.v z.G)) :);
       have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q10 11 rfl rfl) q1 q7 _ (Tropic.Mag.plus _ _ _ _ q19 _ q20) q21 :); (Tropic.Mag.finish _ _ q22 :) :);
       have q24 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q13 3 (sz z a) 11 rfl rfl) q23 :); have q25 := (Tropic.Lin.plus q4 q13 false q10 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot
       (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) (Tropic.Lin.ofZero _ _ false q10 _ q16) (Tropic.Pack.spot (Nat.pow 11 3)) q24 :); have q31 := (fun (q8 : ¬Tropic.Cmp q4 q9 q10 (sz z b)) =>
       have q26 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q13 2 (sz z b) 11 rfl rfl) q8 :); have q29 := (Tropic.Lin.plus q4 q13 false q10 (Tropic.Pack.spot (Nat.pow 11 2)) q26 (Tropic.Pack.spot
       (Nat.pow 11 5)) q28 :); (Tropic.Lin.finish q4 q13 false q10 false (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q4 _ 1 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
       (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 5))))
       (Tropic.Lin.plus _ _ _ _ _ q25 _ q29) 0 (@Tropic.checked q4 q13 _ 11 rfl rfl) (Tropic.Step.cmp_z q4 (Scale.v z.G) q10 q5 q1) :) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) (Tropic.Step.cmp_z q4
       (Scale.v z.G) q10 q5 q1) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 2 (sz z b) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 0 q5 11 rfl rfl) (And.right (sz_mod z b)) q32 (Tropic.Mag.rootMark q4
       (Scale.v z.G)) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 (sz z b) 11 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z q4
       (Scale.v z.G) q10 q5 q1) (Tropic.Mag.twoMark q4 (Scale.v z.G)) :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q10 11 rfl rfl) q1 q7 _
       (Tropic.Mag.plus _ _ _ _ q33 _ q34) q35 :); (Tropic.Mag.finish _ _ q36 :)
     exact Classical.byContradiction q37)⟩

open Classical in
def focus (a : z.shapes) : z.Reg :=
  if h : z.Active a then ⟨a,h⟩ else z.empty

theorem focus_base {a} (h : z.Active a) : (z.focus a).val = a := by simp [focus,h]

variable {I : NSA.Obj.{0}}

def pi₀ (w : I ⟶ᵢ z.shapes) : z.shapes := by
  classical
  exact Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × ((delta% ρ.2) → Shape (delta% (delta% ρ.1).2).g)) (fun ρ => Shape (delta% (delta% (delta% ρ.1).1).2).g) (fun ρ => if x : Finite (delta% (delta% ρ.1).2) then Shape.pi
    (delta% ρ.2) else Shape.empty (delta% (delta% (delta% ρ.1).1).2).g) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => (delta% ρ.2) → Shape (delta% (delta% ρ.1).2).g) (Arr I (shapes z)) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Frame) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) I) w) (shapes z) (by
            (set_option backward.isDefEq.respectTransparency false in
             have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
               (@Transfer.Prog.models_empty q1) q3 :); have q21 := (fun (q4 : ShelfModel.Sample → Frame) (q5 : Rep q1 z.f q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q4
               (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (shapes z) _
               (fun i => Shape (q4 i).g) q6 q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q19 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q2 (q11.run i) → Shape (q4 (q11.run i)).g)
               (q13 : Rep q11.stage w q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q4 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q5 q11) :);
               have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q11.run i)) q14 (Rep.reidx q3 q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Shape ρ.1.2.g) (Arr I
               (shapes z)) _ w _ q12 q15 q13 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q14 :); have q18 := (@Transfer.Prog.fits q11.stage ((ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape ρ.1.2.g))
               (fun ρ => Shape ρ.1.1.2.g) (fun ρ => if x : Finite ρ.1.2 then Shape.pi ρ.2 else Shape.empty ρ.1.1.2.g) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => ρ.2 → Shape ρ.1.2.g) (Arr I (shapes z))
               (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) I) w) (shapes z) (fun i => ⟨⟨⟨PUnit.unit, q4
               (q11.run i)⟩, q2 (q11.run i)⟩, q12 i⟩) q16 q17 :); (Transfer.doneBase q11.stage _ q18 :) :); (Transfer.discharge _ _ (Arr I (shapes z)) _ _ q10 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
               (Type 2) Frame) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q23 :)
             exact Transfer.doneClose _ _ q25))

theorem pi_active [sm : z.G.Small I] (w : I ⟶ᵢ z.shapes)
    (h : ∀ i, z.Active (w i)) : z.Active (z.pi₀ w) := by
  have fin := sm.finite
  have l := Scale.sum_approx (G := z.G) (g := fun i => z.vol (w i))
    (f := fun i => z.G.res (z.vol (w i))) (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => ℝ) (fun ρ => Shape.vol ρ.2) (Transfer.Prog.plot_push
      ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J) (Plot.app (legal_ieval_const w J) a))) (
                                                      fun i => by (set_option backward.isDefEq.respectTransparency false in
                                                                   have q2 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G (vol z (ieval w i))) (h i)
                                                                   have q3 := fun (q1 : ¬AlmostEq (Scale.v z.G) (vol z (ieval w i)) (Scale.R.val (Scale.res z.G (vol z (ieval w i))))) => q1 q2
                                                                   exact Classical.byContradiction q3))
  have e : hsum (fun i => z.vol (w i)) = z.vol (z.pi₀ w) := by
    (suffices q0 : ∀ {x8 : Type}, ∀ (x9 : Finite x8), ∀ (capture : Frame), ∀ (x11 : x8 → Shape capture.g), @Eq ℝ (@FMeasure.eval x8 (@FMeasure.count x8 (@Finset.univ x8 (@Fintype.ofFinite x8 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x8⟩, x9⟩))))
       (fun i => Shape.vol (x11 i))) (@Shape.vol capture.g (@dite (Shape capture.g) (Finite x8) (Classical.propDecidable (Finite x8)) (fun x => Shape.pi x11) (fun x => Shape.empty capture.g))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q10 := shapes z
        let q18 := Arr I q10
        let q19 := HMeasure.count (HFinset.univ I)
        let q20 := opackOn (HFinset.pred (HMeasure.supp q19)) fun i => vol z (ieval w i)
        have q72 := fun (q59 : ShelfModel.Stage) => have q70 := (fun (q60 : ShelfModel.Sample → Frame) (q61 : Rep q59 z.f q60) => have q68 := (fun (q62 : Reidx q59) (q63 : (i : ShelfModel.Sample) → Shape (q60 (q62.run i)).g)
          (q64 : Rep q62.stage (pi₀ z w) q63) => have q65 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q60 (q62.run i)) (@Transfer.Prog.models_empty q62.stage) (Rep.reidx q61 q62) :);
          have q66 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ (pi₀ z w) _ q63 q65 q64 :); have q67 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Shape.vol ρ.2) _ (fixed ℝ) _ q66 (@Transfer.tr_std q62.stage Type ℝ) :);
          (Transfer.doneBase q62.stage _ q67 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q59 _ _ _ _ (@Transfer.Prog.models_push q59 (PUnit.{1}) _ _ _ z.f _ q60 (@Transfer.Prog.models_empty q59) q61)) q68 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type 2) Frame) q70 :)
        have q97 := fun (q74 : ShelfModel.Stage) => have q95 := (fun (q75 : ShelfModel.Sample → Type) (q76 : Rep q74 I q75) => have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q75
          (@Transfer.Prog.models_empty q74) q76 :); have q93 := (fun (q77 : ShelfModel.Sample → Frame) (q78 : Rep q74 z.f q77) => have q80 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q77
          (@Transfer.Prog.models_empty q74) q78 :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q10 _ (fun i =>
          Shape (q77 i).g) q79 q81 :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q82 :); have q92 := (fun (q84 : Reidx q74) (q85 : (i : ShelfModel.Sample) → q75 (q84.run i) → Shape (q77 (q84.run i)).g)
          (q86 : Rep q84.stage w q85) => have q87 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q77 (q84.run i)) (@Transfer.Prog.models_empty q84.stage) (Rep.reidx q78 q84) :);
          have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q75 (q84.run i)) q87 (Rep.reidx q76 q84) :); have q89 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.2 → Shape ρ.1.2.g) q18 _ w _ q85 q88 q86 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q87 :); have q91 := (@Transfer.Prog.fits q84.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape ρ.1.2.g)) (fun ρ => Shape ρ.1.1.2.g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape ρ.1.2.g)) => @dite (Shape ρ.1.1.2.g) (Finite ρ.1.2)
          (Classical.propDecidable (Finite ρ.1.2)) (fun x => Shape.pi ρ.2) (fun x => Shape.empty ρ.1.1.2.g)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => ρ.2 → Shape ρ.1.2.g) q18 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) I) w) q10 (fun i => ⟨⟨⟨PUnit.unit, q77 (q84.run i)⟩, q75
          (q84.run i)⟩, q85 i⟩) q89 q90 :); (Transfer.doneBase q84.stage _ q91 :) :); (Transfer.discharge _ _ q18 _ _ q83 q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74 (Type 2) Frame) q93 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74 (Type 1) Type) q95 :)
        have q112 := fun (q1 : ShelfModel.Stage) => have q110 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q109 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q107 := (fun (q7 : ShelfModel.Sample → Frame) (q8 : Rep q5.stage z.f q7) =>
          have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q7 (@Transfer.Prog.models_empty q5.stage) q8 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q11 :);
          have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q10 _ (fun i => Shape (q7 i).g) q9 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q106 := (fun
          (q15 : Reidx q5.stage) (q16 : (i : ShelfModel.Sample) → q2 (q5.run (q15.run i)) → Shape (q7 (q15.run i)).g) (q17 : Rep q15.stage w q16) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
          (fun i => q2 (q5.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q5) q15) :); have q23 := (fun (q22 : ShelfModel.Sample) => q6 (q15.run q22) :);
          have q24 := (@Transfer.Prog.models_assumeProof q15.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) fin (fun i => ⟨PUnit.unit, q2
          (q5.run (q15.run i))⟩) q23 q21 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ fin) _ q24 :); have q26 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (HFinset.univ I) (fun i => ⟨PUnit.unit, q2 (q5.run (q15.run i))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q5.run
          (q15.run i))) (Fintype.ofFinite (q2 (q5.run (q15.run i))))) q21 q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 I (HFinset.univ I)) _ q26 :); have q28 := (@Transfer.Prog.models_push q15.stage
          ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) q19 (fun i => ⟨PUnit.unit, q2 (q5.run (q15.run i))⟩) (fun
          (i : ShelfModel.Sample) => @FMeasure.count (q2 (q5.run (q15.run i))) (@Finset.univ (q2 (q5.run (q15.run i))) (Fintype.ofFinite (q2 (q5.run (q15.run i)))))) q21 q27 :); have q55 := (fun (q29 : Obj.El I) (q30 : Reidx q15.stage)
          (q31 : (i : ShelfModel.Sample) → q2 (q5.run (q15.run (q30.run i)))) (q32 : Rep q30.stage q29 q31) => have q46 := (fun (q33 : ShelfModel.Stage) => have q44 := (fun (q34 : ShelfModel.Sample → Frame) (q35 : Rep q33 z.f q34) =>
          have q42 := (fun (q36 : Reidx q33) (q37 : (i : ShelfModel.Sample) → Shape (q34 (q36.run i)).g) (q38 : Rep q36.stage (ieval w q29) q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i =>
          q34 (q36.run i)) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx q35 q36) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ (ieval w q29) _ q37 q39 q38 :); have q41 := (Transfer.Prog.fits _ (fun ρ => ℝ)
          (fun ρ => Shape.vol ρ.2) _ (fixed ℝ) _ q40 (@Transfer.tr_std q36.stage Type ℝ) :); (Transfer.doneBase q36.stage _ q41 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q33 _ _ _ _ (@Transfer.Prog.models_push q33
          (PUnit.{1}) _ _ _ z.f _ q34 (@Transfer.Prog.models_empty q33) q35)) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33 (Type 2) Frame) q44 :) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q7 (q15.run (q30.run i))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx q8 q15) q30) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
          (fun i => q2 (q5.run (q15.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q15) q30) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard
          (Type 1)) _ q10 _ (fun i => Shape (q7 (q15.run (q30.run i))).g) q48 (@Transfer.Prog.rep_readType _ _ _ _ _ q47) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q18 _ w _ (fun i => q16 (q30.run i)) q49
          (Rep.reidx q17 q30) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q29 _ q31 q50 q32 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q10 w q29) _ q51 :);
          have q53 := (@Transfer.Prog.models_push q30.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (ieval w q29) (fun i => ⟨PUnit.unit, q7
          (q15.run (q30.run i))⟩) (fun i => q16 (q30.run i) (q31 i)) q47 q52 :); (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q46) _ q53 :) :); have q56 := (opackOn_rep _ _ (fun i => vol z (ieval w i)) _ _ (fun i i_1 =>
          Shape.vol (q16 i i_1)) (Rep.reidx (Rep.reidx q3 q5) q15) (@Transfer.tr_std q15.stage Type ℝ) q55 (HFinset.pred (HMeasure.supp q19)) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I (fixed ℝ)) _ q20 _
          (fun i i_1 => Shape.vol (q16 i i_1)) q28 q56 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 I q19 q20) _ q57 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i =>
          q7 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q8 q15) :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q97) _ (@Transfer.Prog.models_push _ _ _ q18 _ w _ q16
          (@Transfer.Prog.models_push _ _ _ _ _ I _ _ q73 (Rep.reidx (Rep.reidx q3 q5) q15)) q17) :); have q99 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (pi₀ z w) (fun i => ⟨PUnit.unit, q7 (q15.run i)⟩) (fun (i : ShelfModel.Sample) => @dite (Shape (q7 (q15.run i)).g) (Finite (q2 (q5.run
          (q15.run i)))) (Classical.propDecidable (Finite (q2 (q5.run (q15.run i))))) (fun x => Shape.pi (q16 i)) (fun x => Shape.empty (q7 (q15.run i)).g)) q73 q98 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q72) _ q99 :); have q101 := (Transfer.tr_eq _ _ (hsum fun i => vol z (ieval w i)) (vol z (pi₀ z w)) _ _ q58 q100 :); have q104 := (fun (q102 : ShelfModel.Sample) => q0 (q6 (q15.run q102)) (q7
          (q15.run q102)) (q16 q102) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q101 q104) :) :); (Transfer.discharge _ _ q18 _ _ q14 q106 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage
          (Type 2) Frame) q107 :) :); (Transfer.dischargeProof _ _ _ fin _ q4 q109 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q110 :)
        exact Transfer.doneClose _ _ q112); clear I pi_active sm w h fin l; intro I fin capture w)
    let := Fintype.ofFinite I
    simp [fin,finsum_eq_sum_of_fintype]
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := vol z (pi₀ z w)
   let q7 := hsum fun i => vol z (ieval w i)
   let q8 := Scale.R.val (Scale.sum fun i => Scale.res z.G (vol z (ieval w i)))
   let q9 := q7 - q8
   let q10 := Tropic.Step.one q4
   let q11 := Tropic.Op.sub q4 q7 q6
   let q12 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q6) fun h => q9)) (Tropic.fork q4 3 (fun h => q8) (Tropic.fork q4 4 (fun h => q7) fun h => q11)) }
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 2 q9 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 3 q8 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 4 q7 11 rfl rfl) (Tropic.Op.subRow q4 q7 q8)
   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 5 q11 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 4 q7 11 rfl rfl) (Tropic.Op.subRow q4 q7 q6)
   have q15 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.rzNeg _ _ _ q14)
   have q17 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.G) q10 q9) (@Iff.refl _) l
   have q21 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
   have q27 := @Iff.mp _ (Tropic.Good q4 false false q11) (Tropic.Op.eqSub q4 q7 q6) e
   have q28 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q4 q12 5 q11 11 rfl rfl) q27
   have q35 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
   have q37 := fun (q1 : ¬Active z (pi₀ z w)) => have q23 := (fun (q16 : Tropic.Cmp q4 q5 q6 q8) => have q18 := (Tropic.Step.cmp_link _ _ _ _ q16 (Tropic.Step.cmp_z q4 (Scale.v z.G) q6 q10 q1) :); have q19 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q12 3 q8 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 0 q10 11 rfl rfl) (@Scale.R.mod _ _) q18 (Tropic.Mag.rootMark q4 (Scale.v z.G)) :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q12 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 3 q8 11 rfl rfl) q16 (Tropic.Step.cmp_z q4 (Scale.v z.G) q6 q10 q1) (Tropic.Mag.twoMark q4 (Scale.v z.G)) :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q12 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q6 11 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q17) _ (Tropic.Mag.plus _ _ _ _ q19 _ q20) q21 :); (Tropic.Mag.finish _ _ q22 :) :);
     have q24 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q12 3 q8 11 rfl rfl) q23 :); have q25 := (Tropic.Lin.plus q4 q12 false q6 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Lin.ofZero _ _ false q6 _ q15) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q24 :); have q31 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 q9) =>
     have q26 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q12 2 q9 11 rfl rfl) q2 :); have q29 := (Tropic.Lin.plus q4 q12 false q6 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q26 (Tropic.Pack.spot
     (Nat.pow 11 5)) q28 :); (Tropic.Lin.finish q4 q12 false q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q4 _ 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot
     (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot (Nat.pow 11 5))))
     (Tropic.Lin.plus _ _ _ _ _ q25 _ q29) 0 (@Tropic.checked q4 q12 _ 11 rfl rfl) (Tropic.Step.cmp_z q4 (Scale.v z.G) q6 q10 q1) :) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) (Tropic.Step.cmp_z q4
     (Scale.v z.G) q6 q10 q1) :); have q33 := (Tropic.Mag.strong _ _ (Scale.v z.G) _ _ _ (Tropic.spot_intro q4 q12 2 q9 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 0 q10 11 rfl rfl) q17 q32 :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q12 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 2 q9 11 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z q4 (Scale.v z.G) q6 q10 q1) (Tropic.Mag.twoMark q4 (Scale.v z.G)) :);
     have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q6 11 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q17) _ (Tropic.Mag.plus _ _ _ _ q33 _ q34) q35 :);
     (Tropic.Mag.finish _ _ q36 :)
   exact Classical.byContradiction q37)

def skeleton (w : I → z.Reg) : I ⟶ᵢ z.shapes :=
  opack fun i => (w i).val

@[simp] theorem skeleton_apply [Testable I] (w : I → z.Reg) (hw : Legal w) (i) :
    z.skeleton w i = (w i).val := opack_apply (by exact fun I_1 => plot_fun fun J r x a => plot_val (Plot.app (hw J) a)) _

/-- Product wire for small legal family. -/
def many (w : I → z.Reg) : z.Reg :=
  z.focus (z.pi₀ (z.skeleton w))

theorem many_base [z.G.Small I] (w : I → z.Reg) (hw : Legal w) :
    (z.many w).val = z.pi₀ (z.skeleton w) := by
  apply z.focus_base (z.pi_active _ fun i => ?_)
  rw [skeleton_apply _ _ hw]
  exact (w i).property

theorem legal_many : Legal (fun (I : NSA.Obj.{0}) [z.G.Small I] => @many z I) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Obj), Plot x → ∀ (x_1 : ∀ (i : Obj.El ↑I), Scale.Small z.G (x i)), Plot x_1 → ∀ (x_2 : (i : Obj.El ↑I) → Obj.El (x i) → Reg z), Plot x_2 → Plot fun i => many z (x_2 i) from fun I => plot_fun
    fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex a r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex a_1 r_1) x_2 a_2
  refine fun P I hI t ht w hw => (?_ : Plot fun i => many z (w i))
  change Plot fun i => (z.many (w i)).val
  rw [funext fun i => z.many_base _ (hw.legal i)]
  (set_option backward.isDefEq.respectTransparency false in
   let q8 := shapes z
   let q16 := fun (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) => ρ.2 → Shape ρ.1.2.g
   have q26 := fun (q1 : Obj.El P.obj) => have q25 := (fun (q2 : ShelfModel.Stage) => have q23 := (fun (q3 : ShelfModel.Sample → Type) (q4 : Rep q2 (I q1) q3) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
     (GermKit.U.standard Type) _ (I q1) _ q3 (@Transfer.Prog.models_empty q2) q4 :); have q21 := (fun (q5 : ShelfModel.Sample → Frame) (q6 : Rep q2 z.f q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q5
     (@Transfer.Prog.models_empty q2) q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Shape
     (q5 i).g) q7 q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q19 := (fun (q13 : Reidx q2) (q14 : (i : ShelfModel.Sample) → q3 (q13.run i) → Shape (q5 (q13.run i)).g) (q15 : Rep q13.stage
     (skeleton z (w q1)) q14) => have q17 := (Transfer.Prog.models_push _ q16 (Arr (I q1) q8) _ (skeleton z (w q1)) _ q14 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
     (@Transfer.Prog.models_empty _) (@Rep.reidx q2 _ _ z.f q5 q6 q13)) (@Rep.reidx q2 _ _ _ q3 q4 q13)) q15 :); have q18 := (Transfer.Prog.fits _ (fun ρ => Shape ρ.1.1.2.g) (fun (ρ : Sigma q16) => @dite (Shape ρ.1.1.2.g) (Finite ρ.1.2)
     (Classical.propDecidable (Finite ρ.1.2)) (fun x => Shape.pi ρ.2) (fun x => Shape.empty ρ.1.1.2.g)) _ q8 _ q17 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
     (@Transfer.Prog.models_empty _) (@Rep.reidx q2 _ _ z.f q5 q6 q13))) :); (Transfer.doneBase q13.stage _ q18 :) :); (Transfer.discharge _ _ (Arr (I q1) q8) _ _ q12 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q2
     (Type 2) Frame) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q2 (Type 1) Type) q23 :) :); (Transfer.doneClose _ _ q25 :)
   have q27 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Frame)))
   have q28 := @legal_auto _ _ _ q27 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) P
   have q30 := fun (q29 : Obj.El P.obj) => @Scale.Small.testable _ _ (t q29)
   have q31 := @legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard (Type 1))) q8 P
   have q38 := fun (q32 : Probe) (q33 : Obj.El (Arr q32.obj P.obj)) (q34 : (j : Obj.El q32.obj) → Obj.El (I (ieval q33 j))) (q35 : Plot q34) => have q36 := (Plot.app (@legal_ieval_const q32.obj P.obj q33 q32) (plot_id q32) :);
     have q37 := (Plot.app (Plot.app (Plot.asLegal hw q32) q36) q35 :); (plot_val q37 :)
   have q39 := @plot_fun P (fun i => Obj.El (I i)) (fun i x => Obj.El q8) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn (I i)) (fun i x => instLawElInternalSpaceDyn q8) (fun i i_1 => (w i i_1).val) q38
   have q40 := @Transfer.Prog.plot_push _ _ q16 _ _ (fun i => skeleton z (w i)) (Transfer.Prog.plot_push _ (fun ρ => Type) q28 hI) (@plot_opack _ _ _ q30 _ hI q31 q39)
   exact @Transfer.Prog.plot_read _ _ _ _ _ _ q26 q40)

theorem legal_map : Legal z.Map := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Transfer.Prog.plot_readType ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2)
                                        (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_1) (plot_val (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (plot_val a_1))
theorem legal_vol : Legal z.vol := by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => ℝ) (fun ρ => Shape.vol ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame)
  (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J) a)
theorem legal_sz : Legal z.sz := by exact fun I => plot_fun fun J r x a => Plot.app (legal_vol z J) (plot_val a)
theorem legal_pair : Legal z.pair := by unfold pair; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_subtype_mk (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
  Shape ρ.1.1.2.g) (fun ρ => Shape.prod ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_1) (plot_val (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (plot_val a_1)))
theorem legal_add :
    Legal (fun a b (f g : z.Map a b) => f + g) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Transfer.Prog.plot_read
                                                       ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) × Shape.Hom ρ.1.1.2 ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (fun ρ =>
                                                       ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2)
      (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g)
      (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_3) (plot_val (Plot.app (Plot.asLegal a J_3) (Plot.app
      (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (plot_val (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
      (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) a_3)
theorem legal_zero :
    Legal (fun a b => (0 : z.Map a b)) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2)
                                               (fun ρ => 0) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g)
      (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_1) (plot_val (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (plot_val a_1))
theorem legal_sub :
    Legal (fun a b (f g : z.Map a b) => f - g) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Transfer.Prog.plot_read
                                                       ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) × Shape.Hom ρ.1.1.2 ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (fun ρ =>
                                                       ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2)
      (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g)
      (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_3) (plot_val (Plot.app (Plot.asLegal a J_3) (Plot.app
      (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (plot_val (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
      (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) a_3)
theorem legal_neg :
    Legal (fun a b (f : z.Map a b) => -f) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Transfer.Prog.plot_read
                                                  ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (fun ρ => -ρ.2) (Transfer.Prog.plot_push
      ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (Transfer.Prog.plot_push
      ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_2) (plot_val (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2)
      (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (plot_val (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) a_2)

/-- Turn an internal family of shapes into wires. -/
@[implicit_reducible] def reg (w : I ⟶ᵢ z.shapes) (h : ∀ i, z.Active (w i)) (i : I) :
    z.Reg := ⟨w i,h i⟩

theorem unpack [Testable I] {w : I → z.Reg} (hw : Legal w) :
    ∃ W h, w = z.reg W h := by
  refine ⟨z.skeleton w, fun i => ?_, ?_⟩
  · rw [skeleton_apply _ _ hw]; exact (w i).property
  · exact funext fun i => Subtype.ext (z.skeleton_apply _ hw i).symm
