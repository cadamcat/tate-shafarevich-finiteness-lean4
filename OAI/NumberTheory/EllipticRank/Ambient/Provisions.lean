-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Premises
public import OAI.NumberTheory.EllipticRank.Ambient.Playhouse
public import OAI.NumberTheory.EllipticRank.Ambient.Ink

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
set_option synthInstance.maxSize 4096

variable [Spectrum.WAPI]

def pamphlet (p : Hy Production) : Hy Program := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Program) (fun ρ => (delta% ρ.2).toProgram) (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
  (fixed Production) Transfer.Prog.empty p) (fixed Program) (by
                                                     (set_option backward.isDefEq.respectTransparency false in
                                                      have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                                        (fixed Production) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Program) (fun ρ => ρ.2.toProgram) _ (fixed Program) _ q4
                                                        (@Transfer.tr_std q1 (Type 2) Program) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
                                                      exact Transfer.doneClose _ _ q8))

structure Provisions (p : Hy Production) : Prop where
  premises : Premises (sceneOf p)
  bits : (Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).bits) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty p) (fixed ℕ) (by
             (set_option backward.isDefEq.respectTransparency false in
              have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ q2
                (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.bits) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
              exact Transfer.doneClose _ _ q8)))+1 = Ejbits 30
  ink : (Transfer.Prog.readProp ((_ : PUnit.{1}) × Production) (fun ρ => Production.Inked (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty p))

namespace Provisions

variable {p : Hy Production} (h : Provisions p)

abbrev sound : Soundstage := ⟨_, h.premises.size⟩

include h

theorem privileges : (Transfer.Prog.readProp ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Privileges (delta% ρ.2).toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty p)) := by
  have a := h.premises.privileges
  (suffices q0 : ∀ {p : Production}, Scenery.Privileges p.toScenery → Scenery.Privileges p.toScenery from (by
      rename_i qi1
      set_option backward.isDefEq.respectTransparency false in
      have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 p) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf p) _ (fun i =>
        (q2 i).toScenery) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => Scenery.Privileges ρ.2) _ _ q6 :); have q14 := (fun (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), Scenery.Privileges (q2
        (q8.run i)).toScenery) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
        have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => Scenery.Privileges ρ.2.toScenery) _ _ q11 :); have q13 := (Transfer.finish _ _ q12 (fun (q10 : ShelfModel.Sample) => q0 (q9 q10)) :); (Transfer.doneBase q8.stage _ q13 :) :);
        (Transfer.dischargeProof _ _ _ a _ q7 q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q15 :)
      exact Transfer.doneClose _ _ q17); clear p h privileges a; intro p a); exact a

theorem pitch : Pitch.On (Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Gate.Dial) (fun ρ => (delta% ρ.2).dial) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty p) (fixed Gate.Dial)
  (by
                             (set_option backward.isDefEq.respectTransparency false in
                              have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ q2
                                (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) _ (fixed Gate.Dial) _ q4 (@Transfer.tr_std q1 Type Gate.Dial) :);
                                (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
                              exact Transfer.doneClose _ _ q8))) := by
  convert h.premises.pitch using 1
  (suffices q0 : ∀ {p : Production}, p.dial = p.dial from (by
      set_option backward.isDefEq.respectTransparency false in
      have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Production) (q6 : Rep q4 p q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ q5
        (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) _ (fixed Gate.Dial) _ q7 (@Transfer.tr_std q4 Type Gate.Dial) :); (Transfer.doneBase q4 _ q8 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 (Type 2) Production) q9 :)
      have q21 := fun (q14 : ShelfModel.Stage) => have q19 := (fun (q15 : ShelfModel.Sample → Scenery) (q16 : Rep q14 (sceneOf p) q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf p) _ q15
        (@Transfer.Prog.models_empty q14) q16 :); have q18 := (Transfer.Prog.fits _ (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) _ (fixed Gate.Dial) _ q17 (@Transfer.tr_std q14 Type Gate.Dial) :); (Transfer.doneBase q14 _ q18 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type 2) Scenery) q19 :)
      have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 p q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 p) _ q12 :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf p) _ (fun i => (q2 i).toScenery) (@Transfer.Prog.models_empty q1) q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q21) _ q23 :); have q26 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q13 q24) (fun (q25 : ShelfModel.Sample) => @q0 (q2 q25)) :); (Transfer.doneBase q1 _ q26 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q27 :)
      exact Transfer.doneClose _ _ q29); clear p h pitch; intro p); rfl

set_option allowUnsafeReducibility true in
attribute [local reducible] frameOf snapshot sceneOf in
theorem runnable (ready : Oracle.Ready) (v : View) :
    Runnable (frameOf p) v.level logHorizonCore := by
  generalize e : frameOf p = f
  have a : Drum.On (Transfer.Prog.read ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Inv.Scale) (fun ρ => (delta% ρ.2).s) (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty f) (fixed Inv.Scale) (by
                       (set_option backward.isDefEq.respectTransparency false in
                        have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → FQ.Frame) (q3 : Rep q1 f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ f _ q2
                          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Inv.Scale) (fun ρ => ρ.2.s) _ (fixed Inv.Scale) _ q4 (@Transfer.tr_std q1 Type Inv.Scale) :); (Transfer.doneBase q1 _ q5 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) FQ.Frame) q6 :)
                        exact Transfer.doneClose _ _ q8))) := by
    convert h.pitch.drum using 1
    subst f
    (suffices q0 : ∀ {p : Production}, (Production.frame p).s = p.dial.I from (by
        set_option backward.isDefEq.respectTransparency false in
        have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → FQ.Frame) (q6 : Rep q4 (frameOf p) q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ (frameOf p) _ q5
          (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => Inv.Scale) (fun ρ => ρ.2.s) _ (fixed Inv.Scale) _ q7 (@Transfer.tr_std q4 Type Inv.Scale) :); (Transfer.doneBase q4 _ q8 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 (Type 2) FQ.Frame) q9 :)
        let q19 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty p
        have q27 := fun (q20 : ShelfModel.Stage) => have q25 := (fun (q21 : ShelfModel.Sample → Production) (q22 : Rep q20 p q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ q21
          (@Transfer.Prog.models_empty q20) q22 :); have q24 := (Transfer.Prog.fits _ (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) _ (fixed Gate.Dial) _ q23 (@Transfer.tr_std q20 Type Gate.Dial) :); (Transfer.doneBase q20 _ q24 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 2) Production) q25 :)
        have q28 := Transfer.doneClose _ _ q27
        have q33 := fun (q16 : ShelfModel.Stage) => have q31 := (fun (q17 : ShelfModel.Sample → Gate.Dial) (q18 : Rep q16 (Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) q19
          (fixed Gate.Dial) q28) q17) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ (Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) q19
          (fixed Gate.Dial) q28) _ q17 (@Transfer.Prog.models_empty q16) q18 :); have q30 := (Transfer.Prog.fits _ (fun ρ => Inv.Scale) (fun ρ => ρ.2.I) _ (fixed Inv.Scale) _ q29 (@Transfer.tr_std q16 Type Inv.Scale) :);
          (Transfer.doneBase q16 _ q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type Gate.Dial) q31 :)
        have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 p q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 p) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ (frameOf p) _ (fun i =>
          Production.frame (q2 i)) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q14 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ q19 _ q28 _ q12)) :); have q36 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q15 q34) (fun
          (q35 : ShelfModel.Sample) => @q0 (q2 q35)) :); (Transfer.doneBase q1 _ q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q37 :)
        exact Transfer.doneClose _ _ q39); clear p h runnable; intro p); rfl
  constructor
  · exact ready
  · rw [show (Transfer.Prog.read ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => ℝ) (fun ρ => Nat.cast (delta% ρ.2).s.J) (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty f) (fixed ℝ) (by
                 (set_option backward.isDefEq.respectTransparency false in
                  have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → FQ.Frame) (q3 : Rep q1 f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ f _ q2
                    (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.s.J) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) FQ.Frame) q6 :)
                  exact Transfer.doneClose _ _ q8))) = Drum.J from by rw [←a.1]; (suffices q0 : ∀ (f : FQ.Frame), Eq (α := ℝ) (Nat.cast f.s.J) (Nat.cast f.s.J) from (by
                                                                                     set_option backward.isDefEq.respectTransparency false in
                                                                                     have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → FQ.Frame) (q6 : Rep q4 f q5) =>
                                                                                       have q7 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ f _ q5 (@Transfer.Prog.models_empty q4) q6 :);
                                                                                       have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.s.J) _ (fixed ℝ) _ q7 (@Transfer.tr_std q4 Type ℝ) :);
                                                                                       (Transfer.doneBase q4 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 (Type 2) FQ.Frame) q9 :)
                                                                                     have q21 := fun (q14 : ShelfModel.Stage) => have q19 := (fun (q15 : ShelfModel.Sample → FQ.Frame) (q16 : Rep q14 f q15) =>
                                                                                       have q17 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ f _ q15 (@Transfer.Prog.models_empty q14) q16 :);
                                                                                       have q18 := (Transfer.Prog.fits _ (fun ρ => Inv.Scale) (fun ρ => ρ.2.s) _ (fixed Inv.Scale) _ q17 (@Transfer.tr_std q14 Type Inv.Scale) :);
                                                                                       (Transfer.doneBase q14 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type 2) FQ.Frame) q19 :)
                                                                                     have q22 := Transfer.doneClose _ _ q21
                                                                                     let q23 := Transfer.Prog.read ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Inv.Scale) (fun ρ => ρ.2.s) (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame)
                                                                                       (fixed FQ.Frame) Transfer.Prog.empty f) (fixed Inv.Scale) q22
                                                                                     have q24 := Drum.On._proof_1 q23
                                                                                     let q25 := Transfer.Prog.read ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => ρ.2.J) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale)
                                                                                       (fixed Inv.Scale) Transfer.Prog.empty q23) (fixed ℕ) q24
                                                                                     have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → FQ.Frame) (q3 : Rep q1 f q2) =>
                                                                                       have q12 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ f _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                       have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                                       (fixed ℕ) _ q25 _ (fun i => (q2 i).s.J) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ q24 _ (@Transfer.Prog.models_push q1
                                                                                       (PUnit.{1}) _ _ _ q23 _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ q22 _ q12))) :);
                                                                                       have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q25) _ q26 :); have q29 := (Transfer.finish _ _
                                                                                       (Transfer.tr_eq _ _ _ (hnatCast q25) _ _ q13 q27) (fun (q28 : ShelfModel.Sample) => q0 (q2 q28)) :); (Transfer.doneBase q1 _ q29 :) :);
                                                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) FQ.Frame) q30 :)
                                                                                     exact Transfer.doneClose _ _ q32); clear f e a; intro f); rfl]
    exact Drum.age
  · rw [show (Transfer.Prog.read ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => ℝ) (fun ρ => Nat.cast (delta% ρ.2).s.M) (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty f) (fixed ℝ) (by
                 (set_option backward.isDefEq.respectTransparency false in
                  have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → FQ.Frame) (q3 : Rep q1 f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ f _ q2
                    (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.s.M) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) FQ.Frame) q6 :)
                  exact Transfer.doneClose _ _ q8))) = Drum.M from by rw [←a.2.2.2.1]; (suffices q0 : ∀ (f : FQ.Frame), Eq (α := ℝ) (Nat.cast f.s.M) (Nat.cast f.s.M) from (by
                                                                                           set_option backward.isDefEq.respectTransparency false in
                                                                                           have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → FQ.Frame) (q6 : Rep q4 f q5) =>
                                                                                             have q7 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ f _ q5 (@Transfer.Prog.models_empty q4) q6 :);
                                                                                             have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.s.M) _ (fixed ℝ) _ q7 (@Transfer.tr_std q4 Type ℝ) :);
                                                                                             (Transfer.doneBase q4 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 (Type 2) FQ.Frame) q9 :)
                                                                                           have q21 := fun (q14 : ShelfModel.Stage) => have q19 := (fun (q15 : ShelfModel.Sample → FQ.Frame) (q16 : Rep q14 f q15) =>
                                                                                             have q17 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ f _ q15 (@Transfer.Prog.models_empty q14) q16 :);
                                                                                             have q18 := (Transfer.Prog.fits _ (fun ρ => Inv.Scale) (fun ρ => ρ.2.s) _ (fixed Inv.Scale) _ q17 (@Transfer.tr_std q14 Type Inv.Scale) :);
                                                                                             (Transfer.doneBase q14 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type 2) FQ.Frame) q19 :)
                                                                                           have q22 := Transfer.doneClose _ _ q21
                                                                                           let q23 := Transfer.Prog.read ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Inv.Scale) (fun ρ => ρ.2.s) (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame)
                                                                                             (fixed FQ.Frame) Transfer.Prog.empty f) (fixed Inv.Scale) q22
                                                                                           have q24 := Drum.On._proof_4 q23
                                                                                           let q25 := Transfer.Prog.read ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => ρ.2.M) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale)
                                                                                             (fixed Inv.Scale) Transfer.Prog.empty q23) (fixed ℕ) q24
                                                                                           have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → FQ.Frame) (q3 : Rep q1 f q2) =>
                                                                                             have q12 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ f _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                             have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                                             (fixed ℕ) _ q25 _ (fun i => (q2 i).s.M) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ q24 _ (@Transfer.Prog.models_push q1
                                                                                             (PUnit.{1}) _ _ _ q23 _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ q22 _ q12))) :);
                                                                                             have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q25) _ q26 :); have q29 := (Transfer.finish _ _
                                                                                             (Transfer.tr_eq _ _ _ (hnatCast q25) _ _ q13 q27) (fun (q28 : ShelfModel.Sample) => q0 (q2 q28)) :); (Transfer.doneBase q1 _ q29 :) :);
                                                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) FQ.Frame) q30 :)
                                                                                           exact Transfer.doneClose _ _ q32); clear f e a; intro f); rfl]
    exact Drum.width
  · rw [show (Transfer.Prog.read ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).s.L) (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty f) (fixed ℝ) (by
                 (set_option backward.isDefEq.respectTransparency false in
                  have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → FQ.Frame) (q3 : Rep q1 f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ f _ q2
                    (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.s.L) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) FQ.Frame) q6 :)
                  exact Transfer.doneClose _ _ q8))) = Drum.L from Eq.trans (by (suffices q0 : ∀ (f : FQ.Frame), f.s.L = f.s.L from (by
                                                                                    set_option backward.isDefEq.respectTransparency false in
                                                                                    have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → FQ.Frame) (q6 : Rep q4 f q5) => have q7 := (Transfer.Prog.models_push _
                                                                                      (fun ρ => FQ.Frame) (fixed FQ.Frame) _ f _ q5 (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.s.L) _
                                                                                      (fixed ℝ) _ q7 (@Transfer.tr_std q4 Type ℝ) :); (Transfer.doneBase q4 _ q8 :) :);
                                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 (Type 2) FQ.Frame) q9 :)
                                                                                    have q21 := fun (q14 : ShelfModel.Stage) => have q19 := (fun (q15 : ShelfModel.Sample → FQ.Frame) (q16 : Rep q14 f q15) =>
                                                                                      have q17 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ f _ q15 (@Transfer.Prog.models_empty q14) q16 :);
                                                                                      have q18 := (Transfer.Prog.fits _ (fun ρ => Inv.Scale) (fun ρ => ρ.2.s) _ (fixed Inv.Scale) _ q17 (@Transfer.tr_std q14 Type Inv.Scale) :);
                                                                                      (Transfer.doneBase q14 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type 2) FQ.Frame) q19 :)
                                                                                    have q22 := Transfer.doneClose _ _ q21
                                                                                    have q23 := Drum.On._proof_6 (Transfer.Prog.read ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Inv.Scale) (fun ρ => ρ.2.s) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                      FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty f) (fixed Inv.Scale) q22)
                                                                                    have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → FQ.Frame) (q3 : Rep q1 f q2) =>
                                                                                      have q12 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ f _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                      have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ q23 _
                                                                                      (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ q22 _ q12)) :);
                                                                                      have q26 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q13 q24) (fun (q25 : ShelfModel.Sample) => q0 (q2 q25)) :);
                                                                                      (Transfer.doneBase q1 _ q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) FQ.Frame) q27 :)
                                                                                    exact Transfer.doneClose _ _ q29); clear f e a; intro f); rfl) a.2.2.2.2.2]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 50 rfl)
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.one q4
     have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 17) (Ej 50) q5) (@Iff.refl _) q2
     have q7 := Tropic.Step.cmp_link q4 (Scale.v (EjS 50)) (Ej 50) q5 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
     have q8 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 16) 17 rfl)
     have q9 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 16) (Ej 17) q5) (@Iff.refl _) q8
     let q10 := Tropic.Step.cost q4 (Scale.v (EjS 17))
     have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q12 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q10) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.v (EjS 17)) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4
       (fun h => Ej 16) fun h => Tropic.Step.cost q4 (Ej 16)) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 17)))) }) 1 q5 11 rfl rfl
     have q13 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q12)
     have q14 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Ej 16) (Scale.v (View.level v))) _ q13
     have q16 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 6 _ 11 rfl rfl) q5 _ q12 1 2 (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 _ _ _
       (@Tropic.spot_intro q4 _ 7 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
     have q17 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q10) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.v (EjS 17)) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4
       (fun h => Ej 16) fun h => Tropic.Step.cost q4 (Ej 16)) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 17)))) }) 2 (Scale.v (EjS 17)) 11 rfl rfl
     have q18 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q10) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.v (EjS 17)) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4
       (fun h => Ej 16) fun h => Tropic.Step.cost q4 (Ej 16)) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 17)))) }) 7 (Tropic.Op.sub q4 2 (Scale.v (EjS 17))) 11 rfl rfl
     have q19 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v (EjS 17)))) (Tropic.Op.leSub q4 2 (Scale.v (EjS 17))) (Scale.two_le (EjS 17))
     have q22 := fun (q15 : ¬Tropic.Promo q4 true q5 (Scale.v (EjS 17))) => have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q17 q15) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q18 q19) :);
       (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q10) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.v (EjS 17)) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h =>
          Ej 16) fun h => Tropic.Step.cost q4 (Ej 16)) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 17)))) }) true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) q12 (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7))
          (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))))
          (Tropic.Lin.plus _ _ _ _ _ q16 _ q20) 1 (@Tropic.checked q4 _ _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
     have q23 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q22)
     let q24 := Tropic.Step.two q4
     have q25 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Ej 16) (Scale.v (View.level v)))
     have q26 := Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q12 (And.left (View.range v)) (Tropic.Step.cmp_link _ q24 _ _ q23 q7) (Tropic.Mag.rightMark _ _ _ _ q25)
     have q30 := fun (q28 : Tropic.Good q4 false false q10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q28)
     have q36 := fun (q27 : Tropic.Cmp q4 q24 q10 q5) => have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q10 11 rfl rfl) _ _ q12 q27 q30 (Tropic.Mag.twoMark q4 (Ej 16)) :); have q32 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q4 _ _ _ q13) _ q31 :); have q33 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q10 11 rfl rfl) _ q32 (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _
       (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) _ _ q12 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q33 :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) q9 q7 _ q34
       (@Tropic.checked q4 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q35 :)
     have q37 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q10) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.v (EjS 17)) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4
       (fun h => Ej 16) fun h => Tropic.Step.cost q4 (Ej 16)) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 17)))) }) 0 q10 11 rfl rfl
     have q38 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Ej 16) (Scale.v (View.level v)))
     have q39 := Tropic.Mag.weak _ _ _ q24 _ _ q37 _ _ q17 (Tropic.Step.cost_ub _ _ q36) q30 q38
     have q40 := Tropic.Mag.plus _ _ _ _ q14 _ (Tropic.Mag.plus _ _ _ _ q26 _ q39)
     have q41 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl) _ q40 (@Tropic.checked q4 _ _ 11 rfl rfl)
     have q42 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q10) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.v (EjS 17)) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4
       (fun h => Ej 16) fun h => Tropic.Step.cost q4 (Ej 16)) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 17)))) }) 3 (Ej 17) 11 rfl rfl
     have q43 := Tropic.Mag.weak _ _ _ _ _ _ q42 _ _ q12 (And.right (EjS_cmp 17)) (Tropic.Step.cmp_z _ _ _ _ q9) q41
     have q44 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q10) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.v (EjS 17)) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4
       (fun h => Ej 16) fun h => Tropic.Step.cost q4 (Ej 16)) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 17)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
     have q45 := Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q42 q9 q7 _ q43 q44
     have q46 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 16 rfl)
     have q47 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 16) q5) (@Iff.refl _) q46
     have q48 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q10) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.v (EjS 17)) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4
       (fun h => Ej 16) fun h => Tropic.Step.cost q4 (Ej 16)) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 17)))) }) 4 (Ej 16) 11 rfl rfl
     have q49 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q10) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.v (EjS 17)) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4
       (fun h => Ej 16) fun h => Tropic.Step.cost q4 (Ej 16)) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 17)))) }) 5 (Tropic.Step.cost q4 (Ej 16)) 11 rfl rfl
     have q50 := Tropic.Mag.weak _ _ _ q24 _ _ q48 _ _ q49 (Tropic.Step.cost_lb q4 (Ej 16)) (Tropic.Step.cmp_z _ _ _ _ q47) q38
     have q51 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) (@Tropic.Mag.leftMark q4 _ _ _ q25)) _ q50
     have q52 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (Tropic.Mag.ofOne _ _ _ q12)) _ q51
     have q55 := fun (q1 : ¬Grow (Scale.v (View.level v)) Drum.L 1) => have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) q1 q7 _ q52 (@Tropic.checked q4 _ _ 11 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q45 q53) :)
     exact Classical.byContradiction q55)
  · rw [show (Transfer.Prog.read ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => ℝ) (fun ρ => Nat.cast (delta% ρ.2).s.G) (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty f) (fixed ℝ) (by
                 (set_option backward.isDefEq.respectTransparency false in
                  have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → FQ.Frame) (q3 : Rep q1 f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ f _ q2
                    (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.s.G) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) FQ.Frame) q6 :)
                  exact Transfer.doneClose _ _ q8))) = Drum.G from by rw [←a.2.2.1]; (suffices q0 : ∀ (f : FQ.Frame), Eq (α := ℝ) (Nat.cast f.s.G) (Nat.cast f.s.G) from (by
                                                                                         set_option backward.isDefEq.respectTransparency false in
                                                                                         have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → FQ.Frame) (q6 : Rep q4 f q5) =>
                                                                                           have q7 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ f _ q5 (@Transfer.Prog.models_empty q4) q6 :);
                                                                                           have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.s.G) _ (fixed ℝ) _ q7 (@Transfer.tr_std q4 Type ℝ) :);
                                                                                           (Transfer.doneBase q4 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 (Type 2) FQ.Frame) q9 :)
                                                                                         have q21 := fun (q14 : ShelfModel.Stage) => have q19 := (fun (q15 : ShelfModel.Sample → FQ.Frame) (q16 : Rep q14 f q15) =>
                                                                                           have q17 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ f _ q15 (@Transfer.Prog.models_empty q14) q16 :);
                                                                                           have q18 := (Transfer.Prog.fits _ (fun ρ => Inv.Scale) (fun ρ => ρ.2.s) _ (fixed Inv.Scale) _ q17 (@Transfer.tr_std q14 Type Inv.Scale) :);
                                                                                           (Transfer.doneBase q14 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type 2) FQ.Frame) q19 :)
                                                                                         have q22 := Transfer.doneClose _ _ q21
                                                                                         let q23 := Transfer.Prog.read ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Inv.Scale) (fun ρ => ρ.2.s) (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame)
                                                                                           (fixed FQ.Frame) Transfer.Prog.empty f) (fixed Inv.Scale) q22
                                                                                         have q24 := Drum.On._proof_3 q23
                                                                                         let q25 := Transfer.Prog.read ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => ρ.2.G) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale)
                                                                                           (fixed Inv.Scale) Transfer.Prog.empty q23) (fixed ℕ) q24
                                                                                         have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → FQ.Frame) (q3 : Rep q1 f q2) =>
                                                                                           have q12 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ f _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                           have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                                           (fixed ℕ) _ q25 _ (fun i => (q2 i).s.G) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ q24 _ (@Transfer.Prog.models_push q1
                                                                                           (PUnit.{1}) _ _ _ q23 _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ q22 _ q12))) :);
                                                                                           have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q25) _ q26 :); have q29 := (Transfer.finish _ _
                                                                                           (Transfer.tr_eq _ _ _ (hnatCast q25) _ _ q13 q27) (fun (q28 : ShelfModel.Sample) => q0 (q2 q28)) :); (Transfer.doneBase q1 _ q29 :) :);
                                                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) FQ.Frame) q30 :)
                                                                                         exact Transfer.doneClose _ _ q32); clear f e a; intro f); rfl]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 50 rfl)
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.one q4
     have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 17) (Ej 50) q5) (@Iff.refl _) q2
     have q7 := Tropic.Step.cmp_link q4 (Scale.v (EjS 50)) (Ej 50) q5 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
     let q11 := Tropic.Step.two q4
     let q12 := Q 510000000
     let q13 := Ej 55
     let q14 := Tropic.Step.cost q4 (Scale.v (EjS 50))
     let q15 := Tropic.Step.cost q4 (Scale.v (View.level v))
     have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q17 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q14) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v (EjS 50))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q15)
                                        fun h => Scale.v (View.level v)) (Tropic.fork q4 5 (fun h => q13) fun h => hnatCast Drum.G))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h => q12) fun h => Tropic.Op.sub q4
       (hnatCast Drum.G) q13) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (Ej 0) q13) fun h => Ej 0)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => Tropic.Op.sub q4 (Ej 0) q12) fun h => 2) (Tropic.fork q4 13 (fun h => Tropic.Op.sub q4 2
       (Scale.v (View.level v))) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 50))))) }
     have q18 := Tropic.spot_intro q4 q17 9 (Tropic.Op.sub q4 (Ej 0) q13) 15 rfl rfl
     have q19 := Tropic.Lin.radd _ _ _ _ q18 _ _ (Tropic.spot_intro q4 q17 5 q13 15 rfl rfl) _ _ (Tropic.spot_intro q4 q17 10 (Ej 0) 15 rfl rfl) (Tropic.Op.subRow q4 (Ej 0) q13)
     have q20 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 q17 _ _ (@Tropic.spot_intro q4 q17 11 _ 15 rfl rfl) q12 _ (@Tropic.spot_intro q4 q17 7 q12 15 rfl rfl) _ _ (Tropic.spot_intro q4 q17 10 (Ej 0) 15 rfl rfl)
       (@Tropic.Op.subRow q4 _ q12))
     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 8 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 5 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 15 rfl rfl)
       (@Tropic.Op.subRow q4 _ _))) _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20)
     have q22 := Tropic.spot_intro q4 q17 6 (hnatCast Drum.G) 15 rfl rfl
     have q24 := Tropic.spot_intro q4 q17 8 (Tropic.Op.sub q4 (hnatCast Drum.G) q13) 15 rfl rfl
     have q25 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q13) (@EjN_cast _))
     have q26 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) q13)) (Tropic.Op.leSub q4 (Ej 0) q13) (@And.left _ _ (@Ej_trigger _))
     have q27 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q12)) (Tropic.Op.eqSub q4 (Ej 0) q12) (And.left (And.right (Ej_trigger 0)))
     have q28 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q4 q17 11 _ 15 rfl rfl) (Tropic.Step.of_zero _ _ false q27)
     have q29 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q18 q26) (Tropic.Pack.spot (Nat.pow 15 11)) q28
     have q30 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q24 q25) _ q29
     have q32 := fun (q10 : ¬Tropic.Cmp q4 q11 q12 (hnatCast Drum.G)) => have q23 := (Tropic.Lin.plus q4 q17 true q12 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8))
       (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 15 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))))))
       (Tropic.Lin.ofZero _ _ true q12 _ q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q22 q10) :);
       (Tropic.Lin.finish q4 q17 true q12 true (Tropic.Pack.spot (Nat.pow 15 7)) (@Tropic.spot_intro q4 _ 7 q12 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot
          (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 15 10))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))
          (Tropic.Pack.spot (Nat.pow 15 11))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q30) 0 (@Tropic.checked q4 q17 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q12) (@And.left _ _ (@Q_large _))) :)
     have q35 := fun (q33 : Tropic.Good q4 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q4 true true q12) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q12) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q12 true q33)
     have q36 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q35
     have q37 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q17 1 q5 15 rfl rfl)
     have q38 := Tropic.Mag.ofUnit _ _ (Ej 50) _ (Tropic.Mag.negUnit _ _ _ q37)
     have q39 := Tropic.spot_intro q4 q17 4 (Scale.v (View.level v)) 15 rfl rfl
     have q41 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q37)
     have q44 := fun (q42 : Tropic.Good q4 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q42)
     have q48 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q17 7 q12 15 rfl rfl) _ _ q22 (Classical.byContradiction q32) q35 (Tropic.Mag.rootMark q4 q11)
     have q49 := @Iff.mp _ (¬Tropic.Cmp q4 q11 q12 q5) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q50 := Tropic.checked q4 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) 15 rfl rfl
     have q55 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 q17 _ (@Tropic.Lin.rscale q4 q17 _ _ (@Tropic.spot_intro q4 q17 12 _ 15 rfl rfl) q5 _ (Tropic.spot_intro q4 q17 1 q5 15 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _
       (@Tropic.Lin.radd q4 q17 _ _ (@Tropic.spot_intro q4 q17 13 _ 15 rfl rfl) _ _ q39 _ _ (@Tropic.spot_intro q4 q17 12 _ 15 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
     have q56 := Tropic.spot_intro q4 q17 13 (Tropic.Op.sub q4 2 (Scale.v (View.level v))) 15 rfl rfl
     have q57 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v (View.level v)))) (Tropic.Op.leSub q4 2 (Scale.v (View.level v))) (Scale.two_le (View.level v))
     have q60 := fun (q54 : ¬Tropic.Promo q4 true q5 (Scale.v (View.level v))) => have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q39 q54) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q56 q57) :); (Tropic.Lin.finish q4 q17 true q5 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q4 q17 1 q5 15 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                             (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 15 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 15 13))))) (Tropic.Lin.plus _ _ _ _ _ q55 _ q58) 1 (@Tropic.checked q4 q17 _ 15 rfl rfl) (Tropic.Step.pos_one q4) :)
     have q61 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q60)
     have q62 := Tropic.spot_intro q4 q17 2 (Scale.v (EjS 50)) 15 rfl rfl
     have q67 := fun (q65 : Tropic.Good q4 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q65)
     have q79 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 q17 _ (@Tropic.Lin.rscale q4 q17 _ _ (@Tropic.spot_intro q4 q17 12 _ 15 rfl rfl) q5 _ (Tropic.spot_intro q4 q17 1 q5 15 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _
       (@Tropic.Lin.radd q4 q17 _ _ (@Tropic.spot_intro q4 q17 14 _ 15 rfl rfl) _ _ q62 _ _ (@Tropic.spot_intro q4 q17 12 _ 15 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
     have q80 := Tropic.spot_intro q4 q17 14 (Tropic.Op.sub q4 2 (Scale.v (EjS 50))) 15 rfl rfl
     have q81 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v (EjS 50)))) (Tropic.Op.leSub q4 2 (Scale.v (EjS 50))) (Scale.two_le (EjS 50))
     have q84 := fun (q78 : ¬Tropic.Promo q4 true q5 (Scale.v (EjS 50))) => have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q62 q78) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 15 14))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q80 q81) :); (Tropic.Lin.finish q4 q17 true q5 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q4 q17 1 q5 15 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                             (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 15 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 15 14))))) (Tropic.Lin.plus _ _ _ _ _ q79 _ q82) 1 (@Tropic.checked q4 q17 _ 15 rfl rfl) (Tropic.Step.pos_one q4) :)
     have q85 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q84)
     have q86 := Tropic.Mag.weak _ _ _ _ _ _ q62 _ _ (Tropic.spot_intro q4 q17 1 q5 15 rfl rfl) (@And.left _ _ (@EjS_cmp _)) (Tropic.Step.cmp_link _ q11 _ _ q85 q7) (Tropic.Mag.rootMark q4 (Ej 50))
     have q94 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q4 q17 _ (@Tropic.Lin.radd q4 q17 _ _ q24 q13 _ (Tropic.spot_intro q4 q17 5 q13 15 rfl rfl) _ _ q22 (@Tropic.Op.subRow q4 _ q13)))
     have q98 := fun (q96 : ¬Tropic.Promo q4 true q12 q13) => Tropic.Lin.finish q4 q17 true q12 true (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro q4 q17 7 q12 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))
       (Tropic.Pack.spot (Nat.pow 15 11)))) (@Tropic.Lin.plus q4 q17 _ q12 _ (@Tropic.Lin.plus q4 q17 _ q12 _ (@Tropic.Lin.ofZero q4 q17 _ q12 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20)) _ (@Tropic.Lin.ofNotPromo q4 q17 q12 _ q13 _
       (Tropic.spot_intro q4 q17 5 q13 15 rfl rfl) q96)) _ q29) 0 (@Tropic.checked q4 q17 _ 15 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q12) (@And.left _ _ (@Q_large _)))
     have q99 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q98)
     have q101 := fun (q93 : ¬Tropic.Cmp q4 q11 q13 (hnatCast Drum.G)) => have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q22 q93) (Tropic.Pack.spot
       (Nat.pow 15 8)) (@Tropic.Lin.ofGood q4 q17 _ q13 _ _ _ q24 q25) :); (Tropic.Lin.finish q4 q17 true q13 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q4 q17 5 q13 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))
                                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Lin.plus _ _ _ _ _ q94 _ q95) 0
                                                                              (@Tropic.checked q4 q17 _ 15 rfl rfl) q99 :)
     have q102 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 50) 55 rfl)
     have q103 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 50) q13 q5) (@Iff.refl _) q102
     have q104 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q17 5 q13 15 rfl rfl) _ _ q22 (Classical.byContradiction q101) (Tropic.Step.cmp_z _ _ _ _ q103) (Tropic.Mag.twoMark q4 (Ej 50))
     have q105 := Tropic.checked q4 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) 15 rfl rfl
     have q107 := fun (q1 : ¬Much (Scale.v (View.level v)) 1 (hnatCast Drum.G)) => have q9 := (fun (q8 : ¬Tropic.Cmp q4 (Scale.v (View.level v)) (hnatCast Drum.G) q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q8) :); have q52 := (fun
       (q40 : Tropic.Cmp q4 q11 q15 q5) => have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q17 3 q15 15 rfl rfl) _ _ (Tropic.spot_intro q4 q17 1 q5 15 rfl rfl) q40 q44 (Tropic.Mag.rootMark q4 q11) :);
       have q46 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q17 3 q15 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q41 _ q45) (@Tropic.checked q4 q17 _ 15 rfl rfl) :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _
       (Tropic.spot_intro q4 q17 1 q5 15 rfl rfl) (Classical.byContradiction q9) q36 q46 :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 1 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q17 7 q12 15 rfl rfl) q49 q7 _
       (Tropic.Mag.plus _ _ _ _ q47 _ q48) q50 :); (Tropic.Mag.finish _ _ q51 :) :); have q53 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q4 q17 3 q15 15 rfl rfl) _ _ q39 (Tropic.Step.cost_ub _ _ q52) q44 (Tropic.Mag.twoMark q4
       (Ej 50)) :); have q64 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q4 q17 3 q15 15 rfl rfl) _ _ q39 (Tropic.Step.cost_ub _ _ q52) q44 (Tropic.Mag.rootMark q4 q11) :); have q76 := (fun (q63 : Tropic.Cmp q4 q11 q14 q5) =>
       have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q17 0 q14 15 rfl rfl) _ _ (Tropic.spot_intro q4 q17 1 q5 15 rfl rfl) q63 q67 (Tropic.Mag.rootMark q4 q11) :); have q69 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q4 q17 0 q14 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q41 _ q68) (@Tropic.checked q4 q17 _ 15 rfl rfl) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q4 q17 1 q5 15 rfl rfl) (And.right
       (View.range v)) (Tropic.Step.cmp_link _ q11 _ _ q61 q7) q69 :); have q71 := (Tropic.Mag.plus _ _ _ _ q41 _ (Tropic.Mag.plus _ _ _ _ q64 _ q70) :); have q72 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q4 q17 3 q15 15 rfl rfl) _ q71 (@Tropic.checked q4 q17 _ 15 rfl rfl) :); have q73 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q4 q17 3 q15 15 rfl rfl) q72 :); have q74 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.ofUnit _ _ q11 _ q37) _ q73 :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 1 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q17 3 q15 15 rfl rfl) q52 q7 _ q74
       (@Tropic.checked q4 q17 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q75 :) :); have q77 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q4 q17 0 q14 15 rfl rfl) _ _ q62 (Tropic.Step.cost_ub _ _ q76) q67 (Tropic.Mag.twoMark q4
       (Ej 50)) :); have q87 := (Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.plus _ _ _ _ q77 _ q86) :); have q88 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q17 0 q14 15 rfl rfl) _ q87 (@Tropic.checked q4 q17 _ 15 rfl rfl) :);
       have q89 := (Tropic.Mag.weak _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q4 q17 1 q5 15 rfl rfl) (And.right (View.range v)) (Tropic.Step.cmp_link _ q11 _ _ q61 q7) q88 :); have q90 := (Tropic.Mag.plus _ _ _ _ q38 _
       (Tropic.Mag.plus _ _ _ _ q53 _ q89) :); have q91 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q17 3 q15 15 rfl rfl) _ q90 (@Tropic.checked q4 q17 _ 15 rfl rfl) :); have q92 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _
       (Tropic.spot_intro q4 q17 1 q5 15 rfl rfl) (Classical.byContradiction q9) q36 q91 :); have q106 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 1 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q17 5 q13 15 rfl rfl) q103 q7 _
       (Tropic.Mag.plus _ _ _ _ q92 _ q104) q105 :); (Tropic.Mag.finish _ _ q106 :)
     exact Classical.byContradiction q107)
  · constructor
    have := h.sound.light_raw v
    convert v.level.light_mod h.sound.primes using 1
    subst f
    (suffices q0 : ∀ {p : Production}, Eq (α := ℝ) (Nat.cast (Finset.card (α := (Production.frame p).Label) (Production.frame p).labels)) (Nat.cast (Finset.card p.primes)) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q4 := Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty (frameOf p)
        let q5 := Transfer.Prog.readType ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => ρ.2.Label) q4
        let q6 := HFinset q5
        have q17 := fun (q7 : ShelfModel.Stage) => have q15 := (fun (q8 : ShelfModel.Sample → FQ.Frame) (q9 : Rep q7 (frameOf p) q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ (frameOf p) _ q8
          (@Transfer.Prog.models_empty q7) q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Label) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => (q8 i).Label)
          (@Transfer.Prog.models_empty q7) q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q12 :); have q14 := (@Transfer.Prog.fits q7 ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Finset ρ.2.Label) (fun ρ =>
          ρ.2.labels) q4 q6 (fun i => ⟨PUnit.unit, q8 i⟩) q10 q13 :); (Transfer.doneBase q7 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 2) FQ.Frame) q15 :)
        have q18 := Transfer.doneClose _ _ q17
        let q19 := Transfer.Prog.read ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Finset ρ.2.Label) (fun ρ => ρ.2.labels) q4 q6 q18
        let q20 := HFinset.card q19
        let q30 := (sound h).primes
        let q31 := HFinset.card q30
        have q45 := fun (q1 : ShelfModel.Stage) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q1)
          (@Transfer.tr_std q1 Type Nat.Primes) :); have q43 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 p q2) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 p) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ (frameOf p) _ (fun i =>
          Production.frame (q2 i)) (@Transfer.Prog.models_empty q1) q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Label) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _
          (fun i => (Production.frame (q2 i)).Label) (@Transfer.Prog.models_empty q1) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q6 _ q19 _ (fun i => (Production.frame (q2 i)).labels) q25
          (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q23) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 q5 q19) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => Finset.card
          (Production.frame (q2 i)).labels) (@Transfer.Prog.models_empty q1) q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q20) _ q28 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
          (sceneOf._proof_1 p) _ q21 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf p) _ (fun i => (q2 i).toScenery) (@Transfer.Prog.models_empty q1) q33 :);
          have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_7 (sceneOf p)) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset hPrimes) _ q30 _ (fun i => (q2 i).primes) q32 q35 :);
          have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 hPrimes q30) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q31 _ (fun i => Finset.card (q2 i).primes)
          (@Transfer.Prog.models_empty q1) q37 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q31) _ q38 :); have q40 := (Transfer.tr_eq _ _ (hnatCast q20) (hnatCast q31) _ _ q29 q39 :);
          have q42 := (Transfer.finish _ _ q40 (fun (q41 : ShelfModel.Sample) => @q0 (q2 q41)) :); (Transfer.doneBase q1 _ q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q43 :)
        exact Transfer.doneClose _ _ q45); clear p h runnable this a; intro p); rfl
  · have : HFinite (Transfer.Prog.readType ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => (delta% ρ.2).K.V) (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty f)) := by 
                                  (suffices q0 : ∀ (f : FQ.Frame), Finite f.K.V from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      let q4 := Transfer.Prog.readType ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => ρ.2.K.V) (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty f)
                                      have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → FQ.Frame) (q3 : Rep q1 f q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame)
                                        (fixed FQ.Frame) _ f _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                        (GermKit.U.standard Type) _ q4 _ (fun i => (q2 i).K.V) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q7 :); have q10 := (Transfer.finish _ _
                                        (Transfer.tr_fact (IsHFinite q4) _ q8) (fun (q9 : ShelfModel.Sample) => q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) FQ.Frame) q11 :)
                                      exact Transfer.doneClose _ _ q13); clear f e a; intro f); infer_instance
    rw [testable_iff_card]
    have m : (hcard (Transfer.Prog.readType ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => (delta% ρ.2).K.V) (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame)
      (fixed FQ.Frame) Transfer.Prog.empty f)) : ℝˢ) = HFinset.card h.sound.primes * h.sound.k.dg := by
      subst f; (suffices q0 : ∀ {p : Production}, Nat.cast (Nat.card (Production.frame p).K.V) = HMul.hMul (α := ℝ) (Nat.cast (Finset.card p.primes)) (Nat.cast (Module.finrank ℚ p.K)) from (by
                   set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1
                   let q4 := Transfer.Prog.readType ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => ρ.2.K.V) (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty (frameOf p))
                   let q5 := hcard q4
                   let q14 := (sound h).primes
                   let q15 := HFinset.card q14
                   let q16 : (Hy ℝ) := hnatCast q15
                   let q17 := (sound h).k
                   have q18 := @instMulHy._proof_1 ℝ Real.instMul q16 (NF.dg q17)
                   have q37 := fun (q1 : ShelfModel.Stage) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q1)
                     (@Transfer.tr_std q1 Type Nat.Primes) :); have q35 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 p q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 p) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ (frameOf p) _ (fun i =>
                     Production.frame (q2 i)) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
                     (GermKit.U.standard Type) _ q4 _ (fun i => (Production.frame (q2 i)).K.V) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q4) _ q10 :);
                     have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => Nat.card (Production.frame (q2 i)).K.V) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
                     (@hnatCast._proof_1 ℝ Real.instNatCast q5) _ q12 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 p) _ q6 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _
                     (sceneOf p) _ (fun i => (q2 i).toScenery) (@Transfer.Prog.models_empty q1) q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_7 (sceneOf p)) _ q21 :); have q23 := (Transfer.Prog.models_push _
                     (fun ρ => Finset ρ.2) (HFinset hPrimes) _ q14 _ (fun i => (q2 i).primes) q19 q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 hPrimes q14) _ q23 :); have q25 := (Transfer.Prog.models_push _
                     (fun ρ => ℕ) (fixed ℕ) _ q15 _ (fun i => Finset.card (q2 i).primes) (@Transfer.Prog.models_empty q1) q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q15) _ q25 :);
                     have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q16 _ (fun i => Nat.cast (Finset.card (q2 i).primes)) (@Transfer.Prog.models_empty q1) q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _
                     (snapshot._proof_1 (sceneOf p)) _ q21 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q17 _ (fun i => (q2 i).toStationField) (@Transfer.Prog.models_empty q1) q28 :);
                     have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q17) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.dg q17) _ (fun i => Nat.cast (Module.finrank ℚ (q2 i).K)) q27 q30 :);
                     have q32 := (Transfer.tr_eq _ _ (hnatCast q5) _ _ _ q13 (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q31) :); have q34 := (Transfer.finish _ _ q32 (fun (q33 : ShelfModel.Sample) => @q0 (q2 q33)) :);
                     (Transfer.doneBase q1 _ q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q35 :)
                   exact Transfer.doneClose _ _ q37); clear p h runnable a this; intro p)
      change ((Nat.card p.retain) : ℝ) = _
      rw [Nat.card_eq_fintype_card,Fintype.card_coe]
      exact_mod_cast p.retain_card
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 : (Hy ℝ) := hnatCast (hcard (Transfer.Prog.readType ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => ρ.2.K.V) (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty f)))
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.one q5
     have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
     let q9 := Cloud 630000000
     have q10 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 3 (fun h => q9) fun h =>
                                           Cloud 1))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH)) (Tropic.fork q5 8 (fun h_1 =>
       Tropic.Op.sub q5 (hnatCast (HFinset.card (sound h).primes) * NF.dg (sound h).k) q9) (Tropic.fork q5 9 (fun h_1 => hnatCast (HFinset.card (sound h).primes) * NF.dg (sound h).k) fun h_1 => Tropic.Op.sub q5 q2 (hnatCast (HFinset.card
       (sound h).primes) * NF.dg (sound h).k)))) }) 2 (Tropic.Step.cost q5 q9) 11 rfl rfl
     have q11 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 horizonH q9) (Cloud 1))
     have q12 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11)
     have q13 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 11 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q10 q12)
     have q16 := fun (q14 : Tropic.Good q5 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q5 true true q9) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q9) (@And.left _ _ (@Cloud_growth _)) (Tropic.Step.of_zero q5 q9 true q14)
     let q17 := Tropic.Step.two q5
     have q18 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 3 (fun h => q9) fun h =>
                                           Cloud 1))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH)) (Tropic.fork q5 8 (fun h_1 =>
       Tropic.Op.sub q5 (hnatCast (HFinset.card (sound h).primes) * NF.dg (sound h).k) q9) (Tropic.fork q5 9 (fun h_1 => hnatCast (HFinset.card (sound h).primes) * NF.dg (sound h).k) fun h_1 => Tropic.Op.sub q5 q2 (hnatCast (HFinset.card
       (sound h).primes) * NF.dg (sound h).k)))) }) 3 q9 11 rfl rfl
     have q19 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 horizonH q9) (Cloud 1))
     have q20 := Tropic.Mag.weak _ _ _ q17 _ _ q18 _ _ q10 (Tropic.Step.cost_lb q5 q9) q16 q19
     have q22 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 8 _ 11 rfl rfl) q9 _ q18 _ _ (@Tropic.spot_intro q5 _ 9 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q9)) _
       (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 10 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 9 _ 11 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
     have q24 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 3 (fun h => q9) fun h =>
                                           Cloud 1))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH)) (Tropic.fork q5 8 (fun h_1 =>
       Tropic.Op.sub q5 (hnatCast (HFinset.card (sound h).primes) * NF.dg (sound h).k) q9) (Tropic.fork q5 9 (fun h_1 => hnatCast (HFinset.card (sound h).primes) * NF.dg (sound h).k) fun h_1 => Tropic.Op.sub q5 q2 (hnatCast (HFinset.card
       (sound h).primes) * NF.dg (sound h).k)))) }) 10 (Tropic.Op.sub q5 q2 (hnatCast (HFinset.card (sound h).primes) * NF.dg (sound h).k)) 11 rfl rfl
     have q25 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) m)
     have q26 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 3 (fun h => q9) fun h =>
                                           Cloud 1))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH)) (Tropic.fork q5 8 (fun h_1 =>
       Tropic.Op.sub q5 (hnatCast (HFinset.card (sound h).primes) * NF.dg (sound h).k) q9) (Tropic.fork q5 9 (fun h_1 => hnatCast (HFinset.card (sound h).primes) * NF.dg (sound h).k) fun h_1 => Tropic.Op.sub q5 q2 (hnatCast (HFinset.card
       (sound h).primes) * NF.dg (sound h).k)))) }) 8 (Tropic.Op.sub q5 (hnatCast (HFinset.card (sound h).primes) * NF.dg (sound h).k) q9) 11 rfl rfl
     have q27 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (hnatCast (HFinset.card (sound h).primes) * NF.dg (sound h).k) q9)) (@Tropic.Op.leSub q5 _ q9) (Soundstage.place_capacity (sound h))
     have q28 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q26 q27) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q24 q25)
     have q36 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 3 (fun h => q9) fun h =>
                                           Cloud 1))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH)) (Tropic.fork q5 8 (fun h_1 =>
       Tropic.Op.sub q5 (hnatCast (HFinset.card (sound h).primes) * NF.dg (sound h).k) q9) (Tropic.fork q5 9 (fun h_1 => hnatCast (HFinset.card (sound h).primes) * NF.dg (sound h).k) fun h_1 => Tropic.Op.sub q5 q2 (hnatCast (HFinset.card
       (sound h).primes) * NF.dg (sound h).k)))) }) 0 q6 11 rfl rfl
     have q37 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 3 (fun h => q9) fun h =>
                                           Cloud 1))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH)) (Tropic.fork q5 8 (fun h_1 =>
       Tropic.Op.sub q5 (hnatCast (HFinset.card (sound h).primes) * NF.dg (sound h).k) q9) (Tropic.fork q5 9 (fun h_1 => hnatCast (HFinset.card (sound h).primes) * NF.dg (sound h).k) fun h_1 => Tropic.Op.sub q5 q2 (hnatCast (HFinset.card
       (sound h).primes) * NF.dg (sound h).k)))) }) 1 q2 11 rfl rfl
     have q38 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 3 (fun h => q9) fun h => Cloud 1)))
                                        (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH)) (Tropic.fork q5 8 (fun h_1 =>
       Tropic.Op.sub q5 (hnatCast (HFinset.card (sound h).primes) * NF.dg (sound h).k) q9) (Tropic.fork q5 9 (fun h_1 => hnatCast (HFinset.card (sound h).primes) * NF.dg (sound h).k) fun h_1 => Tropic.Op.sub q5 q2 (hnatCast (HFinset.card
       (sound h).primes) * NF.dg (sound h).k)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
     have q40 := @Nat.le_of_ble_eq_true (Nat.succ 1) 630000000 rfl
     have q41 := @Iff.mp _ (¬Tropic.Cmp q5 q9 (Cloud 1) q6) (@Iff.refl _) (Cloud_gap q40)
     have q42 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 3 (fun h => q9) fun h =>
                                           Cloud 1))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH)) (Tropic.fork q5 8 (fun h_1 =>
       Tropic.Op.sub q5 (hnatCast (HFinset.card (sound h).primes) * NF.dg (sound h).k) q9) (Tropic.fork q5 9 (fun h_1 => hnatCast (HFinset.card (sound h).primes) * NF.dg (sound h).k) fun h_1 => Tropic.Op.sub q5 q2 (hnatCast (HFinset.card
       (sound h).primes) * NF.dg (sound h).k)))) }) 4 (Cloud 1) 11 rfl rfl
     have q43 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 3 (fun h => q9) fun h =>
                                           Cloud 1))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH)) (Tropic.fork q5 8 (fun h_1 =>
       Tropic.Op.sub q5 (hnatCast (HFinset.card (sound h).primes) * NF.dg (sound h).k) q9) (Tropic.fork q5 9 (fun h_1 => hnatCast (HFinset.card (sound h).primes) * NF.dg (sound h).k) fun h_1 => Tropic.Op.sub q5 q2 (hnatCast (HFinset.card
       (sound h).primes) * NF.dg (sound h).k)))) }) 5 (Tropic.Step.cost q5 (Cloud 1)) 11 rfl rfl
     have q44 := Tropic.Mag.weak _ _ _ q17 _ _ q42 _ _ q43 (Tropic.Step.cost_lb q5 (Cloud 1)) (Tropic.Step.cmp_z _ _ _ _ q41) q19
     have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q11)) _ q44
     have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q36)) _ q45
     have q47 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 3 (fun h => q9) fun h => Cloud 1)))
                                        (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH)) (Tropic.fork q5 8 (fun h_1 =>
       Tropic.Op.sub q5 (hnatCast (HFinset.card (sound h).primes) * NF.dg (sound h).k) q9) (Tropic.fork q5 9 (fun h_1 => hnatCast (HFinset.card (sound h).primes) * NF.dg (sound h).k) fun h_1 => Tropic.Op.sub q5 q2 (hnatCast (HFinset.card
       (sound h).primes) * NF.dg (sound h).k)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))))) 11 rfl rfl
     have q48 := Tropic.Mag.forceOut _ _ _ _ _ _ q36 _ _ q42 q41 q8 _ q46 q47
     have q49 := @Iff.mp _ (¬Tropic.Cmp q5 (Cloud 1) horizonH q6) (Iff.refl (¬Grow (Cloud 1) horizonH 1)) (And.right (And.right (Cloud_growth 1)))
     have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q36)) _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 7 _ 11 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ q9
       (Tropic.Mag.leftMark _ _ _ _ q11))) _ (@Tropic.Mag.weak q5 _ _ q17 _ _ (@Tropic.spot_intro q5 _ 6 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 7 _ 11 rfl rfl) (@Tropic.Step.cost_lb q5 _) (@Tropic.Step.cmp_z q5 _ _ q6 q49) q19))
     have q51 := Tropic.Mag.forceOut _ _ _ _ _ _ q36 _ _ (@Tropic.spot_intro q5 _ 6 _ 11 rfl rfl) q49 q8 _ q50 (@Tropic.checked q5 _ _ 11 rfl rfl)
     have q53 := fun (q1 : ¬Grow horizonH q2 1) => have q31 := (fun (q29 : Tropic.Good q5 true true q2) => have q30 := (Tropic.Step.sign_zero q5 q2 (@trop_hnatCast _) q29 :); (Tropic.Step.cmp_z q5 horizonH q2 q6 q1 q30 :) :);
       have q33 := (fun (q21 : ¬Tropic.Cmp q5 q17 q2 q9) => have q23 := (Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q18 q21) :); (Tropic.Lin.finish q5
       ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 3 (fun h => q9) fun h => Cloud 1))) (Tropic.fork q5 7
       (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH)) (Tropic.fork q5 8 (fun h_1 => Tropic.Op.sub q5 (hnatCast (HFinset.card (sound h).primes) * NF.dg
       (sound h).k) q9) (Tropic.fork q5 9 (fun h_1 => hnatCast (HFinset.card (sound h).primes) * NF.dg (sound h).k) fun h_1 => Tropic.Op.sub q5 q2 (hnatCast (HFinset.card (sound h).primes) * NF.dg (sound h).k)))) }) true q2 true
       (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot
       (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q28) 0
       (@Tropic.checked q5 _ _ 11 rfl rfl) q31 :) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) _ _ q18 (Classical.byContradiction q33) (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) q19 :);
       have q35 := (Tropic.Mag.plus _ _ _ _ q13 _ (Tropic.Mag.plus _ _ _ _ q20 _ q34) :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q36 _ _ q37 q1 q8 _ q35 q38 :); have q52 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q39 q48) q51 :); (Tropic.Mag.finish _ _ q52 :)
     exact Classical.byContradiction q53)

abbrev playhouse (ready : Oracle.Ready) (mill : FQ.Delivery) : Playhouse where
  p := p
  size := h.premises.size
  runs := h.runnable ready
  width := Eq.le (Eq.trans (by (suffices q0 : ∀ {p : Production}, Gate.Dial.width p.dial = Gate.Dial.width p.dial from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Production) (q6 : Rep q4 p q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                     (fixed Production) _ p _ q5 (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Gate.Dial.width ρ.2.dial) _ (fixed ℝ) _ q7 (@Transfer.tr_std q4 Type ℝ) :);
                                     (Transfer.doneBase q4 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 (Type 2) Production) q9 :)
                                   let q17 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty p
                                   have q25 := fun (q18 : ShelfModel.Stage) => have q23 := (fun (q19 : ShelfModel.Sample → Production) (q20 : Rep q18 p q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                     (fixed Production) _ p _ q19 (@Transfer.Prog.models_empty q18) q20 :); have q22 := (Transfer.Prog.fits _ (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) _ (fixed Gate.Dial) _ q21
                                     (@Transfer.tr_std q18 Type Gate.Dial) :); (Transfer.doneBase q18 _ q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type 2) Production) q23 :)
                                   have q26 := Transfer.doneClose _ _ q25
                                   have q31 := fun (q14 : ShelfModel.Stage) => have q29 := (fun (q15 : ShelfModel.Sample → Gate.Dial) (q16 : Rep q14 (Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Gate.Dial) (fun ρ =>
                                     ρ.2.dial) q17 (fixed Gate.Dial) q26) q15) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ (Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Gate.Dial)
                                     (fun ρ => ρ.2.dial) q17 (fixed Gate.Dial) q26) _ q15 (@Transfer.Prog.models_empty q14) q16 :); have q28 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Gate.Dial.width ρ.2) _ (fixed ℝ) _ q27
                                     (@Transfer.tr_std q14 Type ℝ) :); (Transfer.doneBase q14 _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type Gate.Dial) q29 :)
                                   have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 p q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                     (fixed Production) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
                                     (Transfer.doneClose _ _ q31) _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ q17 _ q26 _ q12)) :);
                                     have q34 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q13 q32) (fun (q33 : ShelfModel.Sample) => @q0 (q2 q33)) :); (Transfer.doneBase q1 _ q34 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q35 :)
                                   exact Transfer.doneClose _ _ q37); clear p h; intro p); rfl) h.pitch.width) |>.trans Pitch.offset.2
  pad := Eq.trans (by (suffices q0 : ∀ {p : Production}, p.pad = p.pad from (by
                          set_option backward.isDefEq.respectTransparency false in
                          have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Production) (q6 : Rep q4 p q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ q5
                            (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.pad) _ (fixed ℕ) _ q7 (@Transfer.tr_std q4 Type ℕ) :); (Transfer.doneBase q4 _ q8 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 (Type 2) Production) q9 :)
                          have q21 := fun (q14 : ShelfModel.Stage) => have q19 := (fun (q15 : ShelfModel.Sample → Scenery) (q16 : Rep q14 (sceneOf p) q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _
                            (sceneOf p) _ q15 (@Transfer.Prog.models_empty q14) q16 :); have q18 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.pad) _ (fixed ℕ) _ q17 (@Transfer.tr_std q14 Type ℕ) :);
                            (Transfer.doneBase q14 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type 2) Scenery) q19 :)
                          have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 p q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ q2
                            (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 p) _ q12 :);
                            have q23 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf p) _ (fun i => (q2 i).toScenery) (@Transfer.Prog.models_empty q1) q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
                            (Transfer.doneClose _ _ q21) _ q23 :); have q26 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q13 q24) (fun (q25 : ShelfModel.Sample) => @q0 (q2 q25)) :); (Transfer.doneBase q1 _ q26 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q27 :)
                          exact Transfer.doneClose _ _ q29); clear p h; intro p); rfl) h.premises.pad
  bits := h.bits
  l := Eq.trans (by (suffices q0 : ∀ {p : Production}, p.dial.I.l = p.dial.I.l from (by
                        set_option backward.isDefEq.respectTransparency false in
                        have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Production) (q6 : Rep q4 p q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ q5
                          (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.dial.I.l) _ (fixed ℕ) _ q7 (@Transfer.tr_std q4 Type ℕ) :); (Transfer.doneBase q4 _ q8 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 (Type 2) Production) q9 :)
                        let q14 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty p
                        have q22 := fun (q15 : ShelfModel.Stage) => have q20 := (fun (q16 : ShelfModel.Sample → Production) (q17 : Rep q15 p q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ q16
                          (@Transfer.Prog.models_empty q15) q17 :); have q19 := (Transfer.Prog.fits _ (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) _ (fixed Gate.Dial) _ q18 (@Transfer.tr_std q15 Type Gate.Dial) :);
                          (Transfer.doneBase q15 _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type 2) Production) q20 :)
                        have q23 := Transfer.doneClose _ _ q22
                        let q24 := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) q14 (fixed Gate.Dial) q23
                        let q25 := Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty q24
                        have q33 := fun (q26 : ShelfModel.Stage) => have q31 := (fun (q27 : ShelfModel.Sample → Gate.Dial) (q28 : Rep q26 q24 q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial)
                          (fixed Gate.Dial) _ q24 _ q27 (@Transfer.Prog.models_empty q26) q28 :); have q30 := (Transfer.Prog.fits _ (fun ρ => Inv.Scale) (fun ρ => ρ.2.I) _ (fixed Inv.Scale) _ q29 (@Transfer.tr_std q26 Type Inv.Scale) :);
                          (Transfer.doneBase q26 _ q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type Gate.Dial) q31 :)
                        have q34 := Transfer.doneClose _ _ q33
                        let q35 := Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => Inv.Scale) (fun ρ => ρ.2.I) q25 (fixed Inv.Scale) q34
                        have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 p q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ q2
                          (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale) (fixed Inv.Scale) _ q35 _
                          (fun i => (q2 i).dial.I) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ q25 _ q34 _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q24 _ _ (@Transfer.Prog.models_empty q1)
                          (@Transfer.Prog.rep_read q1 _ _ _ q14 _ q23 _ q12))) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Drum.On._proof_2 q35) _ q36 :); have q39 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q13 q37) (fun
                          (q38 : ShelfModel.Sample) => @q0 (q2 q38)) :); (Transfer.doneBase q1 _ q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q40 :)
                        exact Transfer.doneClose _ _ q42); clear p h; intro p); rfl) h.pitch.drum.2.1
  L := Eq.trans (by (suffices q0 : ∀ {p : Production}, p.dial.I.L = p.dial.I.L from (by
                        set_option backward.isDefEq.respectTransparency false in
                        have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Production) (q6 : Rep q4 p q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ q5
                          (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.dial.I.L) _ (fixed ℝ) _ q7 (@Transfer.tr_std q4 Type ℝ) :); (Transfer.doneBase q4 _ q8 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 (Type 2) Production) q9 :)
                        let q14 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty p
                        have q22 := fun (q15 : ShelfModel.Stage) => have q20 := (fun (q16 : ShelfModel.Sample → Production) (q17 : Rep q15 p q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ q16
                          (@Transfer.Prog.models_empty q15) q17 :); have q19 := (Transfer.Prog.fits _ (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) _ (fixed Gate.Dial) _ q18 (@Transfer.tr_std q15 Type Gate.Dial) :);
                          (Transfer.doneBase q15 _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type 2) Production) q20 :)
                        have q23 := Transfer.doneClose _ _ q22
                        let q24 := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) q14 (fixed Gate.Dial) q23
                        let q25 := Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty q24
                        have q33 := fun (q26 : ShelfModel.Stage) => have q31 := (fun (q27 : ShelfModel.Sample → Gate.Dial) (q28 : Rep q26 q24 q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial)
                          (fixed Gate.Dial) _ q24 _ q27 (@Transfer.Prog.models_empty q26) q28 :); have q30 := (Transfer.Prog.fits _ (fun ρ => Inv.Scale) (fun ρ => ρ.2.I) _ (fixed Inv.Scale) _ q29 (@Transfer.tr_std q26 Type Inv.Scale) :);
                          (Transfer.doneBase q26 _ q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type Gate.Dial) q31 :)
                        have q34 := Transfer.doneClose _ _ q33
                        let q35 := Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => Inv.Scale) (fun ρ => ρ.2.I) q25 (fixed Inv.Scale) q34
                        have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 p q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ q2
                          (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale) (fixed Inv.Scale) _ q35 _
                          (fun i => (q2 i).dial.I) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ q25 _ q34 _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q24 _ _ (@Transfer.Prog.models_empty q1)
                          (@Transfer.Prog.rep_read q1 _ _ _ q14 _ q23 _ q12))) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Drum.On._proof_6 q35) _ q36 :); have q39 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q13 q37) (fun
                          (q38 : ShelfModel.Sample) => @q0 (q2 q38)) :); (Transfer.doneBase q1 _ q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q40 :)
                        exact Transfer.doneClose _ _ q42); clear p h; intro p); rfl) h.pitch.drum.2.2.2.2.2
  mill := mill

end Provisions

end OAI.NumberTheory.EllipticRank.Casting
