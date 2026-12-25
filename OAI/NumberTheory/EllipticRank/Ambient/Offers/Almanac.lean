-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Offers.OffBook

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] snapshot

namespace Playhouse
variable (z : Playhouse)

def fader : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℝ) (fun ρ => Nat.cast (Scenery.N (delta% ρ.2).toScenery)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1))
  (fixed ℝ) (by
                      (set_option backward.isDefEq.respectTransparency false in
                       have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2
                         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Scenery.N ρ.2.toScenery)) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
                       exact Transfer.doneClose _ _ q8))
def dialG : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℝ) (fun ρ => Nat.cast (delta% ρ.2).dial.I.G) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) (fixed ℝ)
  (by
                      (set_option backward.isDefEq.respectTransparency false in
                       have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2
                         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.dial.I.G) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
                       exact Transfer.doneClose _ _ q8))
def fold : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℝ) (fun ρ => Scenery.fold (delta% ρ.2).toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1))
  (fixed ℝ) (by
                     (set_option backward.isDefEq.respectTransparency false in
                      have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2
                        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Scenery.fold ρ.2.toScenery) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
                      exact Transfer.doneClose _ _ q8))
def trim : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℝ) (fun ρ => Scenery.trim (delta% ρ.2).toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1))
  (fixed ℝ) (by
                     (set_option backward.isDefEq.respectTransparency false in
                      have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2
                        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Scenery.trim ρ.2.toScenery) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
                      exact Transfer.doneClose _ _ q8))
def tix : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℝ) (fun ρ => Scenery.tix (delta% ρ.2).toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) (fixed ℝ)
  (by
                    (set_option backward.isDefEq.respectTransparency false in
                     have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2
                       (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Scenery.tix ρ.2.toScenery) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
                     exact Transfer.doneClose _ _ q8))
def widthTape : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℝ) (fun ρ => Gate.Dial.width (delta% ρ.2).dial) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1))
  (fixed ℝ) (by
                          (set_option backward.isDefEq.respectTransparency false in
                           have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2
                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Gate.Dial.width ρ.2.dial) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
                           exact Transfer.doneClose _ _ q8))
def frost : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).dial.s) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) (fixed ℝ) (by
                      (set_option backward.isDefEq.respectTransparency false in
                       have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2
                         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.dial.s) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
                       exact Transfer.doneClose _ _ q8))

variable [z.OffBook]

theorem fader_eq : z.fader = Ej 75 := by
  rw [← EjN_cast]
  exact Eq.trans (by (suffices q0 : ∀ (P : Production), Eq (α := ℝ) (Nat.cast (Scenery.N P.toScenery)) (Nat.cast P.dial.N) from (by
                         set_option backward.isDefEq.respectTransparency false in
                         have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Production) (q8 : Rep q6 z.p q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q7
                           (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Scenery.N ρ.2.toScenery)) _ (fixed ℝ) _ q9 (@Transfer.tr_std q6 Type ℝ) :);
                           (Transfer.doneBase q6 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type 2) Production) q11 :)
                         let q16 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p
                         have q24 := fun (q17 : ShelfModel.Stage) => have q22 := (fun (q18 : ShelfModel.Sample → Production) (q19 : Rep q17 z.p q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Production)
                           (fixed Production) _ z.p _ q18 (@Transfer.Prog.models_empty q17) q19 :); have q21 := (Transfer.Prog.fits _ (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) _ (fixed Gate.Dial) _ q20
                           (@Transfer.tr_std q17 Type Gate.Dial) :); (Transfer.doneBase q17 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type 2) Production) q22 :)
                         have q25 := Transfer.doneClose _ _ q24
                         let q26 := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) q16 (fixed Gate.Dial) q25
                         let q27 := Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty q26
                         have q35 := fun (q28 : ShelfModel.Stage) => have q33 := (fun (q29 : ShelfModel.Sample → Gate.Dial) (q30 : Rep q28 q26 q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial)
                           (fixed Gate.Dial) _ q26 _ q29 (@Transfer.Prog.models_empty q28) q30 :); have q32 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.N) _ (fixed ℕ) _ q31 (@Transfer.tr_std q28 Type ℕ) :);
                           (Transfer.doneBase q28 _ q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 Type Gate.Dial) q33 :)
                         have q36 := Transfer.doneClose _ _ q35
                         let q37 := Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ => ρ.2.N) q27 (fixed ℕ) q36
                         have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q44 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2
                           (q4.run i)) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                           have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q14 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q37 _ (fun i => (q2 (q4.run i)).dial.N)
                           (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_read _ _ _ _ q27 _ q36 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q26 _ _ (@Transfer.Prog.models_empty q4.stage)
                           (@Transfer.Prog.rep_read _ _ _ _ q16 _ q25 _ q14))) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q37) _ q38 :); have q40 := (Transfer.tr_eq _ _ (fader z)
                           (hnatCast q37) _ _ q15 q39 :); have q42 := (fun (q41 : ShelfModel.Sample) => q0 (q2 (q4.run q41)) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q40 q42) :) :); (Transfer.dischargeProof _ _ _ rfl _
                           (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q46 :)
                         exact Transfer.doneClose _ _ q48); intro P); rfl) (congrArg hnatCast z.pitch.N)

theorem dialG_eq : z.dialG = Ej 55 := by
  rw [← EjN_cast]
  exact Eq.trans (by (suffices q0 : ∀ (P : Production), Eq (α := ℝ) (Nat.cast P.dial.I.G) (Nat.cast P.dial.I.G) from (by
                         set_option backward.isDefEq.respectTransparency false in
                         have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Production) (q8 : Rep q6 z.p q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q7
                           (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.dial.I.G) _ (fixed ℝ) _ q9 (@Transfer.tr_std q6 Type ℝ) :); (Transfer.doneBase q6 _ q10 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type 2) Production) q11 :)
                         let q16 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p
                         have q24 := fun (q17 : ShelfModel.Stage) => have q22 := (fun (q18 : ShelfModel.Sample → Production) (q19 : Rep q17 z.p q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Production)
                           (fixed Production) _ z.p _ q18 (@Transfer.Prog.models_empty q17) q19 :); have q21 := (Transfer.Prog.fits _ (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) _ (fixed Gate.Dial) _ q20
                           (@Transfer.tr_std q17 Type Gate.Dial) :); (Transfer.doneBase q17 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type 2) Production) q22 :)
                         have q25 := Transfer.doneClose _ _ q24
                         let q26 := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) q16 (fixed Gate.Dial) q25
                         let q27 := Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty q26
                         have q35 := fun (q28 : ShelfModel.Stage) => have q33 := (fun (q29 : ShelfModel.Sample → Gate.Dial) (q30 : Rep q28 q26 q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial)
                           (fixed Gate.Dial) _ q26 _ q29 (@Transfer.Prog.models_empty q28) q30 :); have q32 := (Transfer.Prog.fits _ (fun ρ => Inv.Scale) (fun ρ => ρ.2.I) _ (fixed Inv.Scale) _ q31 (@Transfer.tr_std q28 Type Inv.Scale) :);
                           (Transfer.doneBase q28 _ q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 Type Gate.Dial) q33 :)
                         have q36 := Transfer.doneClose _ _ q35
                         let q37 := Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => Inv.Scale) (fun ρ => ρ.2.I) q27 (fixed Inv.Scale) q36
                         have q38 := Drum.On._proof_3 q37
                         let q39 := Transfer.Prog.read ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => ρ.2.G) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty q37) (fixed ℕ) q38
                         have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q47 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2
                           (q4.run i)) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                           have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q14 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale) (fixed Inv.Scale) _ q37 _ (fun i => (q2 (q4.run i)).dial.I)
                           (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_read _ _ _ _ q27 _ q36 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q26 _ _ (@Transfer.Prog.models_empty q4.stage)
                           (@Transfer.Prog.rep_read _ _ _ _ q16 _ q25 _ q14))) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q39 _ (fun i => (q2 (q4.run i)).dial.I.G) (@Transfer.Prog.models_empty q4.stage)
                           (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q40) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q39) _ q41 :); have q43 := (Transfer.tr_eq _ _ (dialG z)
                           (hnatCast q39) _ _ q15 q42 :); have q45 := (fun (q44 : ShelfModel.Sample) => q0 (q2 (q4.run q44)) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q43 q45) :) :); (Transfer.dischargeProof _ _ _ rfl _
                           (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q49 :)
                         exact Transfer.doneClose _ _ q51); intro P); rfl) (congrArg hnatCast z.pitch.drum.2.2.1)

theorem tape : StageSize.rolls / 2 ≤ z.widthTape ∧ z.widthTape ≤ StageSize.rolls := by
  rw [show z.widthTape = Pitch.W from Eq.trans (by (suffices q0 : ∀ (P : Production), Gate.Dial.width P.dial = Gate.Dial.width P.dial from (by
                                                       set_option backward.isDefEq.respectTransparency false in
                                                       have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Production) (q8 : Rep q6 z.p q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                                         (fixed Production) _ z.p _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Gate.Dial.width ρ.2.dial) _ (fixed ℝ) _ q9
                                                         (@Transfer.tr_std q6 Type ℝ) :); (Transfer.doneBase q6 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type 2) Production) q11 :)
                                                       let q19 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p
                                                       have q27 := fun (q20 : ShelfModel.Stage) => have q25 := (fun (q21 : ShelfModel.Sample → Production) (q22 : Rep q20 z.p q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ =>
                                                         Production) (fixed Production) _ z.p _ q21 (@Transfer.Prog.models_empty q20) q22 :); have q24 := (Transfer.Prog.fits _ (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) _
                                                         (fixed Gate.Dial) _ q23 (@Transfer.tr_std q20 Type Gate.Dial) :); (Transfer.doneBase q20 _ q24 :) :);
                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 2) Production) q25 :)
                                                       have q28 := Transfer.doneClose _ _ q27
                                                       have q33 := fun (q16 : ShelfModel.Stage) => have q31 := (fun (q17 : ShelfModel.Sample → Gate.Dial) (q18 : Rep q16 (Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Gate.Dial)
                                                         (fun ρ => ρ.2.dial) q19 (fixed Gate.Dial) q28) q17) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ (Transfer.Prog.read
                                                         ((_ : PUnit.{1}) × Production) (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) q19 (fixed Gate.Dial) q28) _ q17 (@Transfer.Prog.models_empty q16) q18 :); have q30 := (Transfer.Prog.fits _
                                                         (fun ρ => ℝ) (fun ρ => Gate.Dial.width ρ.2) _ (fixed ℝ) _ q29 (@Transfer.tr_std q16 Type ℝ) :); (Transfer.doneBase q16 _ q30 :) :);
                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type Gate.Dial) q31 :)
                                                       have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q38 := (fun (q4 : Reidx q1)
                                                         (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i))
                                                         (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q14 :);
                                                         have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q4.stage)
                                                         (@Transfer.Prog.rep_read _ _ _ _ q19 _ q28 _ q14)) :); have q36 := (fun (q35 : ShelfModel.Sample) => q0 (q2 (q4.run q35)) :); have q37 := (Transfer.finish _ _ (Transfer.tr_eq _ _
                                                         (widthTape z) _ _ _ q15 q34) q36 :); (Transfer.doneBase q4.stage _ q37 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q38 :) :);
                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q40 :)
                                                       exact Transfer.doneClose _ _ q42); intro P); rfl) z.pitch.width]
  exact Pitch.offset

theorem weather :
    z.fader = Ej 75 ∧ z.dialG = Ej 55 ∧
    z.fold = z.fader⁻¹ ^ 10 ∧ z.trim = z.fader⁻¹ ^ 100 ∧
    z.tix = ((z.n : ℝˢ)+1)⁻¹^2 := by
  refine ⟨z.fader_eq, z.dialG_eq, ?_, ?_, ?_⟩
  · (suffices q0 : ∀ (P : Production), Scenery.fold P.toScenery = (Nat.cast (Scenery.N P.toScenery))⁻¹ ^ 10 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Production) (q8 : Rep q6 z.p q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q7
          (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Scenery.fold ρ.2.toScenery) _ (fixed ℝ) _ q9 (@Transfer.tr_std q6 Type ℝ) :); (Transfer.doneBase q6 _ q10 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type 2) Production) q11 :)
        have q16 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 10 ((fader z)⁻¹)
        have q24 := fun (q17 : ShelfModel.Stage) => have q22 := (fun (q18 : ShelfModel.Sample → Production) (q19 : Rep q17 z.p q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q18
          (@Transfer.Prog.models_empty q17) q19 :); have q21 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Scenery.N ρ.2.toScenery)) _ (fixed ℝ) _ q20 (@Transfer.tr_std q17 Type ℝ) :); (Transfer.doneBase q17 _ q21 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type 2) Production) q22 :)
        have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q33 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q14 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q13) _ q14 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q14 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (fader z) _ (fun i => Nat.cast
          (Scenery.N (q2 (q4.run i)).toScenery)) (@Transfer.Prog.models_empty q4.stage) q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (fader z)) _ q26 :); have q28 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ ((fader z)⁻¹) _ (fun i => (Nat.cast (Scenery.N (q2 (q4.run i)).toScenery))⁻¹) (@Transfer.Prog.models_empty q4.stage) q27 :); have q29 := (Transfer.tr_eq _ _ (fold z) _ _ _ q15
          (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q28) :); have q31 := (fun (q30 : ShelfModel.Sample) => q0 (q2 (q4.run q30)) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q29 q31) :) :); (Transfer.dischargeProof _ _ _ rfl _
          (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q35 :)
        exact Transfer.doneClose _ _ q37); intro P); rfl
  · (suffices q0 : ∀ (P : Production), Scenery.trim P.toScenery = (Nat.cast (Scenery.N P.toScenery))⁻¹ ^ 100 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Production) (q8 : Rep q6 z.p q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q7
          (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Scenery.trim ρ.2.toScenery) _ (fixed ℝ) _ q9 (@Transfer.tr_std q6 Type ℝ) :); (Transfer.doneBase q6 _ q10 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type 2) Production) q11 :)
        have q16 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 100 ((fader z)⁻¹)
        have q24 := fun (q17 : ShelfModel.Stage) => have q22 := (fun (q18 : ShelfModel.Sample → Production) (q19 : Rep q17 z.p q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q18
          (@Transfer.Prog.models_empty q17) q19 :); have q21 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Scenery.N ρ.2.toScenery)) _ (fixed ℝ) _ q20 (@Transfer.tr_std q17 Type ℝ) :); (Transfer.doneBase q17 _ q21 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type 2) Production) q22 :)
        have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q33 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q14 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q13) _ q14 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q14 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (fader z) _ (fun i => Nat.cast
          (Scenery.N (q2 (q4.run i)).toScenery)) (@Transfer.Prog.models_empty q4.stage) q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (fader z)) _ q26 :); have q28 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ ((fader z)⁻¹) _ (fun i => (Nat.cast (Scenery.N (q2 (q4.run i)).toScenery))⁻¹) (@Transfer.Prog.models_empty q4.stage) q27 :); have q29 := (Transfer.tr_eq _ _ (trim z) _ _ _ q15
          (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q28) :); have q31 := (fun (q30 : ShelfModel.Sample) => q0 (q2 (q4.run q30)) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q29 q31) :) :); (Transfer.dischargeProof _ _ _ rfl _
          (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q35 :)
        exact Transfer.doneClose _ _ q37); intro P); rfl
  · have hn : z.n = (Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).dial.n) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) (fixed ℕ) (by
                        (set_option backward.isDefEq.respectTransparency false in
                         have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2
                           (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.dial.n) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
                         exact Transfer.doneClose _ _ q8))) := by (suffices q0 : ∀ (P : Production), P.dial.n = P.dial.n from (by
                                                                      set_option backward.isDefEq.respectTransparency false in
                                                                      have q17 := fun (q10 : ShelfModel.Stage) => have q15 := (fun (q11 : ShelfModel.Sample → Production) (q12 : Rep q10 z.p q11) => have q13 := (Transfer.Prog.models_push _
                                                                        (fun ρ => Production) (fixed Production) _ z.p _ q11 (@Transfer.Prog.models_empty q10) q12 :); have q14 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.dial.n) _
                                                                        (fixed ℕ) _ q13 (@Transfer.tr_std q10 Type ℕ) :); (Transfer.doneBase q10 _ q14 :) :);
                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type 2) Production) q15 :)
                                                                      have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q23 := (fun (q4 : Reidx q1)
                                                                        (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2
                                                                        (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q6 :);
                                                                        have q8 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q4.run i)).toScenery)
                                                                        (@Transfer.Prog.models_empty q4.stage) q7 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 (sceneOf z.p)) _ q8 :);
                                                                        have q18 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                                                        (Rep.reidx q3 q4) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q17) _ q18 :); have q21 := (fun (q20 : ShelfModel.Sample) => q0 (q2
                                                                        (q4.run q20)) :); have q22 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q9 q19) q21 :); (Transfer.doneBase q4.stage _ q22 :) :);
                                                                        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q25 :)
                                                                      exact Transfer.doneClose _ _ q27); intro P); rfl
    rw [hn]
    (suffices q0 : ∀ (P : Production), Scenery.tix P.toScenery = (Nat.cast P.dial.n + 1)⁻¹ ^ 2 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Production) (q8 : Rep q6 z.p q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q7
          (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Scenery.tix ρ.2.toScenery) _ (fixed ℝ) _ q9 (@Transfer.tr_std q6 Type ℝ) :); (Transfer.doneBase q6 _ q10 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type 2) Production) q11 :)
        let q16 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p
        have q24 := fun (q17 : ShelfModel.Stage) => have q22 := (fun (q18 : ShelfModel.Sample → Production) (q19 : Rep q17 z.p q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q18
          (@Transfer.Prog.models_empty q17) q19 :); have q21 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.dial.n) _ (fixed ℕ) _ q20 (@Transfer.tr_std q17 Type ℕ) :); (Transfer.doneBase q17 _ q21 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type 2) Production) q22 :)
        have q25 := Transfer.doneClose _ _ q24
        let q26 := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℕ) (fun ρ => ρ.2.dial.n) q16 (fixed ℕ) q25
        let q27 : (Hy ℝ) := hnatCast q26
        let q28 := q27 + 1
        let q29 := q28⁻¹
        have q30 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 q29
        have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q42 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q14 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q13) _ q14 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q26) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q26 _ _ (@Transfer.Prog.models_empty q4.stage)
          (@Transfer.Prog.rep_read _ _ _ _ q16 _ q25 _ q14)) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q27 _ (fun i => Nat.cast (q2 (q4.run i)).dial.n) (@Transfer.Prog.models_empty q4.stage) q31 :);
          have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q32 (@Transfer.tr_std q4.stage ℝ 1) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q27 1) _ q33 :);
          have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q28 _ (fun i => Nat.cast (q2 (q4.run i)).dial.n + 1) (@Transfer.Prog.models_empty q4.stage) q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instInvHy._proof_1 ℝ Real.instInv q28) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q29 _ (fun i => (Nat.cast (q2 (q4.run i)).dial.n + 1)⁻¹) (@Transfer.Prog.models_empty q4.stage) q36 :);
          have q38 := (Transfer.tr_eq _ _ (tix z) _ _ _ q15 (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q37) :); have q40 := (fun (q39 : ShelfModel.Sample) => q0 (q2 (q4.run q39)) :); (Transfer.doneBase q4.stage _
          (Transfer.finish _ _ q38 q40) :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q44 :)
        exact Transfer.doneClose _ _ q46); intro P)
    rfl

theorem frost_small : 0 < z.frost ∧ z.frost ≤ z.fader⁻¹ ^ 1000 := by
  have a : z.frost = Pitch.s := by
    unfold Pitch.s
    have h := z.pitch.env
    (suffices q0 : ∀ (P : Production) (capture : ℕ) (capture_1 : ℝ), P.dial.toEnv = Geo.envelope capture capture_1 → P.dial.s = (Geo.envelope capture capture_1).s from (by
        set_option backward.isDefEq.respectTransparency false in
        let q13 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p
        have q21 := fun (q14 : ShelfModel.Stage) => have q19 := (fun (q15 : ShelfModel.Sample → Production) (q16 : Rep q14 z.p q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q15
          (@Transfer.Prog.models_empty q14) q16 :); have q18 := (Transfer.Prog.fits _ (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) _ (fixed Gate.Dial) _ q17 (@Transfer.tr_std q14 Type Gate.Dial) :); (Transfer.doneBase q14 _ q18 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type 2) Production) q19 :)
        have q22 := Transfer.doneClose _ _ q21
        let q23 := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) q13 (fixed Gate.Dial) q22
        have q28 := fun (q10 : ShelfModel.Stage) => have q26 := (fun (q11 : ShelfModel.Sample → Gate.Dial) (q12 : Rep q10 q23 q11) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ q23 _ q11
          (@Transfer.Prog.models_empty q10) q12 :); have q25 := (Transfer.Prog.fits _ (fun ρ => Housing.Env) (fun ρ => ρ.2.toEnv) _ (fixed Housing.Env) _ q24 (@Transfer.tr_std q10 Type Housing.Env) :); (Transfer.doneBase q10 _ q25 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type Gate.Dial) q26 :)
        have q43 := fun (q36 : ShelfModel.Stage) => have q41 := (fun (q37 : ShelfModel.Sample → Production) (q38 : Rep q36 z.p q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q37
          (@Transfer.Prog.models_empty q36) q38 :); have q40 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.dial.s) _ (fixed ℝ) _ q39 (@Transfer.tr_std q36 Type ℝ) :); (Transfer.doneBase q36 _ q40 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 (Type 2) Production) q41 :)
        have q62 := fun (q1 : ShelfModel.Stage) => have q60 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q58 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q29 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ q23 _ (fun i => (q2 (q4.run i)).dial) (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_read _ _ _ _ q13 _ q22 _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ z.p q2 q3 q4))) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q29 :);
          have q56 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q4.stage Geo.N0 q6) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ Geo.N0 _ q6 (@Transfer.Prog.models_empty q4.stage) q7 :); have q54 := (fun
          (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q4.stage (Ej 20) q8) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ Pitch.bell _ q8 q31 q9 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
          (Geo.env._proof_1 Pitch.bell) _ q32 :); have q52 := (fun (q34 : Reidx q4.stage) (q35 : ∀ (i : ShelfModel.Sample), (q2 (q4.run (q34.run i))).dial.toEnv = Geo.envelope (q6 (q34.run i)) (q8 (q34.run i))) =>
          have q44 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q34.run i))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q3 q4) q34) :);
          have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q43) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ Geo.N0 _ (fun i => q6 (q34.run i)) (@Transfer.Prog.models_empty q34.stage)
          (Rep.reidx q7 q34) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Ej 20) _ (fun i => q8 (q34.run i)) q46 (Rep.reidx q9 q34) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ Pitch.s._proof_1 _ q47 :);
          have q50 := (fun (q49 : ShelfModel.Sample) => q0 _ _ _ (q35 q49) :); have q51 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (frost z) _ _ _ q45 q48) q50 :); (Transfer.doneBase q34.stage _ q51 :) :);
          (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_eq _ _ _ Pitch.env _ _ q30 q33) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q4.stage Type ℕ) q56 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q60 :)
        exact Transfer.doneClose _ _ q62); clear h; intro P capture capture h); exact congrArg Housing.Env.s h
  rw [a,z.fader_eq]
  refine ⟨Pitch.str.1,?_⟩
  have : 0 < Ej 75 ∧ 1000 * hlog (Ej 75) ≤ (Geo.N0 : ℝˢ)^40 := by (set_option backward.isDefEq.respectTransparency false in
                                                                   let q2 := Ej 75
                                                                   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                                                                   let q4 : (Obj.El (fixed ℝ)) := hnatCast Geo.N0 ^ 40
                                                                   let q5 := Q 510000000
                                                                   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                   let q8 : (Hy ℝ) := hnatCast Geo.n
                                                                   let q9 := q8 ^ 128
                                                                   have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                   let q11 := hlog q5
                                                                   let q12 : (Hy ℝ) := hnatCast (Qbits 510000000)
                                                                   let q13 := Tropic.Op.sub q7 q12 (2 * q11)
                                                                   let q14 := Tropic.Step.one q7
                                                                   let q15 := q12 ^ 75
                                                                   let q16 := q15 * q12
                                                                   let q17 := Tropic.Op.sub q7 q12 (hnatCast (Ejbits 75))
                                                                   let q18 : (Tropic.Basis q7) := { base := 11124767, env := Tropic.fork q7 13 (Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Op.sub q7
                                                                                                      (q8 ^ 1048576) q5) (Tropic.fork q7 1 (fun h => q5) fun h => q8 ^ 1048576)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => Tropic.Op.sub q7
                                                                                                      (hnatCast Geo.N0) q9) fun h => q9) (Tropic.fork q7 5 (fun h => hnatCast Geo.N0) fun h => 2 * q11))) (Tropic.fork q7 9 (Tropic.fork q7 7
                                                                                                      (fun h => q11) (Tropic.fork q7 8 (fun h => q13) fun h => q12)) (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => q14) fun h => q4)
                                                                                                      (Tropic.fork q7 12 (fun h => q8) fun h => q15)))) (Tropic.fork q7 20 (Tropic.fork q7 16 (Tropic.fork q7 14 (fun h => q16)
                                                                     (Tropic.fork q7 15 (fun h => Tropic.Step.cost q7 q11) fun h => q17)) (Tropic.fork q7 18 (Tropic.fork q7 17 (fun h => Q 0) fun h => Tropic.Step.cost q7 (Q 0))
                                                                     (Tropic.fork q7 19 (fun h => Tropic.Op.sub q7 (hnatCast (Ejbits 75)) q16) fun h => hnatCast (Ejbits 75)))) (Tropic.fork q7 24 (Tropic.fork q7 22 (Tropic.fork q7 21
                                                                     (fun h => 1000 * hlog q2) fun h => hlog q2) (Tropic.fork q7 23 (fun h => Tropic.Op.sub q7 (1000 * hlog q2) q4) fun h => Tropic.Op.sub q7 (hlog q2) (hnatCast (Ejbits 75))))
                                                                     (Tropic.fork q7 26 (Tropic.fork q7 25 (fun h => Tropic.Op.sub q7 (Ej 0) q2) fun h => q2) (Tropic.fork q7 27 (fun h => Ej 0) fun h => Tropic.Op.sub q7 (Ej 0) q5)))) }
                                                                   have q19 := Tropic.spot_intro q7 q18 0 (Tropic.Op.sub q7 (q8 ^ 1048576) q5 :) 11124767 rfl rfl
                                                                   have q20 := Tropic.spot_intro q7 q18 2 (q8 ^ 1048576 :) 11124767 rfl rfl
                                                                   have q21 := Tropic.Lin.radd _ _ _ _ q19 _ _ (Tropic.spot_intro q7 q18 1 q5 11124767 rfl rfl) _ _ q20 (Tropic.Op.subRow q7 (q8 ^ 1048576 :) q5)
                                                                   have q22 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzNeg _ _ _ q21)
                                                                   let q24 := Tropic.Step.two q7
                                                                   have q27 := fun (q25 : Tropic.Good q7 false false q14) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q25)
                                                                   have q28 := Tropic.spot_intro q7 q18 5 (hnatCast Geo.N0) 11124767 rfl rfl
                                                                   have q30 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 3 _ 11124767 rfl rfl) q9 _
                                                                     (Tropic.spot_intro q7 q18 4 q9 11124767 rfl rfl) _ _ q28 (@Tropic.Op.subRow q7 _ q9)))
                                                                   have q31 := Tropic.spot_intro q7 q18 3 (Tropic.Op.sub q7 (hnatCast Geo.N0) q9) 11124767 rfl rfl
                                                                   have q32 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q9) Geo.N0_trigger)
                                                                   let q35 := Tropic.Step.zero q7
                                                                   have q38 := fun (q34 : Tropic.Good q7 true true q9) => have q36 := (Tropic.Step.of_zero q7 q8 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q8 q9 127 rfl)
                                                                     (@Tropic.Step.sign_zero q7 q9 (@Tropic.Step.pow_even q7 q8 q9 64 rfl) q34)) :);
                                                                     (@Iff.mp (0 < q8) (¬Tropic.Good q7 true true q8) (Tropic.Op.ltNot q7 q35 q8) (@And.left _ _ Geo.n_trigger) q36 :)
                                                                   have q40 := fun (q29 : ¬Tropic.Cmp q7 q24 q9 (hnatCast Geo.N0)) => have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 5)))
                                                                     (Tropic.Lin.ofSmall _ _ true _ true _ _ q28 q29) (Tropic.Pack.spot (Nat.pow 11124767 3)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q31 q32) :);
                                                                     (Tropic.Lin.finish q7 q18 true q9 true (Tropic.Pack.spot (Nat.pow 11124767 4)) (Tropic.spot_intro q7 q18 4 q9 11124767 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11124767 3)) (Tropic.Pack.spot (Nat.pow 11124767 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 11124767 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 5))) (Tropic.Pack.spot (Nat.pow 11124767 3))))
                                                                        (Tropic.Lin.plus _ _ _ _ _ q30 _ q33) 0 (@Tropic.checked q7 q18 _ 11124767 rfl rfl) q38 :)
                                                                   have q44 := fun (q41 : Tropic.Good q7 false false q9) => have q42 := (Tropic.Step.of_zero q7 q8 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q8 q9 127 rfl) q41) :);
                                                                     (@Iff.mp (0 < q8) (¬Tropic.Good q7 true true q8) (Tropic.Op.ltNot q7 q35 q8) (@And.left _ _ Geo.n_trigger) q42 :)
                                                                   have q45 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q44
                                                                   have q46 := Tropic.Mag.ofPow _ _ _ _ q28 _ _ (Tropic.spot_intro q7 q18 11 q4 11124767 rfl rfl) _ rfl q45
                                                                   let q47 := Tropic.Mag.join q7 (Q 0) q11
                                                                   have q48 := Tropic.Mag.ofUnit _ _ q47 _ (Tropic.Mag.negUnit _ _ _ q46)
                                                                   have q49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q18 _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofOne q7 q18 _
                                                                     (Tropic.spot_intro q7 q18 10 q14 11124767 rfl rfl))) 5) _ (Tropic.Mag.times _ _ _ _ q48 1024)
                                                                   have q52 := fun (q50 : Tropic.Good q7 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q7 true true q8) (Tropic.Op.ltNot q7 q35 q8) (@And.left _ _ Geo.n_trigger)
                                                                     (Tropic.Step.of_zero q7 q8 true q50)
                                                                   have q53 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q18 12 q8 11124767 rfl rfl) _ _ (Tropic.spot_intro q7 q18 4 q9 11124767 rfl rfl) _ rfl q52
                                                                   have q54 := Tropic.Mag.ofUnit _ _ q47 _ (Tropic.Mag.negUnit _ _ _ q53)
                                                                   have q55 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q47)
                                                                   have q56 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q18 15 _ 11124767 rfl rfl) q55
                                                                   have q57 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q18 q47 _ (@Tropic.Mag.ofUnit q7 q18 q47 _ (@Tropic.Mag.ofPow q7 q18 q8 _
                                                                     (Tropic.spot_intro q7 q18 12 q8 11124767 rfl rfl) _ _ q20 1048576 rfl q52)) 5) _ (Tropic.Mag.times _ _ _ _ q56 1024)
                                                                   have q58 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q54 40960) _ q57
                                                                   have q61 := fun (q59 : Tropic.Good q7 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q7 true true q11) (Tropic.Op.ltNot q7 q35 q11) (@And.left _ _ (@logQ_large _))
                                                                     (Tropic.Step.of_zero q7 q11 true q59)
                                                                   have q62 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q7 q18 7 q11 11124767 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 15 _ 11124767 rfl rfl)
                                                                     (Tropic.Step.cost_lb q7 q11) q61 (Tropic.Mag.twoMark q7 q47)
                                                                   have q63 := @Nat.le_of_ble_eq_true (Nat.succ 0) 510000000 rfl
                                                                   have q64 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 0) q5 q14) (@Iff.refl _) (Q_gap q63)
                                                                   have q65 := Tropic.Mag.strong _ _ q47 _ _ _ (Tropic.spot_intro q7 q18 10 q14 11124767 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q5 11124767 rfl rfl) q64 q27
                                                                   have q66 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q62 1024) _ (Tropic.Mag.times _ _ _ _ q65 4)
                                                                   have q68 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q7 q18 _ _ (@Tropic.spot_intro q7 q18 21 _ 11124767 rfl rfl) _ _
                                                                     (@Tropic.spot_intro q7 q18 22 _ 11124767 rfl rfl) 1 1000 (@Tropic.Op.scaleMul q7 _ _ _ 1 1000 rfl (@Tropic.Op.castRow q7 1000)))
                                                                   have q69 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 23 _ 11124767 rfl rfl) q4 _
                                                                     (Tropic.spot_intro q7 q18 11 q4 11124767 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 21 _ 11124767 rfl rfl) (@Tropic.Op.subRow q7 _ q4))) _ (@Tropic.Lin.rzTimes q7 q18 _
                                                                     (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 24 _ 11124767 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 20 _ 11124767 rfl rfl) _ _
                                                                     (@Tropic.spot_intro q7 q18 22 _ 11124767 rfl rfl) (@Tropic.Op.subRow q7 _ _)) 1000)
                                                                   have q70 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 q17 _ (@Tropic.spot_intro q7 q18 16 q17 11124767 rfl rfl) _ _
                                                                     (@Tropic.spot_intro q7 q18 20 _ 11124767 rfl rfl) q12 _ (@Tropic.spot_intro q7 q18 9 q12 11124767 rfl rfl) (@Tropic.Op.subRow q7 q12 _))) 1000
                                                                   have q71 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q7 q18 _ _ (@Tropic.spot_intro q7 q18 6 _ 11124767 rfl rfl) q11 _
                                                                     (Tropic.spot_intro q7 q18 7 q11 11124767 rfl rfl) 1 2 (@Tropic.Op.scaleMul q7 _ q11 _ 1 2 rfl (@Tropic.Op.castRow q7 2)))
                                                                   have q72 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q71 1000) _ (@Tropic.Lin.rzTimes q7 q18 _ (@Tropic.Lin.radd q7 q18 q13 _
                                                                     (@Tropic.spot_intro q7 q18 8 q13 11124767 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 6 _ 11124767 rfl rfl) q12 _ (@Tropic.spot_intro q7 q18 9 q12 11124767 rfl rfl)
                                                                     (@Tropic.Op.subRow q7 q12 _)) 1000)
                                                                   have q73 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q68 _ q69) _ (Tropic.Lin.rzPlus _ _ _ q70 _ q72)
                                                                   have q76 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 25 _ 11124767 rfl rfl) q2 _
                                                                     (@Tropic.spot_intro q7 q18 26 q2 11124767 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 27 _ 11124767 rfl rfl) (@Tropic.Op.subRow q7 _ q2)) _ (@Tropic.Lin.rzNeg q7 q18 _
                                                                     (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 28 _ 11124767 rfl rfl) q5 _ (Tropic.spot_intro q7 q18 1 q5 11124767 rfl rfl) _ _
                                                                     (@Tropic.spot_intro q7 q18 27 _ 11124767 rfl rfl) (@Tropic.Op.subRow q7 _ q5)))
                                                                   have q79 := Tropic.spot_intro q7 q18 25 (Tropic.Op.sub q7 (Ej 0) q2) 11124767 rfl rfl
                                                                   have q80 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Ej 0) q2)) (Tropic.Op.leSub q7 (Ej 0) q2) (@And.left _ _ (@Ej_trigger _))
                                                                   have q81 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 (Ej 0) q5)) (Tropic.Op.eqSub q7 (Ej 0) q5) (And.left (And.right (Ej_trigger 0)))
                                                                   have q82 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro q7 q18 28 _ 11124767 rfl rfl) (Tropic.Step.of_zero _ _ false q81)
                                                                   have q83 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 25))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q79 q80) (Tropic.Pack.spot
                                                                     (Nat.pow 11124767 28)) q82
                                                                   have q85 := fun (q75 : ¬Tropic.Promo q7 true q5 q2) => have q77 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q18 26 q2 11124767 rfl rfl) q75 :);
                                                                     have q78 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q76) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 26))) q77 :);
                                                                     (Tropic.Lin.finish q7 q18 true q5 true (Tropic.Pack.spot (Nat.pow 11124767 1)) (Tropic.spot_intro q7 q18 1 q5 11124767 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11124767 25)) (Tropic.Pack.spot (Nat.pow 11124767 26))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 11124767 27)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11124767 28)) (Tropic.Pack.spot
                                                                        (Nat.pow 11124767 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 27)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 26)))) (Tropic.Pack.plus
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 25))) (Tropic.Pack.spot (Nat.pow 11124767 28)))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q83) 0
                                                                        (@Tropic.checked q7 q18 _ 11124767 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 q35 q5) (@And.left _ _ (@Q_large _))) :)
                                                                   have q86 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q85)
                                                                   have q87 := @Iff.mpr (0 < q2) (¬Tropic.Good q7 true true q2) (Tropic.Op.ltNot q7 q35 q2) q86
                                                                   have q91 := Tropic.spot_intro q7 q18 24 (Tropic.Op.sub q7 (hlog q2) (hnatCast (Ejbits 75))) 11124767 rfl rfl
                                                                   have q92 := Tropic.Op.leSub q7 (hlog q2) (hnatCast (Ejbits 75))
                                                                   have q93 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (hlog q2) (hnatCast (Ejbits 75)))) q92 (@And.left _ _ (@log_Ej_trigger _))
                                                                   have q94 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 24))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q91 q93) 1000
                                                                   have q98 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q18 10 q14 11124767 rfl rfl)
                                                                   have q99 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q47 _ q98) 5
                                                                   have q100 := Tropic.Mag.plus _ _ _ _ q99 _ (@Tropic.Mag.plus q7 q18 q47 _ (Tropic.Mag.times _ _ _ _ q48 1024) _ (Tropic.Mag.times _ _ _ _ q54 40960))
                                                                   have q101 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q18 q47 _ (@Tropic.Mag.ofUnit q7 q18 q47 _ (@Tropic.Mag.ofPow q7 q18 q8 _
                                                                     (Tropic.spot_intro q7 q18 12 q8 11124767 rfl rfl) _ _ q20 1048576 rfl q52)) 5) _ (@Tropic.Mag.plus q7 q18 q47 _ (Tropic.Mag.times _ _ _ _ q56 1024) _
                                                                     (Tropic.Mag.times _ _ _ _ q62 1024))
                                                                   have q106 := fun (q104 : Tropic.Good q7 false false q4) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q44 (@Iff.mp _ _
                                                                     (@Tropic.Step.pow_zero_link q7 _ q4 39 rfl) q104)
                                                                   have q109 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q7 q18 _ _ (@Tropic.spot_intro q7 q18 6 _ 11124767 rfl rfl) q11 _
                                                                     (Tropic.spot_intro q7 q18 7 q11 11124767 rfl rfl) 1 2 (@Tropic.Op.scaleMul q7 _ q11 _ 1 2 rfl (@Tropic.Op.castRow q7 2))) _ (@Tropic.Lin.rzNeg q7 q18 _
                                                                     (@Tropic.Lin.radd q7 q18 q13 _ (Tropic.spot_intro q7 q18 8 q13 11124767 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 6 _ 11124767 rfl rfl) q12 _
                                                                     (@Tropic.spot_intro q7 q18 9 q12 11124767 rfl rfl) (@Tropic.Op.subRow q7 q12 _)))
                                                                   have q110 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q18 _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 19 _ 11124767 rfl rfl) q16 _
                                                                     (@Tropic.spot_intro q7 q18 14 q16 11124767 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 20 _ 11124767 rfl rfl) (@Tropic.Op.subRow q7 _ q16)) _ (@Tropic.Lin.radd q7 q18 q17 _
                                                                     (Tropic.spot_intro q7 q18 16 q17 11124767 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 20 _ 11124767 rfl rfl) q12 _ (@Tropic.spot_intro q7 q18 9 q12 11124767 rfl rfl)
                                                                     (@Tropic.Op.subRow q7 q12 _))) _ q109
                                                                   have q119 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q18 q47 _ (@Tropic.Mag.ofUnit q7 q18 q47 _ (@Tropic.Mag.ofPow q7 q18 q8 _
                                                                     (Tropic.spot_intro q7 q18 12 q8 11124767 rfl rfl) _ _ q20 1048576 rfl q52)) 5) _ (Tropic.Mag.times _ _ _ _ q56 77824)
                                                                   have q124 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzPlus q7 q18 _ q71 _ (@Tropic.Lin.radd q7 q18 q13 _ (Tropic.spot_intro q7 q18 8 q13 11124767 rfl rfl) _ _
                                                                     (@Tropic.spot_intro q7 q18 6 _ 11124767 rfl rfl) q12 _ (Tropic.spot_intro q7 q18 9 q12 11124767 rfl rfl) (@Tropic.Op.subRow q7 q12 _)))
                                                                   have q127 := @Iff.mp _ (Tropic.Good q7 true true q13) (@Tropic.Op.leSub q7 q12 _) (@And.right _ _ (@Qbits_cmp _))
                                                                   have q128 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q7 q18 8 q13 11124767 rfl rfl) q127
                                                                   have q141 := Tropic.spot_intro q7 q18 17 (Q 0) 11124767 rfl rfl
                                                                   have q142 := @Iff.mp _ (¬Tropic.Cmp q7 q11 (Q 0) q14) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@logQ_large _)))
                                                                   have q143 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q47 _ q98) _ (@Tropic.Mag.plus q7 q18 q47 _ (@Tropic.Mag.marked q7 q18 q47 _ _
                                                                     (@Tropic.spot_intro q7 q18 18 _ 11124767 rfl rfl) (@Tropic.Mag.leftMark q7 q47 _ q11 (Tropic.Mag.rootMark q7 q47))) _ (@Tropic.Mag.weak q7 q18 q47 q24 _ _ q141 _ _
                                                                     (@Tropic.spot_intro q7 q18 18 _ 11124767 rfl rfl) (@Tropic.Step.cost_lb q7 _) (@Tropic.Step.cmp_z q7 q11 _ q14 q142) (Tropic.Mag.twoMark q7 q47)))
                                                                   have q144 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 10 q14 11124767 rfl rfl) _ _ q141 q142 q27 _ q143 (@Tropic.checked q7 q18 _ 11124767 rfl rfl)
                                                                   have q149 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q16) (@And.left _ _ (@Ejbits_trigger _)))
                                                                   have q150 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q7 q18 19 _ 11124767 rfl rfl) q149
                                                                   have q153 := fun (q151 : ¬Tropic.Good q7 true false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q7 true true q11) (Tropic.Op.ltNot q7 q35 q11) (@And.left _ _ (@logQ_large _))
                                                                     (Tropic.Step.sign_cover _ _ q151)
                                                                   have q154 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q7 q18 7 q11 11124767 rfl rfl) (Classical.byContradiction q153)
                                                                   have q155 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 11124767 7)) q154 2
                                                                   have q160 := @Iff.mp _ (Tropic.Good q7 true true q17) (Tropic.Op.leSub q7 q12 (hnatCast (Ejbits 75))) (@And.left _ _ (@And.right _ _ (@Ejbits_trigger _)))
                                                                   have q167 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzPlus q7 q18 _ q71 _ (@Tropic.Lin.radd q7 q18 q13 _ (Tropic.spot_intro q7 q18 8 q13 11124767 rfl rfl) _ _
                                                                     (@Tropic.spot_intro q7 q18 6 _ 11124767 rfl rfl) q12 _ (Tropic.spot_intro q7 q18 9 q12 11124767 rfl rfl) (@Tropic.Op.subRow q7 q12 _)))
                                                                   have q168 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q7 q18 9 q12 11124767 rfl rfl) (trop_hnatCast (Qbits 510000000))
                                                                   have q189 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q7 q18 8 q13 11124767 rfl rfl) q127
                                                                   have q190 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 8))) q189 1000
                                                                   have q194 := fun (q192 : Tropic.Good q7 true true q4) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q44 (@Iff.mp _ _
                                                                     (@Tropic.Step.pow_zero_link q7 _ q4 39 rfl) (@Tropic.Step.sign_zero q7 q4 (@Tropic.Step.pow_even q7 _ q4 20 rfl) q192))
                                                                   have q201 := Tropic.checked q7 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11124767 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 10))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11124767 10)) 5) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11124767 5)) 40) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 11))))) 1024)) (Tropic.Pack.plus (Tropic.Pack.times
                                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11124767 12)) 128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 4))))) 40960)
                                                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11124767 12)) 1048576) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 11124767 2)))) 5) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 15))) 1024)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11124767 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 7)))) 1024) (Tropic.Pack.times (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 11124767 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 10)))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 11124767 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 1)))) 5) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 11124767 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 4)))) 40960) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 11124767 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 11)))) 1024)))))) 11124767 rfl rfl
                                                                   have q205 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q5) (@And.right _ _ Geo.n_trigger))
                                                                   have q208 := fun (q1 : ¬(0 < q2 ∧ 1000 * hlog q2 ≤ q4)) => have q89 := (fun (q74 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 (1000 * hlog q2) q4)) =>
                                                                     have q88 := (And.intro q87 (@Iff.mpr _ _ (@Tropic.Op.leSub q7 _ q4) (@Tropic.Step.sign_cover q7 _ q74)) :); (q1 q88 :) :); have q90 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _
                                                                     (@Tropic.spot_intro q7 q18 23 _ 11124767 rfl rfl) (Classical.byContradiction q89) :); have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                     (Nat.pow 11124767 23)) q90 _ q94 :); have q96 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q73) _ q95 :); have q204 := (fun (q23 : (Tropic.Cmp q7 q24 q5
                                                                     (q8 ^ 1048576) :)) => have q102 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q18 q47 _ (@Tropic.Mag.weak q7 q18 q47 q24 q5 _
                                                                     (Tropic.spot_intro q7 q18 1 q5 11124767 rfl rfl) _ _ q20 q23 (@Tropic.Step.cmp_z q7 _ q5 q14 q64) (Tropic.Mag.twoMark q7 q47)) 5) _ (@Tropic.Mag.times q7 q18 q47 _
                                                                     (@Tropic.Mag.weak q7 q18 q47 q24 q9 _ (Tropic.spot_intro q7 q18 4 q9 11124767 rfl rfl) _ _ q28 (Classical.byContradiction q40) q44 (Tropic.Mag.twoMark q7 q47)) 40960) :);
                                                                     have q103 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q65 4) _ q102 :); have q121 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q65 4) _
                                                                     (@Tropic.Mag.times q7 q18 q47 _ (@Tropic.Mag.weak q7 q18 q47 q24 q5 _ (Tropic.spot_intro q7 q18 1 q5 11124767 rfl rfl) _ _ q20 q23 (@Tropic.Step.cmp_z q7 _ q5 q14 q64)
                                                                     (Tropic.Mag.twoMark q7 q47)) 5) :); have q122 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q18 q47 _ q62 77824) _ q121 :); have q184 := (fun
                                                                     (q97 : Tropic.Cmp q7 q24 q4 q17) => have q107 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 11 q4 11124767 rfl rfl) _ _
                                                                     (Tropic.spot_intro q7 q18 16 q17 11124767 rfl rfl) q97 q106 (Tropic.Mag.twoMark q7 q47) :); have q146 := (fun (q111 : Tropic.Cmp q7 q24 q17 q16) => have q115 := (fun
                                                                     (q112 : Tropic.Good q7 false false q12) => have q113 := (Tropic.Step.prod_left q7 q15 q12 q16 rfl (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q7 q12 q15 74 rfl) q112) :);
                                                                     (Tropic.Step.cmp_link _ _ _ _ q111 (Tropic.Step.cmp_link _ _ _ _ q97 q106) q113 :) :); have q116 := (Tropic.Mag.ofPow _ _ _ _
                                                                     (Tropic.spot_intro q7 q18 9 q12 11124767 rfl rfl) _ _ (Tropic.spot_intro q7 q18 13 q15 11124767 rfl rfl) _ rfl q115 :); have q117 := (Tropic.Mag.times _ _ _ _
                                                                     (Tropic.Mag.ofUnit _ _ q47 _ q116) 1024 :); have q118 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 q47 _ (@Tropic.Mag.ofMul q7 q18 q15 _
                                                                     (Tropic.spot_intro q7 q18 13 q15 11124767 rfl rfl) q12 _ (Tropic.spot_intro q7 q18 9 q12 11124767 rfl rfl) q16 _ (Tropic.spot_intro q7 q18 14 q16 11124767 rfl rfl) rfl
                                                                     (@Tropic.Step.cmp_link q7 q24 q17 q16 q111 (Tropic.Step.cmp_link _ _ _ _ q97 q106)))) 1024 :); have q120 := (Tropic.Mag.plus _ _ _ _
                                                                     (Tropic.Mag.plus _ _ _ _ q117 _ q118) _ q119 :); have q133 := (fun (q130 : Tropic.Good q7 true true q12) => have q131 := (Tropic.Step.prod_left q7 q15 q12 q16 rfl
                                                                     (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q7 q12 q15 74 rfl) (@Tropic.Step.sign_zero q7 q12 (@trop_hnatCast _) q130)) :); (Tropic.Step.cmp_link _ _ _ _ q111
                                                                     (Tropic.Step.cmp_link _ _ _ _ q97 q106) q131 :) :); have q135 := (fun (q123 : ¬Tropic.Cmp q7 q24 q12 q11) => have q125 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                     (Tropic.spot_intro q7 q18 7 q11 11124767 rfl rfl) q123 :); have q126 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 7))) q125 2 :);
                                                                     have q129 := (Tropic.Lin.plus _ _ _ _ _ q126 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 8))) q128 :); (Tropic.Lin.finish q7 q18 true q12 true (Tropic.Pack.spot
                                                                     (Nat.pow 11124767 9)) (Tropic.spot_intro q7 q18 9 q12 11124767 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                     (Tropic.Pack.spot (Nat.pow 11124767 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11124767 7)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 11124767 8)) (Tropic.Pack.spot (Nat.pow 11124767 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 9))))) (Tropic.Pack.plus
                                                                     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 7))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 8)))))
                                                                     (Tropic.Lin.plus _ _ _ _ _ q124 _ q129) 0 (@Tropic.checked q7 q18 _ 11124767 rfl rfl) q133 :) :); have q136 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                     (Tropic.spot_intro q7 q18 9 q12 11124767 rfl rfl) _ _ (Tropic.spot_intro q7 q18 7 q11 11124767 rfl rfl) (Classical.byContradiction q135) q115
                                                                     (Tropic.Mag.twoMark q7 q47) :); have q137 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q136 77824) _ (@Tropic.Mag.times q7 q18 q47 _
                                                                     (@Tropic.Mag.weak q7 q18 q47 q24 q17 _ (Tropic.spot_intro q7 q18 16 q17 11124767 rfl rfl) q16 _ (Tropic.spot_intro q7 q18 14 q16 11124767 rfl rfl) q111
                                                                     (Tropic.Step.cmp_link _ _ _ _ q97 q106) (Tropic.Mag.twoMark q7 q47)) 1024) :); have q138 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q18 q47 _
                                                                     (@Tropic.Mag.times q7 q18 q47 _ (@Tropic.Mag.weak q7 q18 q47 q24 q9 _ (Tropic.spot_intro q7 q18 4 q9 11124767 rfl rfl) _ _ q28 (Classical.byContradiction q40) q44
                                                                     (Tropic.Mag.twoMark q7 q47)) 40960) _ (Tropic.Mag.times _ _ _ _ q107 1024)) _ q137 :); have q139 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q100 _ q120) _
                                                                     (Tropic.Mag.plus _ _ _ _ q122 _ q138) :); have q140 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 10 q14 11124767 rfl rfl) _ _
                                                                     (Tropic.spot_intro q7 q18 1 q5 11124767 rfl rfl) q64 q27 _ q139 (@Tropic.checked q7 q18 _ 11124767 rfl rfl) :); (Tropic.Mag.finish _ _
                                                                     (Tropic.Mag.joinOut _ _ _ _ q140 q144) :) :); have q147 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q18 14 q16 11124767 rfl rfl) q146 :);
                                                                     have q148 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q110) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 14))) q147 :); have q162 := (fun
                                                                     (q159 : Tropic.Good q7 true false q17) => Tropic.Step.cmp_link _ _ _ _ q97 q106 (Tropic.Step.sign_zero _ _ q159 q160) :); have q164 := (fun
                                                                     (q108 : ¬Tropic.Cmp q7 q24 q17 q13) => have q156 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q18 8 q13 11124767 rfl rfl) q108 :);
                                                                     have q157 := (Tropic.Lin.plus _ _ _ _ _ q155 (Tropic.Pack.spot (Nat.pow 11124767 8)) q156 :); have q158 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 11124767 19))) q150 _ q157 :); (Tropic.Lin.finish q7 q18 true q17 false (Tropic.Pack.spot (Nat.pow 11124767 16))
                                                                     (Tropic.spot_intro q7 q18 16 q17 11124767 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 11124767 19)) (Tropic.Pack.spot (Nat.pow 11124767 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 20)))) (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11124767 16)) (Tropic.Pack.spot (Nat.pow 11124767 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 9)))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11124767 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                     (Nat.pow 11124767 7)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11124767 8)) (Tropic.Pack.spot (Nat.pow 11124767 6)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 14)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 11124767 19))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11124767 7)) 2) (Tropic.Pack.spot (Nat.pow 11124767 8)))))
                                                                     (Tropic.Lin.plus _ _ _ _ _ q148 _ q158) 0 (@Tropic.checked q7 q18 _ 11124767 rfl rfl) q162 :) :); have q165 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                     (Tropic.spot_intro q7 q18 16 q17 11124767 rfl rfl) _ _ (Tropic.spot_intro q7 q18 8 q13 11124767 rfl rfl) (Classical.byContradiction q164)
                                                                     (Tropic.Step.cmp_link _ _ _ _ q97 q106) (Tropic.Mag.twoMark q7 q47) :); have q174 := (fun (q172 : Tropic.Good q7 true false q13) => Tropic.Step.cmp_link _ _ _ _
                                                                     (Classical.byContradiction q164) (Tropic.Step.cmp_link _ _ _ _ q97 q106) (Tropic.Step.sign_zero _ _ q172 q127) :); have q176 := (fun (q166 : ¬Tropic.Cmp q7 q24 q13 q11) =>
                                                                     have q169 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q18 7 q11 11124767 rfl rfl) q166 :); have q170 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 11124767 7))) q169 2 :); have q171 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11124767 9)) q168 _ q170 :);
                                                                     (Tropic.Lin.finish q7 q18 true q13 false (Tropic.Pack.spot (Nat.pow 11124767 8)) (Tropic.spot_intro q7 q18 8 q13 11124767 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11124767 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                     (Nat.pow 11124767 7)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11124767 8)) (Tropic.Pack.spot (Nat.pow 11124767 6))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 11124767 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11124767 9)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 11124767 7))) 2))) (Tropic.Lin.plus _ _ _ _ _ q167 _ q171) 0 (@Tropic.checked q7 q18 _ 11124767 rfl rfl) q174 :) :); have q177 := (Tropic.Step.cmp_link _ _ _ _
                                                                     (Classical.byContradiction q164) (Tropic.Step.cmp_link _ _ _ _ q97 q106) :); have q178 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                     (Tropic.spot_intro q7 q18 8 q13 11124767 rfl rfl) _ _ (Tropic.spot_intro q7 q18 7 q11 11124767 rfl rfl) (Classical.byContradiction q176) q177
                                                                     (Tropic.Mag.twoMark q7 q47) :); have q179 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q165 1024) _ (Tropic.Mag.times _ _ _ _ q178 1024) :);
                                                                     have q180 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q107 1024) _ q179 :); have q181 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q100 _ q101) _
                                                                     (Tropic.Mag.plus _ _ _ _ q103 _ q180) :); have q182 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 10 q14 11124767 rfl rfl) _ _
                                                                     (Tropic.spot_intro q7 q18 1 q5 11124767 rfl rfl) q64 q27 _ q181 (@Tropic.checked q7 q18 _ 11124767 rfl rfl) :); (Tropic.Mag.finish _ _
                                                                     (Tropic.Mag.joinOut _ _ _ _ q182 q144) :) :); have q185 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q18 16 q17 11124767 rfl rfl) q184 :);
                                                                     have q186 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 11124767 16)) q185 1000 :); have q196 := (fun (q67 : ¬Tropic.Cmp q7 q24 q4 q11) =>
                                                                     have q187 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q18 7 q11 11124767 rfl rfl) q67 :); have q188 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 11124767 7))) q187 2000 :); have q191 := (Tropic.Lin.plus _ _ _ _ _ q186 _ (Tropic.Lin.plus _ _ _ _ _ q188 _ q190) :);
                                                                     (Tropic.Lin.finish q7 q18 true q4 true (Tropic.Pack.spot (Nat.pow 11124767 11)) (Tropic.spot_intro q7 q18 11 q4 11124767 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11124767 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                     (Tropic.Pack.spot (Nat.pow 11124767 22)) 1000)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11124767 23))
                                                                     (Tropic.Pack.spot (Nat.pow 11124767 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 21))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 11124767 24)) (Tropic.Pack.spot (Nat.pow 11124767 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 22)))) 1000))) (Tropic.Pack.plus
                                                                     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11124767 16)) (Tropic.Pack.spot (Nat.pow 11124767 20)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 9))))) 1000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                     (Tropic.Pack.spot (Nat.pow 11124767 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11124767 7)) 2)))) 1000) (Tropic.Pack.times (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11124767 8)) (Tropic.Pack.spot (Nat.pow 11124767 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 9)))) 1000))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11124767 23)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 24))) 1000))) (Tropic.Pack.plus
                                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11124767 16)) 1000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 7))) 2000)
                                                                     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 8))) 1000)))) (Tropic.Lin.plus _ _ _ _ _ q96 _ q191) 0
                                                                     (@Tropic.checked q7 q18 _ 11124767 rfl rfl) q194 :) :); have q197 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 11 q4 11124767 rfl rfl) _ _
                                                                     (Tropic.spot_intro q7 q18 7 q11 11124767 rfl rfl) (Classical.byContradiction q196) q106 (Tropic.Mag.twoMark q7 q47) :); have q198 := (Tropic.Mag.plus _ _ _ _
                                                                     (@Tropic.Mag.times q7 q18 q47 _ (@Tropic.Mag.weak q7 q18 q47 q24 q9 _ (Tropic.spot_intro q7 q18 4 q9 11124767 rfl rfl) _ _ q28 (Classical.byContradiction q40) q44
                                                                     (Tropic.Mag.twoMark q7 q47)) 40960) _ (Tropic.Mag.times _ _ _ _ q197 1024) :); have q199 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q18 q47 _
                                                                     (@Tropic.Mag.weak q7 q18 q47 q24 q5 _ (Tropic.spot_intro q7 q18 1 q5 11124767 rfl rfl) _ _ q20 q23 (@Tropic.Step.cmp_z q7 _ q5 q14 q64)
                                                                     (Tropic.Mag.twoMark q7 q47)) 5) _ q198 :); have q200 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q49 _ q58) _ (Tropic.Mag.plus _ _ _ _ q66 _ q199) :);
                                                                     have q202 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 10 q14 11124767 rfl rfl) _ _
                                                                     (Tropic.spot_intro q7 q18 1 q5 11124767 rfl rfl) q64 q27 _ q200 q201 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q202 q144) :) :);
                                                                     have q206 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q20 q204) (Tropic.Pack.spot
                                                                     (Nat.pow 11124767 0)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q19 q205) :);
                                                                     (Tropic.Lin.finish q7 q18 true q5 true (Tropic.Pack.spot (Nat.pow 11124767 1)) (@Tropic.spot_intro _ _ 1 _ 11124767 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11124767 0)) (Tropic.Pack.spot (Nat.pow 11124767 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 11124767 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11124767 2))) (Tropic.Pack.spot (Nat.pow 11124767 0))))
                                                                        (Tropic.Lin.plus _ _ _ _ _ q22 _ q206) 0 (@Tropic.checked q7 q18 _ 11124767 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 q35 q5) (@And.left _ _ (@Q_large _))) :)
                                                                   exact Classical.byContradiction q208)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := fixed ℝ
   let q3 := Ej 75
   let q4 := q3⁻¹
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q5 }
   have q7 := Cash.Proof.preB q4 _ _ _ 1 1 (@Cash.Proof.epsL (Obj.El q2) q6 Cash.Proof.eps)
   have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
   have q9 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 q4) (@Cash.Proof.normAtom (Obj.El q2) q6 (hlog q4))
   let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 2 Cash.Proof.eps)
   have q11 := @Cash.L.linkAtom (Obj.El q2) q6 Cash.L.HRules.hyperLaw q10
   let q12 := Cash.Proof.pre (hlog q4) 1 Cash.Proof.eps
   have q13 := @Cash.Proof.aLeaf (Obj.El q2) q6 q12 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q14 := @Cash.Proof.cLeaf (Obj.El q2) q6 q12 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q15 := Cash.Proof.pre (Cash.L.Lg q10) 1 Cash.Proof.eps
   let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
   have q17 := Cash.Proof.left1 _ _ _ _ _ q14 (@Cash.Proof.azr (Obj.El q2) q6 q16)
   have q18 := Cash.L.packD _ _ (Cash.L.sqLinked _ _ _ _ _ _ q9 q11 q8 q13 q17)
   let q19 : (Hy ℝ) := hnatCast Geo.N0
   have q20 := Cash.Proof.preB q19 _ _ _ 2 2 (@Cash.Proof.epsL (Obj.El q2) q6 Cash.Proof.eps)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
   have q22 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.powDouble _ _ _ 1 _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) (@Cash.Proof.mLeaf _ _ _ _ _ _ _ _ (@Cash.Proof.preB _ _ _ _ _ _ 1 1 (@Cash.Proof.epsL
     (Obj.El q2) q6 Cash.Proof.eps)) rfl)) q21
   have q23 := Cash.Proof.preB q19 _ _ _ 4 1 (@Cash.Proof.epsL (Obj.El q2) q6 Cash.Proof.eps)
   have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
   have q25 := Cash.Proof.powSucc _ _ _ _ _ q22 (@Cash.Proof.normAtom (Obj.El q2) q6 q19) q24
   have q26 := Cash.Proof.preB q19 _ _ _ 5 5 (@Cash.Proof.epsL (Obj.El q2) q6 Cash.Proof.eps)
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
   have q28 := Cash.Proof.preB q19 _ _ _ 10 10 (@Cash.Proof.epsL (Obj.El q2) q6 Cash.Proof.eps)
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
   have q30 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q25 q27) q29
   have q31 := Cash.Proof.preB q19 _ _ _ 20 20 (@Cash.Proof.epsL (Obj.El q2) q6 Cash.Proof.eps)
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
   let q33 := Cash.Proof.pre (hlog q3) 1 Cash.Proof.eps
   have q34 := @Cash.Proof.cLeaf (Obj.El q2) q6 q33 (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
   have q35 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul _ _ _ _ _ _ _ (@Cash.Proof.normNat _ _ 1000) (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.mLeaf _ _ _ _ _ _ _ _ (@Cash.Proof.epsL _ _ _) rfl)) q34
   have q36 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q30 q32) q35 (@Cash.Proof.aj _ _ _ _)
   have q37 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q36 (And.right this)
   have q38 := @Cash.Proof.hpos (Obj.El q2) q6 (⟨1, 0, 255⟩) rfl
   let q39 := Cash.Proof.pre q19 40 Cash.Proof.eps
   have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 255⟩) (⟨1, 0, 255⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q39) rfl
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000, 0⟩) (⟨1, 0, 255⟩) (⟨0, 125, 31⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q33) rfl
   have q42 := Cash.Proof.mulL _ _ _ _ _ _ q40 q41 (@Cash.Proof.aj _ _ _ _)
   have q43 := Cash.Proof.hmul _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q37)) q38 q42
   let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 14 Cash.Proof.eps)
   let q46 := Cash.Proof.pre (Cash.L.Lg q45) 1 Cash.Proof.eps
   let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
   let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 15 Cash.Proof.eps)
   let q49 := Cash.Proof.pre (Cash.L.Lg q48) 1 Cash.Proof.eps
   let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   let q51 := Cash.Proof.node (Cash.Proof.node q47 (Cash.Proof.leaf ⟨0, 1, 0⟩ q49)) q50
   have q52 := @Cash.L.linkAtom (Obj.El q2) q6 Cash.L.HRules.hyperLaw q45
   have q53 := @Cash.L.linkAtom (Obj.El q2) q6 Cash.L.HRules.hyperLaw q48
   have q54 := Cash.Proof.preB q4 _ _ _ 14 1 (@Cash.Proof.epsL (Obj.El q2) q6 Cash.Proof.eps)
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
   have q56 := @Cash.Proof.cLeaf (Obj.El q2) q6 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q57 := @Cash.Proof.cLeaf (Obj.El q2) q6 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
   have q59 := Cash.Proof.left0 _ _ _ _ _ q57 (@Cash.Proof.azl (Obj.El q2) q6 q58)
   have q60 := Cash.Proof.both _ _ _ _ _ _ _ q59 q56 (@Cash.Proof.azr (Obj.El q2) q6 q58)
   have q61 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q52 q9 q53 q55 (@Cash.Proof.aj (Obj.El q2) q6 q47 q50) q60
   have q64 := Cash.Proof.preB q4 _ _ _ 7 7 (@Cash.Proof.epsL (Obj.El q2) q6 Cash.Proof.eps)
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
   let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 7 Cash.Proof.eps)
   have q68 := Cash.Proof.preB q4 _ _ _ 6 1 (@Cash.Proof.epsL (Obj.El q2) q6 Cash.Proof.eps)
   have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 rfl
   let q71 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 6 Cash.Proof.eps)
   have q72 := Cash.Proof.preB q4 _ _ _ 3 3 (@Cash.Proof.epsL (Obj.El q2) q6 Cash.Proof.eps)
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
   let q75 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 3 Cash.Proof.eps)
   have q76 := Cash.Proof.preB q4 _ _ _ 2 1 (@Cash.Proof.epsL (Obj.El q2) q6 Cash.Proof.eps)
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 rfl
   have q80 := And.right (@Cash.Rules.inv_rule (Obj.El q2) q6 q3)
   have q86 := @Cash.Proof.cLeaf (Obj.El q2) q6 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q87 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 q3) q86
   have q88 := @Cash.Proof.azl (Obj.El q2) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
   have q89 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q6) q87 q88
   have q91 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ q3 _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 q3) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q6) (@Cash.Proof.azl _ _ _))
     (@Cash.Proof.azr _ _ _)) (And.left this)
   have q93 := fun (q85 : q3 ≤ 0) => have q90 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q89 q85 :); have q92 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q90) (Cash.L.negD _ _ 1 q86 (Cash.L.packD _ _ q91)) :); (Cash.L.botD _ q92 :)
   have q94 := fun (q79 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)) 6) => have q84 := (fun (q81 : 0 < q3⁻¹) => have q82 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _
     (@Cash.Proof.invOther _ _ q3 q3 _ _ (@Cash.Proof.normAtom _ _ q3) (@Cash.Proof.normAtom _ _ q3) (@Cash.Proof.normAtom (Obj.El q2) q6 q4)) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _))
     (@Cash.Proof.azr _ _ _)) q81 :); have q83 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q82) q79 :); (Cash.L.botD _ q83 :) :); (Or.elim (And.left (And.right q80)) q84 q93 :)
   have q96 := fun (q78 : Cash.L.D q10 6) => Cash.L.Product.conflict _ _ _ q8 _ _ _ (Cash.L.refute _ _ q94) (Cash.L.refute _ _ q94) q78 rfl
   have q98 := fun (q74 : Cash.L.D q75 6) => Cash.L.Product.conflict _ _ _ q77 _ _ _ (Cash.L.refute _ _ q96) (Cash.L.refute _ _ q94) q74 rfl
   have q100 := fun (q70 : Cash.L.D q71 6) => Cash.L.Product.conflict _ _ _ q73 _ _ _ (Cash.L.refute _ _ q98) (Cash.L.refute _ _ q98) q70 rfl
   have q102 := fun (q66 : Cash.L.D q67 6) => Cash.L.Product.conflict _ _ _ q69 _ _ _ (Cash.L.refute _ _ q100) (Cash.L.refute _ _ q94) q66 rfl
   have q104 := fun (q63 : Cash.L.D q45 6) => Cash.L.Product.conflict _ _ _ q65 _ _ _ (Cash.L.refute _ _ q102) (Cash.L.refute _ _ q102) q63 rfl
   have q106 := fun (q62 : Cash.L.D q48 6) => Cash.L.Product.conflict _ _ _ q55 _ _ _ (Cash.L.refute _ _ q104) (Cash.L.refute _ _ q94) q62 rfl
   have q107 := @Cash.L.weaken (Obj.El q2) _ q48 1 3 rfl (Cash.L.refute _ _ q106)
   have q108 := @Cash.Proof.cLeaf (Obj.El q2) q6 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q109 := @Cash.Proof.cLeaf (Obj.El q2) q6 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q110 := @Cash.Proof.cLeaf (Obj.El q2) q6 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q111 := @Cash.Proof.both (Obj.El q2) _ q47 (Cash.Proof.leaf ⟨0, 1, 0⟩ q49) (Cash.Proof.leaf ⟨0, 1, 0⟩ q46) q58 Cash.Proof.z Cash.Proof.z Cash.Proof.z q109 q110 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
   have q112 := Cash.Proof.both _ _ _ _ _ _ _ q111 q108 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
   have q114 := fun (q44 : Cash.L.D q51 3) => Cash.L.orClash _ _ _ _ q61 q107 (Cash.L.negD _ _ _ q112 q44)
   have q115 := @Cash.L.unpackD (Obj.El q2) q6 q51 Cash.Proof.Kind.eq (Cash.L.refute _ _ q114)
   have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q12) (@Eq.refl Bool true)
   have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q46) (@Eq.refl Bool true)
   have q118 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q49) rfl
   let q119 := Cash.Proof.leaf ⟨0, 1, 3⟩ q46
   let q120 := Cash.Proof.leaf ⟨1, 0, 3⟩ q49
   have q121 := Cash.Proof.mulL _ _ _ _ _ _ q117 q118 (@Cash.Proof.aj (Obj.El q2) q6 q119 q120)
   have q122 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.node q119 q120) (Cash.Proof.leaf ⟨0, 1, 3⟩ q12)
   have q123 := Cash.Proof.heqMul _ _ _ q115 (Cash.Proof.mulL _ _ _ _ _ _ q121 q116 q122)
   have q124 := Cash.Proof.preB q4 _ _ _ 125 125 (@Cash.Proof.epsL (Obj.El q2) q6 Cash.Proof.eps)
   have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q124 rfl
   let q126 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 125 Cash.Proof.eps)
   have q127 := @Cash.L.linkAtom (Obj.El q2) q6 Cash.L.HRules.hyperLaw q126
   let q128 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 250 Cash.Proof.eps)
   have q129 := @Cash.L.linkAtom (Obj.El q2) q6 Cash.L.HRules.hyperLaw q128
   let q130 := Cash.Proof.pre (Cash.L.Lg q126) 1 Cash.Proof.eps
   have q131 := @Cash.Proof.aLeaf (Obj.El q2) q6 q130 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q132 := @Cash.Proof.cLeaf (Obj.El q2) q6 q130 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q133 := Cash.Proof.pre (Cash.L.Lg q128) 1 Cash.Proof.eps
   let q134 := Cash.Proof.leaf ⟨1, 0, 0⟩ q133
   have q135 := Cash.Proof.left0 _ _ _ _ _ q132 (@Cash.Proof.azl (Obj.El q2) q6 q134)
   have q136 := Cash.L.sqLinked _ _ _ _ _ _ q127 q129 q125 q131 q135
   have q137 := @Cash.Proof.cLeaf (Obj.El q2) q6 q133 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q138 := Cash.Proof.both _ _ _ _ _ _ _ q132 q137 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
   have q139 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q130) (@Eq.refl Bool true)
   have q140 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q133) rfl
   let q141 := Cash.Proof.leaf ⟨1, 0, 0⟩ q130
   let q142 := Cash.Proof.leaf ⟨0, 1, 1⟩ q133
   have q143 := Cash.Proof.mulL _ _ _ _ _ _ q139 q140 (@Cash.Proof.aj (Obj.El q2) q6 q141 q142)
   have q144 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos (Obj.El q2) q6 (⟨1, 0, 1⟩) rfl) q143 (Cash.L.negD _ _ 4 q138 (Cash.L.packD _ _ q136))
   have q145 := @Cash.L.unpackD (Obj.El q2) q6 (Cash.Proof.node q141 q142) Cash.Proof.Kind.eq q144
   have q146 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q130) rfl
   have q147 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 31⟩) (⟨1, 0, 63⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q133) rfl
   let q148 := Cash.Proof.leaf ⟨1, 0, 63⟩ q133
   have q149 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.leaf ⟨0, 1, 31⟩ q130) q148
   have q150 := Cash.Proof.heqMul _ _ _ q145 (Cash.Proof.mulL _ _ _ _ _ _ q146 q147 q149)
   let q152 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 124 Cash.Proof.eps)
   let q153 := Cash.Proof.pre (Cash.L.Lg q152) 1 Cash.Proof.eps
   let q154 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
   let q155 := Cash.Proof.node (Cash.Proof.node q141 (Cash.Proof.leaf ⟨0, 1, 0⟩ q153)) q154
   have q156 := @Cash.L.linkAtom (Obj.El q2) q6 Cash.L.HRules.hyperLaw q152
   have q157 := Cash.Proof.preB q4 _ _ _ 124 1 (@Cash.Proof.epsL (Obj.El q2) q6 Cash.Proof.eps)
   have q158 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q157 rfl
   let q159 := Cash.Proof.leaf ⟨1, 0, 0⟩ q153
   have q160 := @Cash.Proof.cLeaf (Obj.El q2) q6 q153 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q161 := @Cash.Proof.left1 (Obj.El q2) _ q141 (Cash.Proof.leaf ⟨0, 1, 0⟩ q153) q159 Cash.Proof.z q141 q160 (@Cash.Proof.azr (Obj.El q2) q6 q141)
   have q162 := Cash.Proof.both _ _ _ _ _ _ _ q161 q56 (@Cash.Proof.azr (Obj.El q2) q6 q141)
   have q163 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q156 q9 q127 q158 (@Cash.Proof.aj (Obj.El q2) q6 q159 q50) q162
   have q166 := Cash.Proof.preB q4 _ _ _ 62 62 (@Cash.Proof.epsL (Obj.El q2) q6 Cash.Proof.eps)
   have q167 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q166 rfl
   let q169 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 62 Cash.Proof.eps)
   have q170 := Cash.Proof.preB q4 _ _ _ 31 31 (@Cash.Proof.epsL (Obj.El q2) q6 Cash.Proof.eps)
   have q171 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q170 rfl
   let q173 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 31 Cash.Proof.eps)
   have q174 := Cash.Proof.preB q4 _ _ _ 30 1 (@Cash.Proof.epsL (Obj.El q2) q6 Cash.Proof.eps)
   have q175 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q174 rfl
   let q177 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 30 Cash.Proof.eps)
   have q178 := Cash.Proof.preB q4 _ _ _ 15 15 (@Cash.Proof.epsL (Obj.El q2) q6 Cash.Proof.eps)
   have q179 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q178 rfl
   have q181 := fun (q176 : Cash.L.D q177 6) => Cash.L.Product.conflict _ _ _ q179 _ _ _ (Cash.L.refute _ _ q106) (Cash.L.refute _ _ q106) q176 rfl
   have q183 := fun (q172 : Cash.L.D q173 6) => Cash.L.Product.conflict _ _ _ q175 _ _ _ (Cash.L.refute _ _ q181) (Cash.L.refute _ _ q94) q172 rfl
   have q185 := fun (q168 : Cash.L.D q169 6) => Cash.L.Product.conflict _ _ _ q171 _ _ _ (Cash.L.refute _ _ q183) (Cash.L.refute _ _ q183) q168 rfl
   have q187 := fun (q165 : Cash.L.D q152 6) => Cash.L.Product.conflict _ _ _ q167 _ _ _ (Cash.L.refute _ _ q185) (Cash.L.refute _ _ q185) q165 rfl
   have q189 := fun (q164 : Cash.L.D q126 6) => Cash.L.Product.conflict _ _ _ q158 _ _ _ (Cash.L.refute _ _ q187) (Cash.L.refute _ _ q94) q164 rfl
   have q190 := @Cash.L.weaken (Obj.El q2) _ q126 1 3 rfl (Cash.L.refute _ _ q189)
   have q191 := fun (q151 : Cash.L.D q155 3) => Cash.L.orClash _ _ _ _ q163 q190 q151
   have q192 := @Cash.L.unpackD (Obj.El q2) q6 q155 Cash.Proof.Kind.eq (Cash.L.refute _ _ q191)
   have q193 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q12) rfl
   have q194 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 31⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q130) rfl
   have q195 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q153) (@Eq.refl Bool true)
   let q196 := Cash.Proof.leaf ⟨1, 0, 31⟩ q130
   let q197 := Cash.Proof.leaf ⟨0, 1, 31⟩ q153
   have q198 := Cash.Proof.mulL _ _ _ _ _ _ q194 q195 (@Cash.Proof.aj (Obj.El q2) q6 q196 q197)
   let q199 := Cash.Proof.leaf ⟨0, 1, 31⟩ q12
   have q200 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.node q196 q197) q199
   have q201 := Cash.Proof.heqMul _ _ _ q192 (Cash.Proof.mulL _ _ _ _ _ _ q198 q193 q200)
   have q202 := @Cash.Proof.cLeaf (Obj.El q2) q6 q130 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
   have q203 := @Cash.Proof.right0 (Obj.El q2) _ q196 q197 (Cash.Proof.leaf ⟨0, 1, 31⟩ q130) Cash.Proof.z q197 q202 (@Cash.Proof.azl (Obj.El q2) q6 q197)
   have q204 := Cash.Proof.left0 _ _ _ _ _ q203 (@Cash.Proof.aj (Obj.El q2) q6 q197 q148)
   have q205 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.node q197 q148) q199
   have q206 := Cash.Proof.hadd _ _ _ _ _ q150 q201 (Cash.Proof.right0 _ _ _ _ _ q204 q205)
   have q207 := @Cash.Proof.aLeaf (Obj.El q2) q6 q12 (⟨0, 1, 3⟩) (⟨0, 1, 31⟩) (⟨0, 9, 31⟩) rfl
   let q208 := Cash.Proof.node q119 q197
   let q209 := Cash.Proof.node q148 q120
   have q210 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q6 q119 q197) (@Cash.Proof.ajs (Obj.El q2) q6 q120 q148) (@Cash.Proof.aj (Obj.El q2) q6 q208 q209)
   let q211 := Cash.Proof.leaf ⟨0, 9, 31⟩ q12
   have q212 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.node q208 q209) q211
   have q213 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q123 q206 (Cash.Proof.both _ _ _ _ _ _ _ q210 q207 q212)
   have q214 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 255⟩ q39) q208
   let q215 := Cash.Proof.leaf ⟨0, 125, 31⟩ q33
   let q216 := Cash.Proof.node q215 q148
   have q217 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q6 q215 q148) (@Cash.Proof.aj (Obj.El q2) q6 q216 q120)
   let q218 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 255⟩ q39) q208
   let q219 := Cash.Proof.node q216 q120
   have q220 := Cash.Proof.both _ _ _ _ _ _ _ q214 q217 (@Cash.Proof.aj (Obj.El q2) q6 q218 q219)
   have q221 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.node q218 q219) q211
   have q222 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q43 q213 (Cash.Proof.right0 _ _ _ _ _ q220 q221)
   have q223 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (hlog q4)) q108
   have q224 := @Cash.Proof.cLeaf (Obj.El q2) q6 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q225 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (hlog q3)) q224
   have q226 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q33) q154
   have q227 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q225 q223 q226) (And.right (And.right (Cash.L.HRules.inv q3)))
   have q228 := @Cash.Proof.cLeaf (Obj.El q2) q6 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q229 := Cash.Proof.both _ _ _ _ _ _ _ q228 q56 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
   have q230 := @Cash.L.unpackD (Obj.El q2) q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q33) q50) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q229 (Cash.L.packD _ _ q227))
   have q231 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125, 0, 31⟩) (⟨125, 0, 31⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q33) rfl
   have q232 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125, 0, 31⟩) (⟨125, 0, 31⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q12) rfl
   have q233 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.leaf ⟨125, 0, 31⟩ q33) (Cash.Proof.leaf ⟨125, 0, 31⟩ q12)
   have q234 := Cash.Proof.heqMul _ _ _ q230 (Cash.Proof.mulL _ _ _ _ _ _ q231 q232 q233)
   have q235 := Cash.Proof.preB q4 _ _ _ 250 250 (@Cash.Proof.epsL (Obj.El q2) q6 Cash.Proof.eps)
   have q236 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q235 rfl
   have q237 := @Cash.Proof.aLeaf (Obj.El q2) q6 q133 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q238 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 500 Cash.Proof.eps)
   have q239 := @Cash.L.linkAtom (Obj.El q2) q6 Cash.L.HRules.hyperLaw q238
   have q240 := @Cash.Proof.cLeaf (Obj.El q2) q6 q133 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q241 := Cash.Proof.pre (Cash.L.Lg q238) 1 Cash.Proof.eps
   let q242 := Cash.Proof.leaf ⟨1, 0, 0⟩ q241
   have q243 := Cash.Proof.left0 _ _ _ _ _ q240 (@Cash.Proof.azl (Obj.El q2) q6 q242)
   have q244 := Cash.L.sqLinked _ _ _ _ _ _ q129 q239 q236 q237 q243
   have q245 := @Cash.Proof.cLeaf (Obj.El q2) q6 q241 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q246 := Cash.Proof.both _ _ _ _ _ _ _ q240 q245 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
   have q247 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q133) rfl
   have q248 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q241) rfl
   have q249 := Cash.Proof.mulL _ _ _ _ _ _ q247 q248 (@Cash.Proof.aj _ _ q134 _)
   have q250 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos (Obj.El q2) q6 (⟨1, 0, 1⟩) rfl) q249 (Cash.L.negD _ _ 4 q246 (Cash.L.packD _ _ q244))
   have q251 := @Cash.L.unpackD (Obj.El q2) q6 (Cash.Proof.node q134 (Cash.Proof.leaf ⟨0, 1, 1⟩ q241)) Cash.Proof.Kind.eq q250
   have q252 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 63⟩) (⟨0, 1, 63⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q133) rfl
   have q253 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 63⟩) (⟨1, 0, 127⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q241) rfl
   have q254 := Cash.Proof.mulL _ _ _ _ _ _ q252 q253 (@Cash.Proof.aj _ _ _ _)
   have q255 := Cash.Proof.hadd _ _ _ _ _ q234 (Cash.Proof.heqMul _ _ _ q251 q254) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q256 := @Cash.L.linkAtom (Obj.El q2) q6 Cash.L.HRules.hyperLaw q177
   have q257 := @Cash.Proof.aLeaf (Obj.El q2) q6 q49 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q258 := @Cash.Proof.cLeaf (Obj.El q2) q6 q49 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q259 := Cash.Proof.pre (Cash.L.Lg q177) 1 Cash.Proof.eps
   let q260 := Cash.Proof.leaf ⟨1, 0, 0⟩ q259
   have q261 := Cash.Proof.left0 _ _ _ _ _ q258 (@Cash.Proof.azl (Obj.El q2) q6 q260)
   have q262 := Cash.L.sqLinked _ _ _ _ _ _ q53 q256 q179 q257 q261
   have q263 := @Cash.Proof.cLeaf (Obj.El q2) q6 q259 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q264 := Cash.Proof.both _ _ _ _ _ _ _ q258 q263 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
   have q265 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q49) rfl
   have q266 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q259) rfl
   have q267 := Cash.Proof.mulL _ _ _ _ _ _ q265 q266 (@Cash.Proof.aj _ _ q58 _)
   have q268 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos (Obj.El q2) q6 (⟨1, 0, 1⟩) rfl) q267 (Cash.L.negD _ _ 4 q264 (Cash.L.packD _ _ q262))
   have q269 := @Cash.L.unpackD (Obj.El q2) q6 (Cash.Proof.node q58 (Cash.Proof.leaf ⟨0, 1, 1⟩ q259)) Cash.Proof.Kind.eq q268
   have q270 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q49) rfl
   have q271 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 3⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q259) rfl
   have q272 := Cash.Proof.mulL _ _ _ _ _ _ q270 q271 (@Cash.Proof.aj _ _ _ _)
   have q273 := @Cash.Proof.normAtom (Obj.El q2) q6 (hlog Pitch.s)
   let q274 := Cash.Proof.pre (hlog Pitch.s) 1 Cash.Proof.eps
   have q275 := @Cash.Proof.cLeaf (Obj.El q2) q6 q274 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q276 := @Cash.Proof.cLeaf (Obj.El q2) q6 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q277 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q30 q32) q276
   have q278 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q39) (Cash.Proof.leaf ⟨0, 1, 0⟩ q274)
   have q279 := Cash.Proof.normSub _ _ _ _ _ q277 (Cash.Proof.normNeg _ _ _ q273 q275) q278
   have q280 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q279 (And.right Pitch.str)
   have q281 := @Cash.Proof.cLeaf (Obj.El q2) q6 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q282 := @Cash.Proof.cLeaf (Obj.El q2) q6 q274 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q283 := Cash.Proof.both _ _ _ _ _ _ _ q281 q282 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
   let q284 := Cash.Proof.leaf ⟨1, 0, 0⟩ q274
   have q285 := @Cash.L.unpackD (Obj.El q2) q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) q284) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q283 (Cash.L.packD _ _ q280))
   have q286 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 255⟩) (⟨0, 1, 255⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q39) rfl
   have q287 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 255⟩) (⟨0, 1, 255⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q274) rfl
   have q288 := Cash.Proof.mulL _ _ _ _ _ _ q286 q287 (@Cash.Proof.aj _ _ _ _)
   have q289 := @Cash.L.linkAtom (Obj.El q2) q6 Cash.L.HRules.hyperLaw q67
   let q290 := Cash.Proof.pre (Cash.L.Lg q67) 1 Cash.Proof.eps
   have q291 := @Cash.Proof.aLeaf (Obj.El q2) q6 q290 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q292 := @Cash.Proof.cLeaf (Obj.El q2) q6 q290 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q293 := @Cash.Proof.left1 (Obj.El q2) _ q47 (Cash.Proof.leaf ⟨0, 2, 0⟩ q290) (Cash.Proof.leaf ⟨2, 0, 0⟩ q290) Cash.Proof.z q47 q292 (@Cash.Proof.azr (Obj.El q2) q6 q47)
   have q294 := Cash.L.sqLinked _ _ _ _ _ _ q289 q52 q65 q291 q293
   have q295 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q46) rfl
   have q296 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q290) (@Eq.refl Bool true)
   let q297 := Cash.Proof.leaf ⟨0, 1, 1⟩ q290
   have q298 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 3⟩ q46) q297
   have q299 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q294)) (Cash.Proof.mulL _ _ _ _ _ _ q295 q296 q298)
   have q300 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q285 q288) q299 (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.right0 _ _ _ q297 _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ q297)) (@Cash.Proof.aj _ _ _ _))
   have q301 := @Cash.L.linkAtom (Obj.El q2) q6 Cash.L.HRules.hyperLaw q75
   have q302 := @Cash.L.linkAtom (Obj.El q2) q6 Cash.L.HRules.hyperLaw q71
   let q303 := Cash.Proof.pre (Cash.L.Lg q75) 1 Cash.Proof.eps
   have q304 := @Cash.Proof.aLeaf (Obj.El q2) q6 q303 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q305 := @Cash.Proof.cLeaf (Obj.El q2) q6 q303 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q306 := Cash.Proof.pre (Cash.L.Lg q71) 1 Cash.Proof.eps
   let q307 := Cash.Proof.leaf ⟨1, 0, 0⟩ q306
   have q308 := Cash.Proof.left0 _ _ _ _ _ q305 (@Cash.Proof.azl (Obj.El q2) q6 q307)
   have q309 := Cash.L.sqLinked _ _ _ _ _ _ q301 q302 q73 q304 q308
   have q310 := @Cash.Proof.cLeaf (Obj.El q2) q6 q306 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q311 := Cash.Proof.both _ _ _ _ _ _ _ q305 q310 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
   have q312 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q303) (@Eq.refl Bool true)
   have q313 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q306) rfl
   let q314 := Cash.Proof.leaf ⟨1, 0, 0⟩ q303
   let q315 := Cash.Proof.leaf ⟨0, 1, 1⟩ q306
   have q316 := Cash.Proof.mulL _ _ _ _ _ _ q312 q313 (@Cash.Proof.aj (Obj.El q2) q6 q314 q315)
   have q317 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos (Obj.El q2) q6 (⟨1, 0, 1⟩) rfl) q316 (Cash.L.negD _ _ 4 q311 (Cash.L.packD _ _ q309))
   have q318 := @Cash.L.unpackD (Obj.El q2) q6 (Cash.Proof.node q314 q315) Cash.Proof.Kind.eq q317
   have q319 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q303) rfl
   have q320 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q306) rfl
   let q321 := Cash.Proof.leaf ⟨0, 1, 0⟩ q303
   let q322 := Cash.Proof.leaf ⟨1, 0, 1⟩ q306
   have q323 := Cash.Proof.mulL _ _ _ _ _ _ q319 q320 (@Cash.Proof.aj (Obj.El q2) q6 q321 q322)
   have q324 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q300 (Cash.Proof.heqMul _ _ _ q318 q323) (@Cash.Proof.both _ _ _ _ q321 q322 _ _ _ (@Cash.Proof.left1 _ _ _ q297 q321 _ _ (@Cash.Proof.aj _ _ q297 q321) (@Cash.Proof.aj _ _ _ _))
     (@Cash.Proof.aj _ _ _ q322) (@Cash.Proof.aj _ _ _ _))
   have q325 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q269 q272) q324 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
     (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q326 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q255 q325 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _)
     (@Cash.Proof.aj _ _ _ _))
   have q327 := @Cash.Proof.cLeaf (Obj.El q2) q6 q39 (⟨1, 0, 255⟩) (⟨0, 1, 255⟩) rfl
   have q328 := @Cash.Proof.cLeaf (Obj.El q2) q6 q46 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
   have q329 := @Cash.Proof.left0 (Obj.El q2) _ q119 q197 (Cash.Proof.leaf ⟨1, 0, 3⟩ q46) Cash.Proof.z q197 q328 (@Cash.Proof.azl (Obj.El q2) q6 q197)
   have q330 := Cash.Proof.both _ _ _ _ _ _ _ q327 q329 (@Cash.Proof.azl (Obj.El q2) q6 q197)
   have q331 := @Cash.Proof.cLeaf (Obj.El q2) q6 q33 (⟨0, 125, 31⟩) (⟨125, 0, 31⟩) rfl
   have q332 := @Cash.Proof.cLeaf (Obj.El q2) q6 q133 (⟨1, 0, 63⟩) (⟨0, 1, 63⟩) rfl
   have q333 := Cash.Proof.both _ _ _ _ _ _ _ q331 q332 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
   have q334 := @Cash.Proof.cLeaf (Obj.El q2) q6 q49 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
   let q335 := Cash.Proof.node q297 q321
   have q336 := Cash.Proof.right0 _ _ _ _ _ q334 (@Cash.Proof.azl (Obj.El q2) q6 q335)
   have q337 := Cash.Proof.both _ _ _ _ _ _ _ q333 q336 (@Cash.Proof.azl (Obj.El q2) q6 q335)
   have q338 := Cash.Proof.both _ _ _ _ _ _ _ q330 q337 (@Cash.Proof.aj (Obj.El q2) q6 q197 q335)
   have q339 := @Cash.Proof.aLeaf (Obj.El q2) q6 q12 (⟨0, 9, 31⟩) (⟨125, 0, 31⟩) (⟨29, 0, 7⟩) rfl
   let q340 := Cash.Proof.leaf ⟨1, 0, 127⟩ q241
   let q341 := Cash.Proof.leaf ⟨29, 0, 7⟩ q12
   have q342 := Cash.Proof.right1 _ _ _ _ _ q339 (@Cash.Proof.aj (Obj.El q2) q6 q340 q341)
   let q343 := Cash.Proof.node q340 q341
   let q344 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 7⟩ q259) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 255⟩ q274) q322)
   have q345 := Cash.Proof.right0 _ _ _ _ _ q342 (@Cash.Proof.aj (Obj.El q2) q6 q343 q344)
   have q346 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.node q197 q335) (Cash.Proof.node q343 q344)
   have q347 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q222 q326 (Cash.Proof.both _ _ _ _ _ _ _ q338 q345 q346)
   let q349 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
   let q350 := Cash.Proof.node q314 (Cash.Proof.node q349 q154)
   have q351 := @Cash.Proof.cLeaf (Obj.El q2) q6 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q352 := @Cash.Proof.both (Obj.El q2) _ q349 q154 q16 q50 Cash.Proof.z Cash.Proof.z Cash.Proof.z q351 q56 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
   have q353 := @Cash.Proof.left1 (Obj.El q2) _ q314 (Cash.Proof.node q349 q154) (Cash.Proof.node q16 q50) Cash.Proof.z q314 q352 (@Cash.Proof.azr (Obj.El q2) q6 q314)
   have q354 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q11 q9 q301 q77 (@Cash.Proof.aj (Obj.El q2) q6 q16 q50) q353
   have q355 := @Cash.L.weaken (Obj.El q2) _ q75 1 3 rfl (Cash.L.refute _ _ q98)
   have q356 := fun (q348 : Cash.L.D q350 3) => Cash.L.orClash _ _ _ _ q354 q355 q348
   have q357 := @Cash.L.unpackD (Obj.El q2) q6 q350 Cash.Proof.Kind.eq (Cash.L.refute _ _ q356)
   have q358 := Cash.Proof.preB q4 _ _ _ 500 500 (@Cash.Proof.epsL (Obj.El q2) q6 Cash.Proof.eps)
   have q359 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q358 rfl
   have q360 := @Cash.Proof.aLeaf (Obj.El q2) q6 q241 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q361 := Cash.Proof.pre q4 1000 Cash.Proof.eps
   let q362 := Cash.Proof.leaf ⟨1, 0, 0⟩ q361
   have q363 := @Cash.L.linkAtom (Obj.El q2) q6 Cash.L.HRules.hyperLaw q362
   have q364 := @Cash.Proof.cLeaf (Obj.El q2) q6 q241 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q365 := Cash.Proof.pre (Cash.L.Lg q362) 1 Cash.Proof.eps
   let q366 := Cash.Proof.leaf ⟨1, 0, 0⟩ q365
   have q367 := Cash.Proof.left0 _ _ _ _ _ q364 (@Cash.Proof.azl (Obj.El q2) q6 q366)
   have q368 := Cash.L.sqLinked _ _ _ _ _ _ q239 q363 q359 q360 q367
   have q369 := @Cash.Proof.cLeaf (Obj.El q2) q6 q365 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q370 := Cash.Proof.both _ _ _ _ _ _ _ q364 q369 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
   have q371 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q241) rfl
   have q372 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q365) rfl
   have q373 := Cash.Proof.mulL _ _ _ _ _ _ q371 q372 (@Cash.Proof.aj _ _ q242 _)
   have q374 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos (Obj.El q2) q6 (⟨1, 0, 1⟩) rfl) q373 (Cash.L.negD _ _ 4 q370 (Cash.L.packD _ _ q368))
   have q375 := @Cash.L.unpackD (Obj.El q2) q6 (Cash.Proof.node q242 (Cash.Proof.leaf ⟨0, 1, 1⟩ q365)) Cash.Proof.Kind.eq q374
   have q376 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 127⟩) (⟨0, 1, 127⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q241) rfl
   have q377 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 127⟩) (⟨1, 0, 255⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q365) rfl
   have q378 := Cash.Proof.mulL _ _ _ _ _ _ q376 q377 (@Cash.Proof.aj _ _ _ _)
   have q379 := Cash.Proof.hadd _ _ _ _ _ q357 (Cash.Proof.heqMul _ _ _ q375 q378) (@Cash.Proof.left1 _ _ q314 _ _ _ _ (@Cash.Proof.both _ _ q349 q154 _ _ _ _ _ (@Cash.Proof.aj _ _ q349 _) (@Cash.Proof.ajs _ _ q154 _)
     (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ q314 _))
   have q381 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 Pitch.s) q273
   have q382 := @Cash.Proof.cLeaf (Obj.El q2) q6 (Cash.Proof.pre Pitch.s 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q383 := Cash.Proof.left1 _ _ _ _ _ q382 (@Cash.Proof.azr (Obj.El q2) q6 q362)
   have q384 := Cash.Proof.left1 _ _ _ _ _ q282 (@Cash.Proof.azr (Obj.El q2) q6 q366)
   have q389 := fun (q387 : Cash.L.D q128 6) => Cash.L.Product.conflict _ _ _ q125 _ _ _ (Cash.L.refute _ _ q189) (Cash.L.refute _ _ q189) q387 rfl
   have q391 := fun (q386 : Cash.L.D q238 6) => Cash.L.Product.conflict _ _ _ q236 _ _ _ (Cash.L.refute _ _ q389) (Cash.L.refute _ _ q389) q386 rfl
   have q393 := fun (q385 : Cash.L.D q362 6) => Cash.L.Product.conflict _ _ _ q359 _ _ _ (Cash.L.refute _ _ q391) (Cash.L.refute _ _ q391) q385 rfl
   have q394 := @Cash.L.topD (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre Pitch.s 1 Cash.Proof.eps))
   have q395 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.powSucc _ _ q4 2 q10 _ q75 (@Cash.Proof.powDouble _ _ q4 1 _ q10 (@Cash.Proof.normPowOne _ _ q4 _ (@Cash.Proof.normAtom (Obj.El q2) q6 q4)) q8) (@Cash.Proof.normAtom
     (Obj.El q2) q6 q4) q77) q73
   have q396 := Cash.Proof.powSucc _ _ _ _ _ q395 (@Cash.Proof.normAtom (Obj.El q2) q6 q4) q69
   have q397 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q396 q65) (@Cash.Proof.normAtom (Obj.El q2) q6 q4) q55
   have q398 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q397 q179) (@Cash.Proof.normAtom (Obj.El q2) q6 q4) q175
   have q399 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q398 q171) q167
   have q400 := Cash.Proof.powSucc _ _ _ _ _ q399 (@Cash.Proof.normAtom (Obj.El q2) q6 q4) q158
   have q401 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q400 q125) q236
   have q402 := @Cash.Proof.cLeaf (Obj.El q2) q6 q361 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q403 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q401 q359) q402
   have q404 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 Pitch.s) q403 (@Cash.Proof.ajs _ _ _ _)
   have q406 := @Cash.Proof.cLeaf (Obj.El q2) q6 q361 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q407 := @Cash.Proof.cLeaf (Obj.El q2) q6 (Cash.Proof.pre Pitch.s 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q408 := Cash.Proof.both _ _ _ _ _ _ _ q406 q407 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
   have q413 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 255⟩) (⟨0, 1, 255⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q365) rfl
   have q414 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 255⟩) (⟨1, 0, 255⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q274) rfl
   have q415 := Cash.Proof.mulL _ _ _ _ _ _ q413 q414 (@Cash.Proof.aj _ _ _ _)
   have q416 := @Cash.L.linkAtom (Obj.El q2) q6 Cash.L.HRules.hyperLaw q169
   let q417 := Cash.Proof.pre (Cash.L.Lg q169) 1 Cash.Proof.eps
   have q418 := @Cash.Proof.aLeaf (Obj.El q2) q6 q417 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q419 := @Cash.Proof.cLeaf (Obj.El q2) q6 q417 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q420 := @Cash.Proof.left1 (Obj.El q2) _ q159 (Cash.Proof.leaf ⟨0, 2, 0⟩ q417) (Cash.Proof.leaf ⟨2, 0, 0⟩ q417) Cash.Proof.z q159 q419 (@Cash.Proof.azr (Obj.El q2) q6 q159)
   have q421 := Cash.L.sqLinked _ _ _ _ _ _ q416 q156 q167 q418 q420
   have q422 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 31⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q153) rfl
   have q423 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 15⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q417) (@Eq.refl Bool true)
   let q424 := Cash.Proof.leaf ⟨1, 0, 31⟩ q153
   let q425 := Cash.Proof.leaf ⟨0, 1, 15⟩ q417
   have q426 := Cash.Proof.mulL _ _ _ _ _ _ q422 q423 (@Cash.Proof.aj (Obj.El q2) q6 q424 q425)
   have q427 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q421)) q426
   have q429 := @Cash.Proof.cLeaf (Obj.El q2) q6 q365 (⟨1, 0, 255⟩) (⟨0, 1, 255⟩) rfl
   have q430 := Cash.Proof.left0 _ _ _ _ _ q429 (@Cash.Proof.azl (Obj.El q2) q6 q154)
   let q431 := Cash.Proof.node q349 (Cash.Proof.leaf ⟨0, 1, 127⟩ q241)
   have q432 := Cash.Proof.left1 _ _ _ _ _ q430 (@Cash.Proof.aj (Obj.El q2) q6 q431 q154)
   let q433 := Cash.Proof.node q431 q154
   let q434 := Cash.Proof.leaf ⟨1, 0, 255⟩ q274
   have q435 := Cash.Proof.right0 _ _ _ _ _ q432 (@Cash.Proof.aj (Obj.El q2) q6 q433 q434)
   let q436 := Cash.Proof.node q425 q314
   have q437 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Obj.El q2) q6 q314 q425) (@Cash.Proof.aj (Obj.El q2) q6 q424 q436)
   have q438 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.node q424 q436) (Cash.Proof.node q433 q434)
   let q441 := Cash.Proof.pre (Cash.L.Lg q173) 1 Cash.Proof.eps
   let q442 := Cash.Proof.node q50 (Cash.Proof.node q260 (Cash.Proof.leaf ⟨0, 1, 0⟩ q441))
   have q443 := @Cash.L.linkAtom (Obj.El q2) q6 Cash.L.HRules.hyperLaw q173
   have q444 := @Cash.Proof.cLeaf (Obj.El q2) q6 q259 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q445 := @Cash.Proof.azl (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q441)
   have q446 := Cash.Proof.both _ _ _ _ _ _ _ q56 (Cash.Proof.left0 _ _ _ _ _ q444 q445) q445
   have q447 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q256 q9 q443 q175 (@Cash.Proof.ajs (Obj.El q2) q6 q260 q50) q446
   have q448 := @Cash.L.weaken (Obj.El q2) _ q173 1 3 rfl (Cash.L.refute _ _ q183)
   have q449 := @Cash.Proof.cLeaf (Obj.El q2) q6 q441 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q450 := @Cash.Proof.both (Obj.El q2) _ q260 (Cash.Proof.leaf ⟨0, 1, 0⟩ q441) (Cash.Proof.leaf ⟨0, 1, 0⟩ q259) (Cash.Proof.leaf ⟨1, 0, 0⟩ q441) Cash.Proof.z Cash.Proof.z Cash.Proof.z q263 q449 (@Cash.Proof.azl
     (Obj.El q2) q6 Cash.Proof.z)
   have q451 := Cash.Proof.both _ _ _ _ _ _ _ q108 q450 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
   have q453 := fun (q440 : Cash.L.D q442 3) => Cash.L.orClash _ _ _ _ q447 q448 (Cash.L.negD _ _ _ q451 q440)
   have q454 := @Cash.L.unpackD (Obj.El q2) q6 q442 Cash.Proof.Kind.eq (Cash.L.refute _ _ q453)
   have q455 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 7⟩) (⟨0, 1, 7⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q12) rfl
   have q456 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 7⟩) (⟨0, 1, 7⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q259) rfl
   have q457 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q441) (@Eq.refl Bool true)
   let q458 := Cash.Proof.leaf ⟨0, 1, 7⟩ q259
   let q459 := Cash.Proof.leaf ⟨1, 0, 7⟩ q441
   have q460 := Cash.Proof.mulL _ _ _ _ _ _ q456 q457 (@Cash.Proof.aj (Obj.El q2) q6 q458 q459)
   let q461 := Cash.Proof.leaf ⟨0, 1, 7⟩ q12
   have q462 := @Cash.Proof.aj (Obj.El q2) q6 q461 (Cash.Proof.node q458 q459)
   have q463 := Cash.Proof.heqMul _ _ _ q454 (Cash.Proof.mulL _ _ _ _ _ _ q455 q460 q462)
   have q464 := @Cash.Proof.aLeaf (Obj.El q2) q6 q441 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q465 := @Cash.Proof.cLeaf (Obj.El q2) q6 q441 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q466 := @Cash.Proof.azr (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q417)
   have q467 := Cash.L.sqLinked _ _ _ _ _ _ q443 q416 q171 q464 (Cash.Proof.left1 _ _ _ _ _ q465 q466)
   have q468 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 15⟩) (⟨1, 0, 15⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q417) rfl
   have q469 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 15⟩) (⟨0, 1, 7⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q441) rfl
   let q470 := Cash.Proof.leaf ⟨1, 0, 15⟩ q417
   have q471 := @Cash.Proof.aj (Obj.El q2) q6 q470 (Cash.Proof.leaf ⟨0, 1, 7⟩ q441)
   have q472 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q467)) (Cash.Proof.mulL _ _ _ _ _ _ q468 q469 q471)
   have q473 := @Cash.Proof.cLeaf (Obj.El q2) q6 q441 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
   have q474 := @Cash.Proof.left1 (Obj.El q2) _ q458 q459 (Cash.Proof.leaf ⟨0, 1, 7⟩ q441) Cash.Proof.z q458 q473 (@Cash.Proof.azr (Obj.El q2) q6 q458)
   have q475 := Cash.Proof.left1 _ _ _ _ _ q474 (@Cash.Proof.aj (Obj.El q2) q6 q461 q458)
   have q476 := @Cash.Proof.aj (Obj.El q2) q6 q470 (Cash.Proof.node q461 q458)
   have q477 := Cash.Proof.hadd _ _ _ _ _ q463 q472 (Cash.Proof.right1 _ _ _ _ _ q475 q476)
   let q479 := Cash.Proof.leaf ⟨1, 0, 0⟩ q290
   let q480 := Cash.Proof.node q479 (Cash.Proof.node q154 (Cash.Proof.leaf ⟨0, 1, 0⟩ q306))
   have q481 := @Cash.Proof.cLeaf (Obj.El q2) q6 q306 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q482 := Cash.Proof.both _ _ _ _ _ _ _ q56 q481 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
   have q483 := Cash.Proof.left1 _ _ _ _ _ q482 (@Cash.Proof.azr (Obj.El q2) q6 q479)
   have q484 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q302 q9 q289 q69 (@Cash.Proof.ajs (Obj.El q2) q6 q307 q50) q483
   have q485 := @Cash.L.weaken (Obj.El q2) _ q67 1 3 rfl (Cash.L.refute _ _ q102)
   have q486 := fun (q478 : Cash.L.D q480 3) => Cash.L.orClash _ _ _ _ q484 q485 q478
   have q487 := @Cash.L.unpackD (Obj.El q2) q6 q480 Cash.Proof.Kind.eq (Cash.L.refute _ _ q486)
   have q488 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q290) rfl
   have q489 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q12) rfl
   let q490 := Cash.Proof.leaf ⟨0, 1, 1⟩ q12
   have q491 := Cash.Proof.mulL _ _ _ _ _ _ q489 q313 (@Cash.Proof.aj (Obj.El q2) q6 q490 q315)
   let q492 := Cash.Proof.leaf ⟨1, 0, 1⟩ q290
   have q493 := @Cash.Proof.aj (Obj.El q2) q6 q492 (Cash.Proof.node q490 q315)
   have q494 := Cash.Proof.heqMul _ _ _ q487 (Cash.Proof.mulL _ _ _ _ _ _ q488 q491 q493)
   have q495 := @Cash.Proof.aLeaf (Obj.El q2) q6 q12 (⟨0, 1, 7⟩) (⟨0, 1, 1⟩) (⟨0, 5, 7⟩) rfl
   let q496 := Cash.Proof.leaf ⟨0, 5, 7⟩ q12
   let q497 := Cash.Proof.node q458 q315
   have q498 := Cash.Proof.both _ _ _ _ _ _ _ q495 (@Cash.Proof.aj (Obj.El q2) q6 q458 q315) (@Cash.Proof.aj (Obj.El q2) q6 q496 q497)
   have q499 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.node q470 q492) (Cash.Proof.node q496 q497)
   have q500 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q6 q470 q492) q498 q499
   have q501 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q477 q494 q500
   have q502 := @Cash.Proof.cLeaf (Obj.El q2) q6 q417 (⟨0, 1, 15⟩) (⟨1, 0, 15⟩) rfl
   have q503 := @Cash.Proof.right0 (Obj.El q2) _ q470 q492 q425 Cash.Proof.z q492 q502 (@Cash.Proof.azl (Obj.El q2) q6 q492)
   let q504 := Cash.Proof.node q492 q314
   have q505 := @Cash.Proof.left0 (Obj.El q2) _ q425 q314 (Cash.Proof.node q470 q492) q492 q504 q503 (@Cash.Proof.aj (Obj.El q2) q6 q492 q314)
   have q506 := Cash.Proof.left1 _ _ _ _ _ q505 (@Cash.Proof.aj (Obj.El q2) q6 q424 q504)
   have q507 := @Cash.Proof.aLeaf (Obj.El q2) q6 q12 (⟨0, 1, 0⟩) (⟨0, 5, 7⟩) (⟨0, 13, 7⟩) rfl
   let q508 := Cash.Proof.leaf ⟨0, 13, 7⟩ q12
   have q509 := Cash.Proof.left1 _ _ _ _ _ q507 (@Cash.Proof.aj (Obj.El q2) q6 q431 q508)
   let q510 := Cash.Proof.node q434 q315
   have q511 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q6 q434 q315) (@Cash.Proof.aj (Obj.El q2) q6 q458 q510)
   let q512 := Cash.Proof.node q431 q508
   let q513 := Cash.Proof.node q458 q510
   have q514 := Cash.Proof.both _ _ _ _ _ _ _ q509 q511 (@Cash.Proof.aj (Obj.El q2) q6 q512 q513)
   have q515 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.node q424 q504) (Cash.Proof.node q512 q513)
   have q517 := @Cash.Proof.cLeaf (Obj.El q2) q6 q153 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
   have q518 := @Cash.Proof.cLeaf (Obj.El q2) q6 q290 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q519 := @Cash.Proof.cLeaf (Obj.El q2) q6 q303 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q520 := @Cash.Proof.both (Obj.El q2) _ q297 q321 q492 q314 Cash.Proof.z Cash.Proof.z Cash.Proof.z q518 q519 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
   have q521 := @Cash.Proof.both (Obj.El q2) _ q197 q335 q424 q504 Cash.Proof.z Cash.Proof.z Cash.Proof.z q517 q520 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
   have q522 := @Cash.Proof.aLeaf (Obj.El q2) q6 q12 (⟨29, 0, 7⟩) (⟨0, 13, 7⟩) (⟨2, 0, 0⟩) rfl
   have q523 := @Cash.Proof.cLeaf (Obj.El q2) q6 q241 (⟨1, 0, 127⟩) (⟨0, 1, 127⟩) rfl
   have q524 := @Cash.Proof.right1 (Obj.El q2) _ q349 (Cash.Proof.leaf ⟨0, 1, 127⟩ q241) q340 Cash.Proof.z q349 q523 (@Cash.Proof.azr (Obj.El q2) q6 q349)
   let q525 := Cash.Proof.leaf ⟨2, 0, 0⟩ q12
   have q526 := Cash.Proof.both _ _ _ _ _ _ _ q524 q522 (@Cash.Proof.aj (Obj.El q2) q6 q349 q525)
   have q527 := @Cash.Proof.cLeaf (Obj.El q2) q6 q259 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
   have q528 := @Cash.Proof.cLeaf (Obj.El q2) q6 q274 (⟨0, 1, 255⟩) (⟨1, 0, 255⟩) rfl
   have q529 := @Cash.Proof.cLeaf (Obj.El q2) q6 q306 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q530 := Cash.Proof.both _ _ _ _ _ _ _ q528 q529 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
   have q531 := Cash.Proof.both _ _ _ _ _ _ _ q527 q530 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
   let q532 := Cash.Proof.node q349 q525
   have q533 := Cash.Proof.both _ _ _ _ _ _ _ q526 q531 (@Cash.Proof.azr (Obj.El q2) q6 q532)
   have q534 := @Cash.Proof.both (Obj.El q2) _ (Cash.Proof.node q197 q335) (Cash.Proof.node q343 q344) (Cash.Proof.node q424 q504) (Cash.Proof.node q512 q513) Cash.Proof.z q532 q532 q521 q533 (@Cash.Proof.azl (Obj.El q2) q6 q532)
   have q537 := fun (q1 : (¬Pitch.s ≤ q4 ^ 1000 :)) => have q405 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q404 (@Cash.Proof.negLE _ _ _ _ q1) :); have q410 := (fun (q380 : Cash.L.D (Cash.Proof.node q366 (Cash.Proof.leaf
     ⟨0, 1, 0⟩ q274)) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q363 q381 q383 q384 _ _ 2 _ (Cash.L.refute _ _ q393) q394 (Cash.L.negD _ _ 1 q408 (Cash.L.packD _ _ q405)) q380 rfl :); have q411 := (Cash.L.negD _ _ _
     (@Cash.Proof.both _ _ q366 _ _ q284 _ _ _ q369 q282 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)) (Cash.L.refute _ _ q410) :); have q412 := (@Cash.L.unpackD (Obj.El q2) q6 (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 0⟩ q365) q284) Cash.Proof.Kind.gt q411 :); have q428 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q412 q38 q415) q427 (@Cash.Proof.ajs _ _ _ _) :);
     have q439 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q379 q428 (Cash.Proof.both _ _ _ _ _ _ _ q437 q435 q438) :); have q516 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q439 q501
     (Cash.Proof.both _ _ _ _ _ _ _ q506 q514 q515) :); have q535 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q347 q516 q534 :); have q536 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.L.unpackD _ _ q18) q535
     (@Cash.Proof.both _ _ q16 _ q349 q525 _ _ _ (@Cash.Proof.cLeaf _ _ q15 _ _ (@Eq.refl Bool true)) q14 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q536 :)
   exact Classical.byContradiction q537)

theorem trim_covers : z.tix + z.frost^5 < z.trim := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := frost z
   let q3 := q2 ^ 5
   let q4 := tix z + q3
   have q5 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.one q7
   have q9 := @Iff.mp _ (¬Tropic.Cmp q7 (Ej 0) (Ej 50) q8) (@Iff.refl _) q5
   have q10 := Tropic.Step.cmp_link q7 (Scale.v (EjS 50)) (Ej 50) q8 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
   let q11 := Ej 55
   let q12 := Ej 75
   let q13 := Q 510000000
   let q14 := Tropic.Op.sub q7 (Ej 0) q12
   let q15 := fader z
   let q16 := q15⁻¹
   let q17 := q16 ^ 100
   let q18 : (Hy ℝ) := hnatCast (n z) + 1
   let q19 := Q 1000000000
   let q20 : (Tropic.Basis q7) := { base := 49225, env := Tropic.fork q7 17 (Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q12) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q11) fun h =>
                                      q11)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q13) fun h => q14) (Tropic.fork q7 6 (fun h => Ej 0) (Tropic.fork q7 7 (fun h => Tropic.Op.sub q7 (Ej 0) q13) fun h => Tropic.Op.sub q7 q15 q12))))
                                      (Tropic.fork q7 12 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q15) fun h => Tropic.Op.sub q7 q2 (q16 ^ 1000)) (Tropic.fork q7 11 (fun h => q16 ^ 1000) fun h => q2)) (Tropic.fork q7 14
                                      (Tropic.fork q7 13 (fun h => q3) fun h => q16) (Tropic.fork q7 15 (fun h => q17) (Tropic.fork q7 16 (fun h => tix z) fun h => q4))))) (Tropic.fork q7 26 (Tropic.fork q7 21 (Tropic.fork q7 19
     (Tropic.fork q7 18 (fun h => Tropic.Op.sub q7 (trim z) q4) fun h => trim z) (Tropic.fork q7 20 (fun h => Tropic.Op.sub q7 (trim z) q17) fun h => Tropic.Op.sub q7 (tix z) (q18⁻¹ ^ 2))) (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h =>
     q18⁻¹ ^ 2) fun h => q19) (Tropic.fork q7 24 (fun h => q18) (Tropic.fork q7 25 (fun h => q18⁻¹) fun h => Tropic.Step.cost q7 q12)))) (Tropic.fork q7 30 (Tropic.fork q7 28 (Tropic.fork q7 27 (fun h => Q 510000001) fun h =>
     Tropic.Step.cost q7 (Q 510000001)) (Tropic.fork q7 29 (fun h => Q 700000000) fun h => Tropic.Step.cost q7 (Q 700000000))) (Tropic.fork q7 32 (Tropic.fork q7 31 (fun h => Tropic.Op.sub q7 (hnatCast (n z)) q19) fun h => hnatCast (n z))
     (Tropic.fork q7 33 (fun h => Tropic.Step.cost q7 (Ej 50)) (Tropic.fork q7 34 (fun h => Ej 50) fun h => Tropic.Op.sub q7 (Ej 0) (Ej 50)))))) }
   have q21 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q20 0 q8 49225 rfl rfl)
   have q22 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q20 2 _ 49225 rfl rfl) (Tropic.Mag.rootMark q7 q11)
   have q23 := Tropic.Mag.ofUnit q7 q20 q11 (Tropic.Pack.spot (Nat.pow 49225 0)) q21
   have q24 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 50) 55 rfl)
   have q25 := @Iff.mp _ (¬Tropic.Cmp q7 (Ej 50) q11 q8) (@Iff.refl _) q24
   let q26 := Tropic.Step.two q7
   have q27 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q7 q20 3 q11 49225 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 2 _ 49225 rfl rfl) (Tropic.Step.cost_lb q7 q11) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.twoMark q7 q11)
   have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 q14 _ (@Tropic.spot_intro q7 q20 5 q14 49225 rfl rfl) q12 _ (Tropic.spot_intro q7 q20 1 q12 49225 rfl rfl) _ _
     (@Tropic.spot_intro q7 q20 6 _ 49225 rfl rfl) (@Tropic.Op.subRow q7 _ q12))) _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 7 _ 49225 rfl rfl) q13 _ (Tropic.spot_intro q7 q20 4 q13 49225 rfl rfl) _ _
     (@Tropic.spot_intro q7 q20 6 _ 49225 rfl rfl) (@Tropic.Op.subRow q7 _ q13))
   have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q20 5 q14 49225 rfl rfl) _ _ (Tropic.spot_intro q7 q20 1 q12 49225 rfl rfl) _ _ (Tropic.spot_intro q7 q20 6 (Ej 0) 49225 rfl rfl) (Tropic.Op.subRow q7 (Ej 0) q12)
   have q33 := Tropic.Lin.rzPlus _ _ _ q32 _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 7 _ 49225 rfl rfl) q13 _ (Tropic.spot_intro q7 q20 4 q13 49225 rfl rfl) _ _ (Tropic.spot_intro q7 q20 6
     (Ej 0) 49225 rfl rfl) (@Tropic.Op.subRow q7 _ q13)))
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 8 _ 49225 rfl rfl) q12 _ (Tropic.spot_intro q7 q20 1 q12 49225 rfl rfl) q15 _
     (Tropic.spot_intro q7 q20 9 q15 49225 rfl rfl) (@Tropic.Op.subRow q7 q15 q12))) _ q33
   have q37 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q15 q12) (@And.left _ _ (@weather z qi1)))
   have q38 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q7 q20 8 _ 49225 rfl rfl) q37
   let q40 := Tropic.Step.zero q7
   have q42 := fun (q39 : ¬Tropic.Good q7 true false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q7 true true q13) (Tropic.Op.ltNot q7 q40 q13) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q39)
   have q43 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q7 q20 4 q13 49225 rfl rfl) (Classical.byContradiction q42)
   have q44 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 (Ej 0) q13)) (Tropic.Op.eqSub q7 (Ej 0) q13) (And.left (And.right (Ej_trigger 50)))
   have q45 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q7 q20 7 _ 49225 rfl rfl) (Tropic.Step.of_zero _ _ false q44)
   have q46 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49225 4)) q43 (Tropic.Pack.spot (Nat.pow 49225 7)) q45
   have q47 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49225 8)) q38 _ q46
   have q49 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 55) 75 rfl)
   have q50 := @Iff.mp _ (¬Tropic.Cmp q7 q11 q12 q8) (@Iff.refl _) q49
   let q59 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Q 700000000) q12) (Q 510000001)
   have q67 := Tropic.spot_intro q7 q20 25 (q18⁻¹) 49225 rfl rfl
   have q69 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 31 _ 49225 rfl rfl) q19 _ (Tropic.spot_intro q7 q20 23 q19 49225 rfl rfl) _ _
     (@Tropic.spot_intro q7 q20 32 _ 49225 rfl rfl) (@Tropic.Op.subRow q7 _ q19))) _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 32 _ 49225 rfl rfl) q8 _
     (Tropic.spot_intro q7 q20 0 q8 49225 rfl rfl) q18 _ (Tropic.spot_intro q7 q20 24 q18 49225 rfl rfl) rfl))
   have q72 := fun (q70 : ¬Tropic.Good q7 true false q8) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q70)
   have q73 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q7 q20 0 q8 49225 rfl rfl) (Classical.byContradiction q72)
   have q74 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q69) (Tropic.Pack.spot (Nat.pow 49225 0)) q73
   have q75 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 (hnatCast (n z)) q19)) (Tropic.Op.eqSub q7 (hnatCast (n z)) q19) (@And.left _ _ (@And.right _ _ (@facts z)))
   have q76 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q7 q20 31 _ 49225 rfl rfl) (Tropic.Step.of_zero _ _ false q75)
   have q80 := fun (q68 : ¬Tropic.Promo q7 true q19 q18) => have q77 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q20 24 q18 49225 rfl rfl) q68 :); have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 49225 31)) q76 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 24))) q77 :); (Tropic.Lin.finish q7 q20 true q19 true (Tropic.Pack.spot (Nat.pow 49225 23)) (Tropic.spot_intro q7 q20 23 q19 49225 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 31))
                                                                                                 (Tropic.Pack.spot (Nat.pow 49225 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 32))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 32)) (Tropic.Pack.spot (Nat.pow 49225 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 49225 24)))))) (Tropic.Pack.spot (Nat.pow 49225 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 31)) (Tropic.Pack.swap
                                                                                                 (Tropic.Pack.spot (Nat.pow 49225 24))))) (Tropic.Lin.plus _ _ _ _ _ q74 _ q78) 0 (@Tropic.checked q7 q20 _ 49225 rfl rfl) (@Iff.mp _ _
     (@Tropic.Op.ltNot q7 q40 q19) (@And.left _ _ (@Q_large _))) :)
   have q81 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q80)
   have q82 := @Nat.le_of_ble_eq_true (Nat.succ 700000000) 1000000000 rfl
   have q83 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 700000000) q19 q8) (@Iff.refl _) (Q_gap q82)
   have q84 := Tropic.Step.cmp_link _ q26 _ _ q81 (Tropic.Step.cmp_z _ _ _ _ q83)
   have q85 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q20 24 q18 49225 rfl rfl) _ _ q67 rfl q84
   have q86 := Tropic.Mag.ofUnit _ _ q59 _ (Tropic.Mag.negUnit _ _ _ q85)
   have q89 := fun (q87 : Tropic.Good q7 false false q18⁻¹) => Tropic.Step.cmp_link _ q26 _ _ q81 (Tropic.Step.cmp_z _ _ _ _ q83) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q18 _ rfl _ _) q87)
   have q90 := Tropic.Mag.ofPow _ _ _ _ q67 _ _ (@Tropic.spot_intro q7 q20 22 _ 49225 rfl rfl) _ rfl q89
   have q91 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q86 2) _ (Tropic.Mag.ofUnit _ _ q59 _ q90)
   have q93 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q59 _ _ (@Tropic.Mag.rootMark q7 q59))
   have q94 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q20 26 _ 49225 rfl rfl) q93
   have q95 := Tropic.Mag.strong _ _ q59 _ _ _ (Tropic.spot_intro q7 q20 0 q8 49225 rfl rfl) _ _ (Tropic.spot_intro q7 q20 23 q19 49225 rfl rfl) q83 q10
   have q96 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q20 q59 _ (@Tropic.Mag.weak q7 q20 q59 q26 q12 _ (Tropic.spot_intro q7 q20 1 q12 49225 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 26 _ 49225 rfl rfl) (@Tropic.Step.cost_lb q7 q12)
     (Tropic.Step.cmp_z _ _ _ _ q50) (@Tropic.Mag.twoMark q7 q59)) 100) _ q95
   have q97 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q94 100) _ q96
   have q99 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 20 _ 49225 rfl rfl) q17 _ (Tropic.spot_intro q7 q20 15 q17 49225 rfl rfl) _ _
     (@Tropic.spot_intro q7 q20 19 _ 49225 rfl rfl) (@Tropic.Op.subRow q7 _ q17))) _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 21 _ 49225 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 22 _ 49225 rfl rfl) _ _
     (@Tropic.spot_intro q7 q20 16 _ 49225 rfl rfl) (@Tropic.Op.subRow q7 _ _))
   have q100 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 16 _ 49225 rfl rfl) q3 _ (@Tropic.spot_intro q7 q20 13 q3 49225 rfl rfl) q4 _
     (@Tropic.spot_intro q7 q20 17 q4 49225 rfl rfl) rfl) _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 18 _ 49225 rfl rfl) q4 _ (@Tropic.spot_intro q7 q20 17 q4 49225 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 19 _ 49225 rfl rfl)
     (@Tropic.Op.subRow q7 _ q4))) _ q99
   have q106 := fun (q102 : Tropic.Good q7 false false q2) => have q103 := (Tropic.Step.of_zero q7 q3 true (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q7 q2 q3 4 rfl) q102) :); have q104 := (Iff.mp
     (Tropic.Step.pow_odd q7 q2 q3 2 rfl true) q103 :); (@Iff.mp (0 < q2) (¬Tropic.Good q7 true true q2) (Tropic.Op.ltNot q7 q40 q2) (@And.left _ _ (@frost_small z qi1)) q104 :)
   have q107 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q20 12 q2 49225 rfl rfl) _ _ (Tropic.spot_intro q7 q20 13 q3 49225 rfl rfl) _ rfl q106
   have q108 := Tropic.Mag.times _ _ _ _ q23 4900
   have q109 := Tropic.Mag.ofUnit _ _ q11 _ q107
   have q114 := Tropic.spot_intro q7 q20 11 (q16 ^ 1000 :) 49225 rfl rfl
   have q116 := Tropic.spot_intro q7 q20 10 (Tropic.Op.sub q7 q2 (q16 ^ 1000) :) 49225 rfl rfl
   have q117 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q2 (q16 ^ 1000)) :) (Tropic.Op.leSub q7 q2 (q16 ^ 1000 :)) (@And.right _ _ (@frost_small z qi1))
   have q121 := fun (q115 : (¬Tropic.Cmp q7 q26 q2 (q16 ^ 1000) :)) => have q118 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 11))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q114 q115) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 49225 10))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q116 q117) :); have q119 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q20 _ q2 _ (@Tropic.Lin.radd q7 q20 _ _
     (@Tropic.spot_intro q7 q20 10 _ 49225 rfl rfl) _ _ q114 q2 _ (Tropic.spot_intro q7 q20 12 q2 49225 rfl rfl) (@Tropic.Op.subRow q7 q2 _))) _ q118 :);
     (Tropic.Lin.finish q7 q20 true q2 true (Tropic.Pack.spot (Nat.pow 49225 12)) (Tropic.spot_intro q7 q20 12 q2 49225 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 10)) (Tropic.Pack.spot
        (Nat.pow 49225 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 10))))) q119 0
        (@Tropic.checked q7 q20 _ 49225 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q40 q2) (@And.left _ _ (@frost_small z qi1))) :)
   have q122 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 12 q2 49225 rfl rfl) _ _ q114 (Classical.byContradiction q121) q106 (Tropic.Mag.twoMark q7 q11)
   have q140 := And.right (@And.right _ _ (@And.right _ _ (@weather z qi1)))
   have q141 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 (trim z) q17)) (Tropic.Op.eqSub q7 (trim z) q17) (And.left q140)
   have q142 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q7 q20 20 _ 49225 rfl rfl) (Tropic.Step.of_zero _ _ false q141)
   have q143 := Tropic.spot_intro q7 q20 21 (Tropic.Op.sub q7 (tix z) (q18⁻¹ ^ 2) :) 49225 rfl rfl
   have q144 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ _) (@And.right _ _ q140))
   have q156 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q15 q12) (@And.left _ _ (@weather z qi1)))
   have q157 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q7 q20 8 _ 49225 rfl rfl) q156
   have q167 := Tropic.checked q7 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49225 0)) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 9)) (Tropic.Pack.spot (Nat.pow 49225 14))) 100)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49225 14)) 100) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 15))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 24))
     (Tropic.Pack.spot (Nat.pow 49225 25)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49225 25)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 22))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 26))) 100) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 26)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 1)))) 100)
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 0)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 24)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 49225 23)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 15)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 49225 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 9)))) 100)))))) 49225 rfl rfl
   have q169 := Tropic.spot_intro q7 q20 27 (Q 510000001) 49225 rfl rfl
   have q170 := @Iff.mp _ (¬Tropic.Cmp q7 q12 (Q 510000001) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Ej_trigger _)))
   have q171 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q20 28 _ 49225 rfl rfl) (@Tropic.Mag.rightMark q7 q59 _ _ (@Tropic.Mag.rootMark q7 q59))
   have q172 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 510000001 rfl
   have q173 := @Iff.mp _ (¬Tropic.Cmp q7 q13 (Q 510000001) q8) (@Iff.refl _) (Q_gap q172)
   have q174 := Tropic.Mag.weak _ _ _ q26 _ _ q169 _ _ (@Tropic.spot_intro q7 q20 28 _ 49225 rfl rfl) (Tropic.Step.cost_lb q7 (Q 510000001)) (Tropic.Step.cmp_z _ _ _ _ q173) (Tropic.Mag.twoMark q7 q59)
   have q175 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q59 _ q21) _ (Tropic.Mag.plus _ _ _ _ q171 _ q174)
   have q176 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q8 49225 rfl rfl) _ _ q169 q170 q10 _ q175 (@Tropic.checked q7 q20 _ 49225 rfl rfl)
   have q177 := Tropic.spot_intro q7 q20 29 (Q 700000000) 49225 rfl rfl
   have q178 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q59 _ _ (@Tropic.Mag.rootMark q7 q59))
   have q179 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q20 30 _ 49225 rfl rfl) q178
   have q180 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 700000000 rfl
   have q181 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 510000001) (Q 700000000) q8) (@Iff.refl _) (Q_gap q180)
   have q182 := Tropic.Mag.weak _ _ _ q26 _ _ q177 _ _ (@Tropic.spot_intro q7 q20 30 _ 49225 rfl rfl) (Tropic.Step.cost_lb q7 (Q 700000000)) (Tropic.Step.cmp_z _ _ _ _ q181) (Tropic.Mag.twoMark q7 q59)
   have q183 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q59 _ q21) _ (Tropic.Mag.plus _ _ _ _ q179 _ q182)
   have q184 := Tropic.checked q7 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 0))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 30))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 30)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 29))))))) 49225 rfl rfl
   have q185 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q8 49225 rfl rfl) _ _ q177 q181 q10 _ q183 q184
   have q191 := Tropic.spot_intro q7 q20 7 (Tropic.Op.sub q7 (Ej 0) q13) 49225 rfl rfl
   have q192 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ q191 (Tropic.Step.of_zero _ _ true q44)
   have q195 := @Iff.mp _ (Tropic.Good q7 true true q14) (Tropic.Op.leSub q7 (Ej 0) q12) (@And.left _ _ (@Ej_trigger _))
   have q196 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q7 q20 5 q14 49225 rfl rfl) q195
   have q197 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 5))) q196 (Tropic.Pack.spot (Nat.pow 49225 7)) (@Tropic.Lin.ofGood q7 q20 _ q13 _ _ _ q191 (Tropic.Step.of_zero _ _ false q44))
   have q201 := fun (q194 : ¬Tropic.Promo q7 true q13 q12) => have q198 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q20 1 q12 49225 rfl rfl) q194 :); have q199 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q7 q20 _ q13 _ q33) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 1))) q198 :);
     (Tropic.Lin.finish q7 q20 true q13 true (Tropic.Pack.spot (Nat.pow 49225 4)) (Tropic.spot_intro q7 q20 4 q13 49225 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 49225 5)) (Tropic.Pack.spot (Nat.pow 49225 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 7)) (Tropic.Pack.spot
        (Nat.pow 49225 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 5))) (Tropic.Pack.spot
        (Nat.pow 49225 7)))) (Tropic.Lin.plus _ _ _ _ _ q199 _ q197) 0 (@Tropic.checked q7 q20 _ 49225 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q40 q13) (@And.left _ _ (@Q_large _))) :)
   have q202 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q201)
   have q207 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q20 33 _ 49225 rfl rfl) (Tropic.Mag.rootMark q7 (Ej 50))
   have q208 := Tropic.Mag.ofUnit _ _ (Ej 50) _ q21
   have q209 := Tropic.spot_intro q7 q20 34 (Ej 50) 49225 rfl rfl
   have q211 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _ q191 q13 _ (Tropic.spot_intro q7 q20 4 q13 49225 rfl rfl) _ _ (Tropic.spot_intro q7 q20 6 (Ej 0) 49225 rfl rfl)
     (@Tropic.Op.subRow q7 _ q13))) _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 35 _ 49225 rfl rfl) _ _ q209 _ _ (Tropic.spot_intro q7 q20 6 (Ej 0) 49225 rfl rfl) (@Tropic.Op.subRow q7 _ _))
   have q212 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q211) (Tropic.Pack.spot (Nat.pow 49225 7)) (@Tropic.Lin.ofGood q7 q20 _ q13 _ _ _ q191 (Tropic.Step.of_zero _ _ false q44))
   have q213 := Tropic.spot_intro q7 q20 35 (Tropic.Op.sub q7 (Ej 0) (Ej 50)) 49225 rfl rfl
   have q214 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Ej 0) (Ej 50))) (Tropic.Op.leSub q7 (Ej 0) (Ej 50)) (@And.left _ _ (Ej_trigger 50))
   have q217 := fun (q210 : ¬Tropic.Promo q7 true q13 (Ej 50)) => have q215 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 34))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q209 q210) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 49225 35))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q213 q214) :); (Tropic.Lin.finish q7 q20 true q13 true (Tropic.Pack.spot (Nat.pow 49225 4)) (Tropic.spot_intro q7 q20 4 q13 49225 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 7))
                                                                                                 (Tropic.Pack.spot (Nat.pow 49225 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.spot (Nat.pow 49225 35)) (Tropic.Pack.spot (Nat.pow 49225 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 6)))))
                                                                                                 (Tropic.Pack.spot (Nat.pow 49225 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 34))) (Tropic.Pack.swap
                                                                                                 (Tropic.Pack.spot (Nat.pow 49225 35))))) (Tropic.Lin.plus _ _ _ _ _ q212 _ q215) 0 (@Tropic.checked q7 q20 _ 49225 rfl rfl) (@Iff.mp _ _
     (Tropic.Op.ltNot q7 q40 q13) (@And.left _ _ (@Q_large _))) :)
   have q218 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q217)
   have q219 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 510000000 rfl
   have q220 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 400000000) q13 q8) (@Iff.refl _) (Q_gap q219)
   have q221 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q7 q20 4 q13 49225 rfl rfl) _ _ q209 q218 (Tropic.Step.cmp_z _ _ _ _ q220) (Tropic.Mag.twoMark q7 (Ej 50))
   have q226 := fun (q206 : Tropic.Cmp q7 q26 q11 q13) => have q222 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 3 q11 49225 rfl rfl) _ _ (Tropic.spot_intro q7 q20 4 q13 49225 rfl rfl) q206 (Tropic.Step.cmp_z _ _ _ _ q25)
     (Tropic.Mag.twoMark q7 (Ej 50)) :); have q223 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q20 _ q26 _ _ (@Tropic.spot_intro q7 q20 34 _ 49225 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 33 _ 49225 rfl rfl) (@Tropic.Step.cost_lb q7 _)
     (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.twoMark q7 _)) _ (Tropic.Mag.plus _ _ _ _ q221 _ q222) :); have q224 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q208 _ q207) _ q223 :); have q225 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q20 0 q8 49225 rfl rfl) _ _ (Tropic.spot_intro q7 q20 3 q11 49225 rfl rfl) q25 q10 _ q224 (@Tropic.checked q7 q20 _ 49225 rfl rfl) :); (Tropic.Mag.finish _ _ q225 :)
   have q227 := Tropic.Mag.strong _ _ q11 _ _ _ (Tropic.spot_intro q7 q20 4 q13 49225 rfl rfl) _ _ (Tropic.spot_intro q7 q20 3 q11 49225 rfl rfl) q226 (Tropic.Step.cmp_z _ _ _ _ q220)
   have q230 := Tropic.checked q7 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 49225 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 4)))))))) 49225 rfl rfl
   have q232 := fun (q1 : ¬q4 < trim z) => have q135 := (fun (q133 : ¬Tropic.Op.le q7 (trim z) q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q7 q4 _) q133) :); have q136 := (@Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (trim z) q4))
     (Tropic.Op.leSub q7 (trim z) q4) (Classical.byContradiction q135) :); have q137 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q7 q20 18 _ 49225 rfl rfl) q136 :); have q187 := (fun (q30 : Tropic.Cmp q7 q26 q12 q14) =>
     have q53 := (fun (q48 : Tropic.Good q7 true false q14) => have q51 := (Tropic.Step.sign_zero _ _ q48 (@Iff.mp _ _ (@Tropic.Op.leSub q7 _ q12) (@And.left _ _ (@Ej_trigger _))) :); (Tropic.Step.cmp_link _ _ _ _ q30
     (Tropic.Step.cmp_z _ _ _ _ q50) q51 :) :); have q55 := (fun (q31 : ¬Tropic.Promo q7 true q14 q15) => have q35 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q20 9 q15 49225 rfl rfl) q31 :);
     have q36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q34) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 9))) q35 :); (Tropic.Lin.finish q7 q20 true q14 false (Tropic.Pack.spot (Nat.pow 49225 5))
     (Tropic.spot_intro q7 q20 5 q14 49225 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 8)) (Tropic.Pack.spot (Nat.pow 49225 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 5)) (Tropic.Pack.spot (Nat.pow 49225 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 49225 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 7)) (Tropic.Pack.spot (Nat.pow 49225 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 6))))))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 49225 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 8)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 4)) (Tropic.Pack.spot (Nat.pow 49225 7))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q47) 0
     (@Tropic.checked q7 q20 _ 49225 rfl rfl) q53 :) :); have q56 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q55) :); have q57 := (Tropic.Step.cmp_link _ _ _ _ q30 (Tropic.Step.cmp_z _ _ _ _ q50) :);
     have q58 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q20 9 q15 49225 rfl rfl) _ _ (Tropic.spot_intro q7 q20 14 q16 49225 rfl rfl) rfl (Tropic.Step.cmp_link _ q26 _ _ q56 q57) :); have q60 := (Tropic.Mag.times _ _ _ _
     (Tropic.Mag.ofUnit _ _ q59 _ q58) 100 :); have q61 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q20 _ _ (@Tropic.Mag.ofUnit q7 q20 _ _ q21) 2) _ q60 :); have q64 := (fun (q62 : Tropic.Good q7 false false q16) =>
     Tropic.Step.cmp_link _ q26 _ _ q56 q57 (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q15 q16 rfl _ _) q62) :); have q65 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q20 14 q16 49225 rfl rfl) _ _
     (Tropic.spot_intro q7 q20 15 q17 49225 rfl rfl) _ rfl q64 :); have q66 := (Tropic.Mag.ofUnit _ _ q59 _ (Tropic.Mag.negUnit _ _ _ q65) :); have q92 := (Tropic.Mag.plus _ _ _ _ q61 _ (Tropic.Mag.plus _ _ _ _ q66 _ q91) :);
     have q110 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q7 q20 q11 _ (@Tropic.Mag.ofPow q7 q20 q16 _ (Tropic.spot_intro q7 q20 14 q16 49225 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 11 _ 49225 rfl rfl) 1000 rfl q64)) 5 :);
     have q111 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q20 q11 _ (Tropic.Mag.negUnit _ _ _ q65)) _ q110 :); have q112 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q20 q11 _ (@Tropic.Mag.ofUnit q7 q20 q11 _
     (@Tropic.Mag.negUnit q7 q20 _ q58)) 4900) _ q111 :); have q113 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q108 _ q109) _ q112 :); have q125 := (fun (q123 : Tropic.Good q7 false false q17) => have q124 := (Iff.mp
     (Tropic.Step.inv_good q7 q15 q16 rfl false false) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q16 q17 99 rfl) q123) :); (Tropic.Step.cmp_link _ q26 _ _ q56 q57 q124 :) :); have q131 := (fun (q101 : Tropic.Cmp q7 q26 q17 q3) =>
     have q126 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 15 q17 49225 rfl rfl) _ _ (Tropic.spot_intro q7 q20 13 q3 49225 rfl rfl) q101 q125 (Tropic.Mag.twoMark q7 q11) :); have q127 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ q122 5) _ q126 :); have q128 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q20 q11 _ (@Tropic.Mag.weak q7 q20 q11 q26 q14 _ (Tropic.spot_intro q7 q20 5 q14 49225 rfl rfl) q15 _
     (Tropic.spot_intro q7 q20 9 q15 49225 rfl rfl) q56 q57 (Tropic.Mag.twoMark q7 q11)) 4900) _ q127 :); have q129 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q20 q11 _ (@Tropic.Mag.times q7 q20 q11 _
     (@Tropic.Mag.strong q7 q20 q11 q11 q8 _ (Tropic.spot_intro q7 q20 0 q8 49225 rfl rfl) q12 _ (Tropic.spot_intro q7 q20 1 q12 49225 rfl rfl) q50 q10) 4899) _ (@Tropic.Mag.times q7 q20 q11 _ (@Tropic.Mag.weak q7 q20 q11 q26 q12 _
     (Tropic.spot_intro q7 q20 1 q12 49225 rfl rfl) q14 _ (Tropic.spot_intro q7 q20 5 q14 49225 rfl rfl) q30 (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.twoMark q7 q11)) 4900)) _ q128 :); have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q20 0 q8 49225 rfl rfl) _ _ (Tropic.spot_intro q7 q20 1 q12 49225 rfl rfl) q50 q10 _ (Tropic.Mag.plus _ _ _ _ q113 _ q129) (@Tropic.checked q7 q20 _ 49225 rfl rfl) :); (Tropic.Mag.finish _ _ q130 :) :);
     have q132 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q20 13 q3 49225 rfl rfl) q131 :); have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 13))) q132 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 49225 18))) q137 :); have q139 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q100) _ q138 :); have q150 := (fun (q148 : Tropic.Good q7 true true q17) => have q149 := (Iff.mp
     (Tropic.Step.inv_good q7 q15 q16 rfl false false) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q16 q17 99 rfl) (@Tropic.Step.sign_zero q7 q17 (@Tropic.Step.pow_even q7 q16 q17 50 rfl) q148)) :);
     (Tropic.Step.cmp_link _ q26 _ _ q56 q57 q149 :) :); have q152 := (fun (q98 : (¬Tropic.Cmp q7 q26 q17 (q18⁻¹ ^ 2) :)) => have q145 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q7 q20 22 _ 49225 rfl rfl) q98 :);
     have q146 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 22))) q145 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 21))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q143 q144) :);
     have q147 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49225 20)) q142 _ q146 :); (Tropic.Lin.finish q7 q20 true q17 true (Tropic.Pack.spot (Nat.pow 49225 15)) (Tropic.spot_intro q7 q20 15 q17 49225 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 16)) (Tropic.Pack.spot (Nat.pow 49225 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 17))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 18)) (Tropic.Pack.spot (Nat.pow 49225 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 19))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 20)) (Tropic.Pack.spot (Nat.pow 49225 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 21))
     (Tropic.Pack.spot (Nat.pow 49225 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 16)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 18)))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 20)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 21)))))) (Tropic.Lin.plus _ _ _ _ _ q139 _ q147) 0
     (@Tropic.checked q7 q20 _ 49225 rfl rfl) q150 :) :); have q153 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 15 q17 49225 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 22 _ 49225 rfl rfl) (Classical.byContradiction q152) q125
     (Tropic.Mag.twoMark q7 q59) :); have q160 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q55) :); have q162 := (fun (q154 : ¬Tropic.Cmp q7 q26 q15 q12) => have q155 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q7 q20 1 q12 49225 rfl rfl) q154 :); have q158 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 1))) q155 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 8))) q157 :);
     have q159 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q20 _ q15 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 8 _ 49225 rfl rfl) q12 _ (Tropic.spot_intro q7 q20 1 q12 49225 rfl rfl) q15 _
     (Tropic.spot_intro q7 q20 9 q15 49225 rfl rfl) (@Tropic.Op.subRow q7 q15 q12))) _ q158 :); (Tropic.Lin.finish q7 q20 true q15 true (Tropic.Pack.spot (Nat.pow 49225 9)) (Tropic.spot_intro q7 q20 9 q15 49225 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 8)) (Tropic.Pack.spot (Nat.pow 49225 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 49225 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 8))))) q159 0 (@Tropic.checked q7 q20 _ 49225 rfl rfl) q160 :) :); have q163 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 9 q15 49225 rfl rfl) _ _
     (Tropic.spot_intro q7 q20 1 q12 49225 rfl rfl) (Classical.byContradiction q162) (Tropic.Step.cmp_link _ q26 _ _ q56 q57) (Tropic.Mag.twoMark q7 q59) :); have q164 := (Tropic.Mag.plus _ _ _ _ q153 _
     (Tropic.Mag.times _ _ _ _ q163 100) :); have q165 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q20 q59 _ (@Tropic.Mag.weak q7 q20 q59 q26 q19 _ (Tropic.spot_intro q7 q20 23 q19 49225 rfl rfl) q18 _
     (Tropic.spot_intro q7 q20 24 q18 49225 rfl rfl) q81 (Tropic.Step.cmp_z _ _ _ _ q83) (@Tropic.Mag.twoMark q7 q59)) 2) _ q164 :); have q166 := (Tropic.Mag.plus _ _ _ _ q92 _ (Tropic.Mag.plus _ _ _ _ q97 _ q165) :);
     have q168 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q8 49225 rfl rfl) _ _ (Tropic.spot_intro q7 q20 23 q19 49225 rfl rfl) q83 q10 _ q166 q167 :); have q186 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q168 q176) q185 :); (Tropic.Mag.finish _ _ q186 :) :); have q188 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q20 5 q14 49225 rfl rfl) q187 :); have q189 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q12 _ q29) (Tropic.Pack.spot (Nat.pow 49225 5)) q188 :); have q204 := (fun (q28 : ¬Tropic.Cmp q7 q26 q12 q13) => have q190 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q7 q20 4 q13 49225 rfl rfl) q28 :); have q193 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 4))) q190 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 7))) q192 :);
     (Tropic.Lin.finish q7 q20 true q12 true (Tropic.Pack.spot (Nat.pow 49225 1)) (Tropic.spot_intro q7 q20 1 q12 49225 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 49225 5)) (Tropic.Pack.spot (Nat.pow 49225 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49225 7)) (Tropic.Pack.spot
     (Nat.pow 49225 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 6))))) (Tropic.Pack.spot (Nat.pow 49225 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49225 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 49225 7))))) (Tropic.Lin.plus _ _ _ _ _ q189 _ q193) 0 (@Tropic.checked q7 q20 _ 49225 rfl rfl) q202 :) :); have q205 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 1 q12 49225 rfl rfl) _ _
     (Tropic.spot_intro q7 q20 4 q13 49225 rfl rfl) (Classical.byContradiction q204) (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.twoMark q7 q11) :); have q228 := (Tropic.Mag.plus _ _ _ _ q27 _ (Tropic.Mag.plus _ _ _ _ q205 _ q227) :);
     have q229 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q23 _ q22) _ q228 :); have q231 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q8 49225 rfl rfl) _ _
     (Tropic.spot_intro q7 q20 1 q12 49225 rfl rfl) q50 q10 _ q229 q230 :); (Tropic.Mag.finish _ _ q231 :)
   exact Classical.byContradiction q232)

theorem fold_covers :
    z.tix + z.fader^10 ≤ z.n * z.fold := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := fader z
   let q3 := tix z + q2 ^ 10
   let q4 : (Hy ℝ) := hnatCast (n z)
   let q5 := fold z
   let q6 := q4 * q5
   have q7 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Tropic.Step.one q9
   have q11 := @Iff.mp _ (¬Tropic.Cmp q9 (Q 300000000) (Q 400000000) q10) (@Iff.refl _) (Q_gap q7)
   have q12 := Tropic.Step.cmp_link q9 (Scale.v (high z).h) (Q 400000000) q10 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q11)
   let q13 := Ej 75
   let q14 := Ej 0
   let q15 := Q 510000000
   let q16 := Tropic.Op.sub q9 q14 q13
   let q17 := q2⁻¹
   let q18 := q17 ^ 10
   let q19 := Q 1000000000
   let q20 := q4 + 1
   let q21 := q20⁻¹ ^ 2
   let q22 : (Tropic.Basis q9) := { base := 155, env := Tropic.fork q9 17 (Tropic.fork q9 8 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q10) fun h => q13) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 q14) fun h =>
                                      q14)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => q15) fun h => Ej 50) (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 (Ej 50)) (Tropic.fork q9 7 (fun h => Ej 55) fun h => Tropic.Step.cost q9
                                      (Ej 55))))) (Tropic.fork q9 12 (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h => Tropic.Op.sub q9 q14 q15) fun h => q16) (Tropic.fork q9 11 (fun h => Tropic.Op.sub q9 q2 q13) fun h => q2))
                                      (Tropic.fork q9 14 (Tropic.fork q9 13 (fun h => Tropic.Op.sub q9 q5 q18) fun h => q18) (Tropic.fork q9 15 (fun h => q5) (Tropic.fork q9 16 (fun h => q19) fun h => q2 ^ 10))))) (Tropic.fork q9 26
     (Tropic.fork q9 21 (Tropic.fork q9 19 (Tropic.fork q9 18 (fun h => q4) fun h => q6) (Tropic.fork q9 20 (fun h => q17) fun h => Tropic.Step.cost q9 q13)) (Tropic.fork q9 23 (Tropic.fork q9 22 (fun h => Q 510000001) fun h =>
     Tropic.Step.cost q9 (Q 510000001)) (Tropic.fork q9 24 (fun h => Q 700000000) (Tropic.fork q9 25 (fun h => Tropic.Step.cost q9 (Q 700000000)) fun h => Tropic.Op.sub q9 q4 q19)))) (Tropic.fork q9 30 (Tropic.fork q9 28 (Tropic.fork q9 27
     (fun h => tix z) fun h => q3) (Tropic.fork q9 29 (fun h => Tropic.Op.sub q9 q3 q6) fun h => Tropic.Op.sub q9 (tix z) q21)) (Tropic.fork q9 32 (Tropic.fork q9 31 (fun h => q21) fun h => q20) (Tropic.fork q9 33 (fun h => q20⁻¹)
     (Tropic.fork q9 34 (fun h => hnatCast (high z).T) fun h => hnatCast (high z).T ^ 4))))) }
   have q23 := Tropic.spot_intro q9 q22 2 (Tropic.Step.cost q9 q14) 155 rfl rfl
   have q24 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Ej 55) q14) (Ej 50))
   have q25 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q24)
   have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ (@Tropic.spot_intro q9 _ 0 q10 155 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q23 q25)
   have q28 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 _ _ (@Tropic.spot_intro q9 q22 9 _ 155 rfl rfl) q15 _ (Tropic.spot_intro q9 q22 4 q15 155 rfl rfl) q14 _
     (Tropic.spot_intro q9 q22 3 q14 155 rfl rfl) (@Tropic.Op.subRow q9 q14 q15)))
   have q30 := @Iff.mp _ (Tropic.Good q9 false false (Tropic.Op.sub q9 q14 q15)) (Tropic.Op.eqSub q9 q14 q15) (And.left (And.right (Ej_trigger 50)))
   have q31 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q9 q22 9 _ 155 rfl rfl) (Tropic.Step.of_zero _ _ false q30)
   have q34 := fun (q27 : ¬Tropic.Promo q9 true q15 q14) => have q29 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q22 3 q14 155 rfl rfl) q27 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 155 3))) q29 (Tropic.Pack.spot (Nat.pow 155 9)) q31 :); (Tropic.Lin.finish q9 q22 true q15 true (Tropic.Pack.spot (Nat.pow 155 4)) (Tropic.spot_intro q9 q22 4 q15 155 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 9)) (Tropic.Pack.spot (Nat.pow 155 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 3)))))
                                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 3))) (Tropic.Pack.spot (Nat.pow 155 9)))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q32) 0
                                                                         (@Tropic.checked q9 q22 _ 155 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q9 _ q15) (@And.left _ _ (@Q_large _))) :)
   have q35 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q34)
   have q36 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 510000000 rfl
   have q37 := @Iff.mp _ (¬Tropic.Cmp q9 (Q 400000000) q15 q10) (@Iff.refl _) (Q_gap q36)
   let q38 := Tropic.Step.two q9
   have q39 := Tropic.Step.cmp_link _ q38 _ _ q35 (Tropic.Step.cmp_z _ _ _ _ q37)
   have q40 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Ej 55) q14) (Ej 50))
   have q41 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q9 q22 3 q14 155 rfl rfl) _ _ q23 (Tropic.Step.cost_lb q9 q14) q39 q40
   have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 q16 _ (@Tropic.spot_intro q9 q22 10 q16 155 rfl rfl) q13 _ (Tropic.spot_intro q9 q22 1 q13 155 rfl rfl) q14 _
     (Tropic.spot_intro q9 q22 3 q14 155 rfl rfl) (@Tropic.Op.subRow q9 q14 q13))) _ (@Tropic.Lin.radd q9 q22 _ _ (@Tropic.spot_intro q9 q22 9 _ 155 rfl rfl) q15 _ (Tropic.spot_intro q9 q22 4 q15 155 rfl rfl) q14 _
     (Tropic.spot_intro q9 q22 3 q14 155 rfl rfl) (@Tropic.Op.subRow q9 q14 q15))
   have q45 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 55) 75 rfl)
   have q46 := @Iff.mp _ (¬Tropic.Cmp q9 (Ej 55) q13 q10) (@Iff.refl _) q45
   have q48 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q22 10 q16 155 rfl rfl) _ _ (Tropic.spot_intro q9 q22 1 q13 155 rfl rfl) _ _ (Tropic.spot_intro q9 q22 3 q14 155 rfl rfl) (Tropic.Op.subRow q9 q14 q13)
   have q49 := Tropic.Lin.rzPlus _ _ _ q48 _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 _ _ (@Tropic.spot_intro q9 q22 9 _ 155 rfl rfl) q15 _ (Tropic.spot_intro q9 q22 4 q15 155 rfl rfl) q14 _
     (Tropic.spot_intro q9 q22 3 q14 155 rfl rfl) (@Tropic.Op.subRow q9 q14 q15)))
   have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 _ _ (@Tropic.spot_intro q9 q22 11 _ 155 rfl rfl) q13 _ (Tropic.spot_intro q9 q22 1 q13 155 rfl rfl) q2 _
     (@Tropic.spot_intro q9 q22 12 q2 155 rfl rfl) (@Tropic.Op.subRow q9 q2 q13))) _ q49
   have q53 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v (high z).sharp) q4 (hnatCast (high z).T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
   have q55 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 _ _ (@Tropic.spot_intro q9 q22 13 _ 155 rfl rfl) q18 _ (Tropic.spot_intro q9 q22 14 q18 155 rfl rfl) q5 _
     (Tropic.spot_intro q9 q22 15 q5 155 rfl rfl) (@Tropic.Op.subRow q9 q5 q18)))
   have q57 := And.left (@And.right _ _ (@And.right _ _ (@weather z qi1)))
   have q58 := @Iff.mp _ (Tropic.Good q9 false false (Tropic.Op.sub q9 q5 q18)) (Tropic.Op.eqSub q9 q5 q18) q57
   have q59 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q9 q22 13 _ 155 rfl rfl) (Tropic.Step.of_zero _ _ false q58)
   let q72 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Q 700000000) q13) (Q 510000001)
   have q84 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 _ _ (@Tropic.spot_intro q9 q22 26 _ 155 rfl rfl) q19 _ (Tropic.spot_intro q9 q22 16 q19 155 rfl rfl) q4 _
     (Tropic.spot_intro q9 q22 18 q4 155 rfl rfl) (@Tropic.Op.subRow q9 q4 q19))) _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 q4 _ (Tropic.spot_intro q9 q22 18 q4 155 rfl rfl) q10 _
     (Tropic.spot_intro q9 q22 0 q10 155 rfl rfl) q20 _ (Tropic.spot_intro q9 q22 32 q20 155 rfl rfl) rfl))
   have q87 := fun (q85 : ¬Tropic.Good q9 true false q10) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q85)
   have q88 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q9 q22 0 q10 155 rfl rfl) (Classical.byContradiction q87)
   have q89 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q84) (Tropic.Pack.spot (Nat.pow 155 0)) q88
   have q90 := @Iff.mp _ (Tropic.Good q9 false false (Tropic.Op.sub q9 q4 q19)) (Tropic.Op.eqSub q9 q4 q19) (@And.left _ _ (@And.right _ _ (@facts z)))
   have q91 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q9 q22 26 _ 155 rfl rfl) (Tropic.Step.of_zero _ _ false q90)
   have q95 := fun (q83 : ¬Tropic.Promo q9 true q19 q20) => have q92 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q22 32 q20 155 rfl rfl) q83 :); have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 155 26)) q91
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 32))) q92 :); (Tropic.Lin.finish q9 q22 true q19 true (Tropic.Pack.spot (Nat.pow 155 16)) (Tropic.spot_intro q9 q22 16 q19 155 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 26)) (Tropic.Pack.spot (Nat.pow 155 16))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 155 18))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 18)) (Tropic.Pack.spot (Nat.pow 155 0)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 32)))))) (Tropic.Pack.spot (Nat.pow 155 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 26)) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 155 32))))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q93) 0 (@Tropic.checked q9 q22 _ 155 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q9 _ q19)
     (@And.left _ _ (@Q_large _))) :)
   have q96 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q95)
   have q97 := @Nat.le_of_ble_eq_true (Nat.succ 700000000) 1000000000 rfl
   have q98 := @Iff.mp _ (¬Tropic.Cmp q9 (Q 700000000) q19 q10) (@Iff.refl _) (Q_gap q97)
   have q99 := Tropic.Step.cmp_link _ q38 _ _ q96 (Tropic.Step.cmp_z _ _ _ _ q98)
   have q100 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q9 q22 32 q20 155 rfl rfl) _ _ (Tropic.spot_intro q9 q22 33 (q20⁻¹) 155 rfl rfl) rfl q99
   have q101 := Tropic.Mag.ofUnit _ _ q72 _ (Tropic.Mag.negUnit _ _ _ q100)
   have q104 := fun (q102 : Tropic.Good q9 false false q20⁻¹) => Tropic.Step.cmp_link _ q38 _ _ q96 (Tropic.Step.cmp_z _ _ _ _ q98) (@Iff.mp _ _ (@Tropic.Step.inv_good q9 q20 _ rfl _ _) q102)
   have q105 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q9 q22 33 (q20⁻¹) 155 rfl rfl) _ _ (Tropic.spot_intro q9 q22 31 q21 155 rfl rfl) _ rfl q104
   have q106 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q101 2) _ (Tropic.Mag.ofUnit _ _ q72 _ q105)
   have q107 := Tropic.spot_intro q9 q22 34 (hnatCast (high z).T) 155 rfl rfl
   have q108 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v (high z).sharp) (hnatCast (high z).T) q10) (@Iff.refl _) (@And.left _ _ (@Settings.bounds _))
   have q109 := Tropic.Mag.ofPow _ _ _ _ q107 _ _ (@Tropic.spot_intro q9 q22 35 _ 155 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q108)
   have q110 := Tropic.Mag.ofUnit _ _ q72 _ (Tropic.Mag.negUnit _ _ _ q109)
   have q113 := fun (q111 : (Tropic.Good q9 false false (hnatCast (high z).T ^ 4) :)) => Tropic.Step.cmp_z _ _ _ _ q108 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q9 _ _ 3 rfl) q111)
   have q114 := Tropic.Mag.strong _ _ q72 _ _ _ (@Tropic.spot_intro q9 q22 35 _ 155 rfl rfl) _ _ (Tropic.spot_intro q9 q22 18 q4 155 rfl rfl) q53 q113
   have q115 := Tropic.Mag.plus _ _ _ _ q106 _ (Tropic.Mag.plus _ _ _ _ q110 _ q114)
   have q116 := Tropic.spot_intro q9 q22 21 (Tropic.Step.cost q9 q13) 155 rfl rfl
   have q117 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q9 q72 _ _ (@Tropic.Mag.rootMark q9 q72))
   have q118 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q116 q117) 10
   have q119 := Tropic.Mag.plus _ _ _ _ q118 _ (@Tropic.Mag.times q9 q22 q72 _ (@Tropic.Mag.weak q9 q22 q72 q38 q13 _ (Tropic.spot_intro q9 q22 1 q13 155 rfl rfl) _ _ q116 (@Tropic.Step.cost_lb q9 q13) (Tropic.Step.cmp_z _ _ _ _ q46)
     (@Tropic.Mag.twoMark q9 q72)) 10)
   have q120 := Tropic.Mag.plus _ _ _ _ q119 _ (@Tropic.Mag.plus q9 q22 q72 _ (@Tropic.Mag.times q9 q22 q72 _ (@Tropic.Mag.strong q9 q22 q72 _ q10 _ (Tropic.spot_intro q9 q22 0 q10 155 rfl rfl) _ _ q107 q108 q12) 4) _
     (@Tropic.Mag.strong q9 q22 q72 _ q10 _ (Tropic.spot_intro q9 q22 0 q10 155 rfl rfl) q19 _ (Tropic.spot_intro q9 q22 16 q19 155 rfl rfl) q98 q12))
   have q124 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 _ _ (@Tropic.spot_intro q9 q22 11 _ 155 rfl rfl) q13 _ (Tropic.spot_intro q9 q22 1 q13 155 rfl rfl) q2 _
     (Tropic.spot_intro q9 q22 12 q2 155 rfl rfl) (@Tropic.Op.subRow q9 q2 q13)))
   have q126 := Tropic.spot_intro q9 q22 11 (Tropic.Op.sub q9 q2 q13) 155 rfl rfl
   have q127 := @Iff.mp _ (Tropic.Good q9 false false (Tropic.Op.sub q9 q2 q13)) (Tropic.Op.eqSub q9 q2 q13) (@And.left _ _ (@weather z qi1))
   have q133 := Tropic.spot_intro q9 q22 17 (q2 ^ 10 :) 155 rfl rfl
   have q134 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q22 27 (tix z) 155 rfl rfl) _ _ q133 _ _ (Tropic.spot_intro q9 q22 28 q3 155 rfl rfl) rfl
   have q135 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 _ _ (@Tropic.spot_intro q9 q22 29 _ 155 rfl rfl) q6 _ (Tropic.spot_intro q9 q22 19 q6 155 rfl rfl) q3 _
     (Tropic.spot_intro q9 q22 28 q3 155 rfl rfl) (@Tropic.Op.subRow q9 q3 q6))) _ (@Tropic.Lin.radd q9 q22 _ _ (@Tropic.spot_intro q9 q22 30 _ 155 rfl rfl) q21 _ (Tropic.spot_intro q9 q22 31 q21 155 rfl rfl) _ _
     (Tropic.spot_intro q9 q22 27 (tix z) 155 rfl rfl) (@Tropic.Op.subRow q9 _ q21))
   have q136 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q134 _ q135)
   have q139 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q116 q117) 20
   have q142 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 _ _ (@Tropic.spot_intro q9 q22 26 _ 155 rfl rfl) q19 _ (Tropic.spot_intro q9 q22 16 q19 155 rfl rfl) q4 _
     (Tropic.spot_intro q9 q22 18 q4 155 rfl rfl) (@Tropic.Op.subRow q9 q4 q19)))
   have q146 := fun (q141 : ¬Tropic.Cmp q9 q38 q19 q4) => have q143 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q22 18 q4 155 rfl rfl) q141 :); have q144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 155 18))) q143 (Tropic.Pack.spot (Nat.pow 155 26)) q91 :); (Tropic.Lin.finish q9 q22 true q19 true (Tropic.Pack.spot (Nat.pow 155 16)) (Tropic.spot_intro q9 q22 16 q19 155 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 26)) (Tropic.Pack.spot (Nat.pow 155 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 155 18))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 18))) (Tropic.Pack.spot (Nat.pow 155 26))))
                                                                            (Tropic.Lin.plus _ _ _ _ _ q142 _ q144) 0 (@Tropic.checked q9 q22 _ 155 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q9 _ q19) (@And.left _ _ (@Q_large _))) :)
   have q147 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q22 16 q19 155 rfl rfl) _ _ (Tropic.spot_intro q9 q22 18 q4 155 rfl rfl) (Classical.byContradiction q146) (Tropic.Step.cmp_z _ _ _ _ q98) (Tropic.Mag.twoMark q9 q72)
   have q151 := Tropic.spot_intro q9 q22 22 (Q 510000001) 155 rfl rfl
   have q152 := @Iff.mp _ (¬Tropic.Cmp q9 q13 (Q 510000001) q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Ej_trigger _)))
   have q153 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q22 0 q10 155 rfl rfl)
   have q154 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q22 23 _ 155 rfl rfl) (@Tropic.Mag.rightMark q9 q72 _ _ (@Tropic.Mag.rootMark q9 q72))
   have q155 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 510000001 rfl
   have q156 := @Iff.mp _ (¬Tropic.Cmp q9 q15 (Q 510000001) q10) (@Iff.refl _) (Q_gap q155)
   have q157 := Tropic.Mag.weak _ _ _ q38 _ _ q151 _ _ (@Tropic.spot_intro q9 q22 23 _ 155 rfl rfl) (Tropic.Step.cost_lb q9 (Q 510000001)) (Tropic.Step.cmp_z _ _ _ _ q156) (Tropic.Mag.twoMark q9 q72)
   have q158 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q72 _ q153) _ (Tropic.Mag.plus _ _ _ _ q154 _ q157)
   have q159 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q22 0 q10 155 rfl rfl) _ _ q151 q152 q12 _ q158 (@Tropic.checked q9 q22 _ 155 rfl rfl)
   have q160 := Tropic.spot_intro q9 q22 24 (Q 700000000) 155 rfl rfl
   have q161 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q9 q72 _ _ (@Tropic.Mag.rootMark q9 q72))
   have q162 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q22 25 _ 155 rfl rfl) q161
   have q163 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 700000000 rfl
   have q164 := @Iff.mp _ (¬Tropic.Cmp q9 (Q 510000001) (Q 700000000) q10) (@Iff.refl _) (Q_gap q163)
   have q165 := Tropic.Mag.weak _ _ _ q38 _ _ q160 _ _ (@Tropic.spot_intro q9 q22 25 _ 155 rfl rfl) (Tropic.Step.cost_lb q9 (Q 700000000)) (Tropic.Step.cmp_z _ _ _ _ q164) (Tropic.Mag.twoMark q9 q72)
   have q166 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q72 _ q153) _ (Tropic.Mag.plus _ _ _ _ q162 _ q165)
   have q167 := Tropic.checked q9 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 25))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 24))))))) 155 rfl rfl
   have q168 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q22 0 q10 155 rfl rfl) _ _ q160 q164 q12 _ q166 q167
   have q177 := And.right (@And.right _ _ (@And.right _ _ (@weather z qi1)))
   have q178 := @Iff.mp _ (Tropic.Good q9 false false (Tropic.Op.sub q9 (tix z) q21)) (Tropic.Op.eqSub q9 (tix z) q21) (And.right q177)
   have q179 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro q9 q22 30 _ 155 rfl rfl) (Tropic.Step.of_zero _ _ true q178)
   let q184 := Tropic.Step.zero q9
   have q186 := fun (q183 : ¬Tropic.Good q9 true false q4) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast (high z).n) 0) (¬Tropic.Good q9 true true q4) (Tropic.Op.ltNot q9 q184 q4) (@And.left _ _ (@Settings.on_n _)) (Tropic.Step.sign_cover _ _ q183)
   have q188 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 _ _ (@Tropic.spot_intro q9 q22 13 _ 155 rfl rfl) q18 _ (Tropic.spot_intro q9 q22 14 q18 155 rfl rfl) q5 _
     (Tropic.spot_intro q9 q22 15 q5 155 rfl rfl) (@Tropic.Op.subRow q9 q5 q18)))
   have q189 := Tropic.Lin.ofGood _ _ true q5 false _ _ (Tropic.spot_intro q9 q22 14 q18 155 rfl rfl) (Tropic.Step.pow_even q9 q17 q18 5 rfl)
   have q190 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 155 14)) q189 (Tropic.Pack.spot (Nat.pow 155 13)) (@Tropic.Lin.ofGood q9 q22 _ q5 _ _ _ (@Tropic.spot_intro q9 q22 13 _ 155 rfl rfl) (Tropic.Step.of_zero _ _ false q58))
   have q192 := fun (q187 : ¬Tropic.Good q9 true false q5) => Tropic.Lin.finish q9 q22 true q5 false (Tropic.Pack.spot (Nat.pow 155 15)) (Tropic.spot_intro q9 q22 15 q5 155 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 13)) (Tropic.Pack.spot (Nat.pow 155 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 15))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 14)) (Tropic.Pack.spot
     (Nat.pow 155 13)))) (Tropic.Lin.plus _ _ _ _ _ q188 _ q190) 0 (@Tropic.checked q9 q22 _ 155 rfl rfl) q187
   have q193 := Tropic.Step.prod_sign q9 q4 q5 q6 rfl false false (Classical.byContradiction q186) (Classical.byContradiction q192)
   have q202 := Tropic.checked q9 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 155 0)) 6) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 18)) (Tropic.Pack.spot (Nat.pow 155 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 155 19)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 12)) (Tropic.Pack.spot (Nat.pow 155 20))) 10) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 155 20)) 10) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 32)) (Tropic.Pack.spot
     (Nat.pow 155 33)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 155 33)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 31))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 155 34)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 35))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 35))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 21))) 10) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 21)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 155 1)))) 10)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 34)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 0)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 16))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 0)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 32)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 16)))) 2)
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 14))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 155 12)))) 10) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 31)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 19))))))))) 155 rfl rfl
   have q213 := fun (q211 : ¬Tropic.Good q9 true false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q9 true true q15) (Tropic.Op.ltNot q9 q184 q15) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q211)
   have q214 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q9 q22 4 q15 155 rfl rfl) (Classical.byContradiction q213)
   have q215 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 155 4)) q214 (Tropic.Pack.spot (Nat.pow 155 9)) (@Tropic.Lin.ofGood q9 q22 _ q16 _ _ _ (@Tropic.spot_intro q9 q22 9 _ 155 rfl rfl) (Tropic.Step.of_zero _ _ false q30))
   have q216 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ q126 (Tropic.Step.of_zero _ _ false q127)
   have q217 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 155 11)) q216 _ q215
   have q226 := Tropic.spot_intro q9 q22 9 (Tropic.Op.sub q9 q14 q15) 155 rfl rfl
   have q227 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ q226 (Tropic.Step.of_zero _ _ true q30)
   have q230 := @Iff.mp _ (Tropic.Good q9 true true q16) (Tropic.Op.leSub q9 q14 q13) (@And.left _ _ (@Ej_trigger _))
   have q231 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q9 q22 10 q16 155 rfl rfl) q230
   have q232 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 10))) q231 (Tropic.Pack.spot (Nat.pow 155 9)) q31
   have q236 := fun (q229 : ¬Tropic.Promo q9 true q15 q13) => have q233 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q22 1 q13 155 rfl rfl) q229 :); have q234 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q9 q22 _ q15 _ q49) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 1))) q233 :);
     (Tropic.Lin.finish q9 q22 true q15 true (Tropic.Pack.spot (Nat.pow 155 4)) (Tropic.spot_intro q9 q22 4 q15 155 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 155 10)) (Tropic.Pack.spot (Nat.pow 155 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 9)) (Tropic.Pack.spot
        (Nat.pow 155 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 3)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 10))) (Tropic.Pack.spot
        (Nat.pow 155 9)))) (Tropic.Lin.plus _ _ _ _ _ q234 _ q232) 0 (@Tropic.checked q9 q22 _ 155 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 q184 q15) (@And.left _ _ (@Q_large _))) :)
   have q237 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q236)
   have q243 := Tropic.checked q9 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 155 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 4)))))))) 155 rfl rfl
   have q245 := Tropic.spot_intro q9 q22 6 (Tropic.Step.cost q9 (Ej 50)) 155 rfl rfl
   have q246 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
   have q247 := @Iff.mp _ (¬Tropic.Cmp q9 q14 (Ej 50) q10) (@Iff.refl _) q246
   have q248 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q9 q22 5 (Ej 50) 155 rfl rfl) _ _ q245 (Tropic.Step.cost_lb q9 (Ej 50)) (Tropic.Step.cmp_z _ _ _ _ q247) q40
   have q249 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q22 _ _ _ (@Tropic.spot_intro q9 q22 6 _ 155 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ _ q24)) _ q248
   have q250 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q22 _ _ q153) _ q249
   have q251 := Tropic.checked q9 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 5))))))) 155 rfl rfl
   have q252 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q22 0 q10 155 rfl rfl) _ _ (Tropic.spot_intro q9 q22 5 (Ej 50) 155 rfl rfl) q247 q12 _ q250 q251
   have q253 := Tropic.spot_intro q9 q22 8 (Tropic.Step.cost q9 (Ej 55)) 155 rfl rfl
   have q254 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 50) 55 rfl)
   have q255 := @Iff.mp _ (¬Tropic.Cmp q9 (Ej 50) (Ej 55) q10) (@Iff.refl _) q254
   have q256 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q9 q22 7 (Ej 55) 155 rfl rfl) _ _ q253 (Tropic.Step.cost_lb q9 (Ej 55)) (Tropic.Step.cmp_z _ _ _ _ q255) q40
   have q257 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q22 _ _ _ (@Tropic.spot_intro q9 q22 8 _ 155 rfl rfl) (@Tropic.Mag.leftMark q9 _ _ q14 (Tropic.Mag.leftMark _ _ _ _ q24))) _ q256
   have q258 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q22 _ _ q153) _ q257
   have q259 := Tropic.checked q9 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 7))))))) 155 rfl rfl
   have q260 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q22 0 q10 155 rfl rfl) _ _ (Tropic.spot_intro q9 q22 7 (Ej 55) 155 rfl rfl) q255 q12 _ q258 q259
   have q262 := fun (q1 : ¬q3 ≤ q6) => have q174 := (fun (q172 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q3 q6)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q3 q6) (@Tropic.Step.sign_cover q9 _ q172)) :);
     have q175 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro q9 q22 29 _ 155 rfl rfl) (Classical.byContradiction q174) :); have q205 := (fun (q52 : ¬Tropic.Good q9 false false q2) => have q63 := (fun
     (q61 : Tropic.Good q9 true true q18) => have q62 := (Iff.mp (Tropic.Step.inv_good q9 q2 q17 rfl false false) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q9 q17 q18 9 rfl) (@Tropic.Step.sign_zero q9 q18
     (@Tropic.Step.pow_even q9 q17 q18 5 rfl) q61)) :); (q52 q62 :) :); have q65 := (fun (q54 : ¬Tropic.Cmp q9 q38 q18 q5) => have q56 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q22 15 q5 155 rfl rfl) q54 :);
     have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 15))) q56 (Tropic.Pack.spot (Nat.pow 155 13)) q59 :); (Tropic.Lin.finish q9 q22 true q18 true (Tropic.Pack.spot (Nat.pow 155 14))
     (Tropic.spot_intro q9 q22 14 q18 155 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 13)) (Tropic.Pack.spot (Nat.pow 155 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 155 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 15))) (Tropic.Pack.spot (Nat.pow 155 13)))) (Tropic.Lin.plus _ _ _ _ _ q55 _ q60) 0 (@Tropic.checked q9 q22 _ 155 rfl rfl) q63 :) :);
     have q68 := (fun (q66 : Tropic.Good q9 false false q18) => q52 (@Iff.mp _ _ (Tropic.Step.inv_good q9 q2 q17 rfl false false) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q9 q17 q18 9 rfl) q66)) :); have q69 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q65) q68 :); have q70 := (Tropic.Step.prod_nz q9 q4 q5 q6 rfl (Tropic.Step.cmp_z _ _ _ _ q53) q69 :); have q71 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q22 18 q4 155 rfl rfl) _ _
     (Tropic.spot_intro q9 q22 15 q5 155 rfl rfl) _ _ (Tropic.spot_intro q9 q22 19 q6 155 rfl rfl) rfl q70 :); have q73 := (Tropic.Mag.ofUnit _ _ q72 _ (Tropic.Mag.negUnit _ _ _ q71) :); have q74 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q9 q22 _ _ (@Tropic.Mag.ofUnit q9 q22 _ _ (@Tropic.Mag.ofOne q9 q22 _ (Tropic.spot_intro q9 q22 0 q10 155 rfl rfl))) 6) _ q73 :); have q75 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q9 q22 12 q2 155 rfl rfl) _ _
     (Tropic.spot_intro q9 q22 20 q17 155 rfl rfl) rfl q52 :); have q76 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q72 _ q75) 10 :); have q79 := (fun (q77 : Tropic.Good q9 false false q17) => q52 (@Iff.mp _ _
     (Tropic.Step.inv_good q9 q2 q17 rfl false false) q77) :); have q80 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q9 q22 20 q17 155 rfl rfl) _ _ (Tropic.spot_intro q9 q22 14 q18 155 rfl rfl) _ rfl q79 :);
     have q81 := (Tropic.Mag.ofUnit _ _ q72 _ (Tropic.Mag.negUnit _ _ _ q80) :); have q82 := (Tropic.Mag.plus _ _ _ _ q74 _ (Tropic.Mag.plus _ _ _ _ q76 _ q81) :); have q121 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q22 14 q18 155 rfl rfl) _ _ (Tropic.spot_intro q9 q22 15 q5 155 rfl rfl) (Classical.byContradiction q65) q68 (Tropic.Mag.twoMark q9 q72) :); have q122 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 q22 q72 _
     (@Tropic.Mag.weak q9 q22 q72 q38 q19 _ (Tropic.spot_intro q9 q22 16 q19 155 rfl rfl) q20 _ (Tropic.spot_intro q9 q22 32 q20 155 rfl rfl) q96 (Tropic.Step.cmp_z _ _ _ _ q98) (@Tropic.Mag.twoMark q9 q72)) 2) _ q121 :); have q130 := (fun
     (q123 : ¬Tropic.Cmp q9 q38 q2 q13) => have q125 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q22 1 q13 155 rfl rfl) q123 :); have q128 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 155 1)) q125
     (Tropic.Pack.spot (Nat.pow 155 11)) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q126 q127) :); (Tropic.Lin.finish q9 q22 false q2 false (Tropic.Pack.spot (Nat.pow 155 12)) (Tropic.spot_intro q9 q22 12 q2 155 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 11)) (Tropic.Pack.spot (Nat.pow 155 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 12))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 1))
     (Tropic.Pack.spot (Nat.pow 155 11)))) (Tropic.Lin.plus _ _ _ _ _ q124 _ q128) 0 (@Tropic.checked q9 q22 _ 155 rfl rfl) q52 :) :); have q131 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q22 12 q2 155 rfl rfl) _ _
     (Tropic.spot_intro q9 q22 1 q13 155 rfl rfl) (Classical.byContradiction q130) q52 (Tropic.Mag.twoMark q9 q72) :); have q138 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q22 q72 _ (@Tropic.Mag.ofUnit q9 q22 q72 _
     (@Tropic.Mag.ofOne q9 q22 _ (Tropic.spot_intro q9 q22 0 q10 155 rfl rfl))) _ (@Tropic.Mag.ofUnit q9 q22 q72 _ (@Tropic.Mag.ofPow q9 q22 q2 _ (Tropic.spot_intro q9 q22 12 q2 155 rfl rfl) _ _ q133 10 rfl q52))) _
     (@Tropic.Mag.plus q9 q22 q72 _ q73 _ (Tropic.Mag.plus _ _ _ _ q76 _ q81)) :); have q140 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 q22 q72 _ (@Tropic.Mag.weak q9 q22 q72 q38 q13 _
     (Tropic.spot_intro q9 q22 1 q13 155 rfl rfl) _ _ q116 (@Tropic.Step.cost_lb q9 q13) (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.twoMark q9 q72)) 20) _ q121 :); have q170 := (fun (q137 : (Tropic.Cmp q9 q38 q6 (q2 ^ 10) :)) =>
     have q148 := (Tropic.Mag.plus _ _ _ _ q147 _ (@Tropic.Mag.plus q9 q22 q72 _ (@Tropic.Mag.times q9 q22 q72 _ q131 20) _ (@Tropic.Mag.weak q9 q22 q72 q38 q6 _ (Tropic.spot_intro q9 q22 19 q6 155 rfl rfl) _ _ q133 q137 q70
     (Tropic.Mag.twoMark q9 q72))) :); have q149 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q139 _ q140) _ q148 :); have q150 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q22 0 q10 155 rfl rfl) _ _
     (Tropic.spot_intro q9 q22 16 q19 155 rfl rfl) q98 q12 _ (Tropic.Mag.plus _ _ _ _ q138 _ q149) (@Tropic.checked q9 q22 _ 155 rfl rfl) :); have q169 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q150 q159) q168 :);
     (Tropic.Mag.finish _ _ q169 :) :); have q171 := (Tropic.Lin.plus _ _ _ _ _ q136 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 17))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q133 q170) :); have q195 := (fun
     (q182 : Tropic.Good q9 true true q6) => Tropic.Step.prod_nz q9 q4 q5 q6 rfl (Tropic.Step.cmp_z _ _ _ _ q53) q69 (Tropic.Step.sign_zero _ _ q193 q182) :); have q197 := (fun (q132 : ¬Tropic.Cmp q9 q38 q6 q21) =>
     have q176 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q22 31 q21 155 rfl rfl) q132 :); have q180 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 31))) q176 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 155 30))) q179 :); have q181 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 155 29)) q175 _ q180 :); (Tropic.Lin.finish q9 q22 true q6 true (Tropic.Pack.spot (Nat.pow 155 19))
     (Tropic.spot_intro q9 q22 19 q6 155 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 27)) (Tropic.Pack.spot (Nat.pow 155 17))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 155 28)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 29)) (Tropic.Pack.spot (Nat.pow 155 19))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 155 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 30)) (Tropic.Pack.spot (Nat.pow 155 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 27)))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 155 17)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 29)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 30))))))
     (Tropic.Lin.plus _ _ _ _ _ q171 _ q181) 0 (@Tropic.checked q9 q22 _ 155 rfl rfl) q195 :) :); have q198 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q22 19 q6 155 rfl rfl) _ _ (Tropic.spot_intro q9 q22 31 q21 155 rfl rfl)
     (Classical.byContradiction q197) q70 (Tropic.Mag.twoMark q9 q72) :); have q199 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q131 10) _ q198 :); have q200 := (Tropic.Mag.plus _ _ _ _ q120 _
     (Tropic.Mag.plus _ _ _ _ q122 _ q199) :); have q201 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q82 _ q115) _ q200 :); have q203 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q22 0 q10 155 rfl rfl) _ _
     (Tropic.spot_intro q9 q22 16 q19 155 rfl rfl) q98 q12 _ q201 q202 :); have q204 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q203 q159) q168 :); (Tropic.Mag.finish _ _ q204 :) :); have q206 := (Iff.mpr
     (Tropic.Step.inv_good q9 q2 q17 rfl false false) (Classical.byContradiction q205) :); have q207 := (Iff.mp (Tropic.Step.inv_good q9 q2 q17 rfl true true) (Tropic.Step.of_zero q9 q17 true q206) :); have q208 := (fun
     (q51 : Tropic.Promo q9 true q16 q2) => Tropic.Step.promo_sign _ _ _ _ q51 q207 :); have q209 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q22 12 q2 155 rfl rfl) q208 :); have q210 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q16 _ q50) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 12))) q209 :); have q219 := (fun (q47 : ¬Tropic.Good q9 true false q16) => Tropic.Lin.finish q9 q22 true q16 false (Tropic.Pack.spot
     (Nat.pow 155 10)) (Tropic.spot_intro q9 q22 10 q16 155 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 11)) (Tropic.Pack.spot
     (Nat.pow 155 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 10)) (Tropic.Pack.spot (Nat.pow 155 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 155 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 9)) (Tropic.Pack.spot (Nat.pow 155 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 3)))))))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 11)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 4)) (Tropic.Pack.spot (Nat.pow 155 9)))))
     (Tropic.Lin.plus _ _ _ _ _ q210 _ q217) 0 (@Tropic.checked q9 q22 _ 155 rfl rfl) q47 :); have q220 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q219) (@Iff.mp _ _ (@Tropic.Op.leSub q9 q14 q13) (@And.left _ _
     (@Ej_trigger _))) :); have q222 := (fun (q44 : Tropic.Cmp q9 q38 q13 q16) => Tropic.Step.cmp_link _ _ _ _ q44 (Tropic.Step.cmp_z _ _ _ _ q46) q220 :); have q223 := (Tropic.Lin.ofSmall _ _ true _ false _ _
     (Tropic.spot_intro q9 q22 10 q16 155 rfl rfl) q222 :); have q224 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q43) (Tropic.Pack.spot (Nat.pow 155 10)) q223 :); have q239 := (fun (q42 : ¬Tropic.Cmp q9 q38 q13 q15) =>
     have q225 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q22 4 q15 155 rfl rfl) q42 :); have q228 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 4))) q225 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 155 9))) q227 :); (Tropic.Lin.finish q9 q22 true q13 true (Tropic.Pack.spot (Nat.pow 155 1)) (Tropic.spot_intro q9 q22 1 q13 155 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 155 10)) (Tropic.Pack.spot (Nat.pow 155 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 155 9)) (Tropic.Pack.spot (Nat.pow 155 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 3))))) (Tropic.Pack.spot (Nat.pow 155 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 155 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 155 9))))) (Tropic.Lin.plus _ _ _ _ _ q224 _ q228) 0 (@Tropic.checked q9 q22 _ 155 rfl rfl) q237 :) :); have q240 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q22 1 q13 155 rfl rfl) _ _
     (Tropic.spot_intro q9 q22 4 q15 155 rfl rfl) (Classical.byContradiction q239) (Tropic.Step.cmp_z _ _ _ _ q46) q40 :); have q241 := (Tropic.Mag.plus _ _ _ _ q240 _ (@Tropic.Mag.weak q9 q22 _ q38 q15 _
     (Tropic.spot_intro q9 q22 4 q15 155 rfl rfl) q14 _ (Tropic.spot_intro q9 q22 3 q14 155 rfl rfl) q35 (Tropic.Step.cmp_z _ _ _ _ q37) q40) :); have q242 := (Tropic.Mag.plus _ _ _ _ q26 _ (Tropic.Mag.plus _ _ _ _ q41 _ q241) :);
     have q244 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q22 0 q10 155 rfl rfl) _ _ (Tropic.spot_intro q9 q22 1 q13 155 rfl rfl) q46 q12 _ q242 q243 :); have q261 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q244 q252) q260 :); (Tropic.Mag.finish _ _ q261 :)
   exact Classical.byContradiction q262)

end Playhouse

end OAI.NumberTheory.EllipticRank.Casting
