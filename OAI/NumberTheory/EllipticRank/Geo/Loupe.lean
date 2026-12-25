-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Geo.Aperture

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

abbrev Axes (p : (fixed Stage)) := HFin (bands p)
abbrev Tests (p : (fixed Stage)) := HFin (tests p)
abbrev Notes (p : (fixed Stage)) := Fuels p ⟶ᵢ fixed ℤ

variable {p : (fixed Stage)}

def poseX (f : Steps p) : Points p ⟶ᵢ Axes p ⟶ᵢ fixed ℝ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) (fun ρ => Node (delta% (delta% ρ.1).2) → Fin (Stage.e (delta% (delta% ρ.1).2)).d → ℝ) (fun ρ => Step.posX
  (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step (delta% ρ.2)) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) (Arr (Points p) (Arr (Axes p) (fixed ℝ))) (by
                                                               (set_option backward.isDefEq.respectTransparency false in
                                                                have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q19 := (fun (q4 : Reidx q1)
                                                                  (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i))) (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                                  (Points p) _ (fun i => Node (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                  (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ p q2 q3 q4))) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                                  (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                  (bands._proof_1 p) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (bands p) _ (fun i => (Stage.e (q2 (q4.run i))).d)
                                                                  (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Type) (GermKit.U.standard Type) _ (Axes p) _ (fun i => Fin (Stage.e (q2 (q4.run i))).d) (@Transfer.Prog.models_empty q4.stage) q11 :);
                                                                  have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q12 (@Transfer.tr_std q4.stage Type ℝ) :);
                                                                  have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Arr
                                                                  (Axes p) (fixed ℝ)) _ (fun i => Fin (Stage.e (q2 (q4.run i))).d → ℝ) q7 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :);
                                                                  have q17 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q5 q8 q6 :); have q18 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2)
                                                                  (fun ρ => Node ρ.1.2 → Fin (Stage.e ρ.1.2).d → ℝ) (fun ρ => Step.posX ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p)
                                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) (Arr (Points p) (Arr (Axes p) (fixed ℝ))) (fun i => ⟨⟨PUnit.unit, q2
                                                                  (q4.run i)⟩, q5 i⟩) q17 q16 :); (Transfer.doneBase q4.stage _ q18 :) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                                                  (@Transfer.Prog.models_empty q1) q3 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q20 :); (Transfer.discharge _ _ _ _ _ q21 q19 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q22 :)
                                                                exact Transfer.doneClose _ _ q24))
def poseZ (f : Steps p) : Points p ⟶ᵢ Axes p ⟶ᵢ fixed ℝ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) (fun ρ => Node (delta% (delta% ρ.1).2) → Fin (Stage.e (delta% (delta% ρ.1).2)).d → ℝ) (fun ρ => Step.posZ
  (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step (delta% ρ.2)) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) (Arr (Points p) (Arr (Axes p) (fixed ℝ))) (by
                                                               (set_option backward.isDefEq.respectTransparency false in
                                                                have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q19 := (fun (q4 : Reidx q1)
                                                                  (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i))) (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                                  (Points p) _ (fun i => Node (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                  (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ p q2 q3 q4))) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                                  (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                  (bands._proof_1 p) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (bands p) _ (fun i => (Stage.e (q2 (q4.run i))).d)
                                                                  (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Type) (GermKit.U.standard Type) _ (Axes p) _ (fun i => Fin (Stage.e (q2 (q4.run i))).d) (@Transfer.Prog.models_empty q4.stage) q11 :);
                                                                  have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q12 (@Transfer.tr_std q4.stage Type ℝ) :);
                                                                  have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Arr
                                                                  (Axes p) (fixed ℝ)) _ (fun i => Fin (Stage.e (q2 (q4.run i))).d → ℝ) q7 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :);
                                                                  have q17 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q5 q8 q6 :); have q18 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2)
                                                                  (fun ρ => Node ρ.1.2 → Fin (Stage.e ρ.1.2).d → ℝ) (fun ρ => Step.posZ ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p)
                                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) (Arr (Points p) (Arr (Axes p) (fixed ℝ))) (fun i => ⟨⟨PUnit.unit, q2
                                                                  (q4.run i)⟩, q5 i⟩) q17 q16 :); (Transfer.doneBase q4.stage _ q18 :) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                                                  (@Transfer.Prog.models_empty q1) q3 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q20 :); (Transfer.discharge _ _ _ _ _ q21 q19 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q22 :)
                                                                exact Transfer.doneClose _ _ q24))
def poseY (p : (fixed Stage)) : Fuels p ⟶ᵢ Axes p ⟶ᵢ fixed ℝ := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Flash (delta% ρ.2) → Fin (Stage.e (delta% ρ.2)).d → ℝ) (fun ρ => posY) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p) (Arr (Fuels p) (Arr (Axes p) (fixed ℝ))) (by
                                                                    (set_option backward.isDefEq.respectTransparency false in
                                                                     have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                                       (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Fuels p) _ (fun i =>
                                                                       Flash (q2 i)) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ q4) :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (bands._proof_1 p) _ q4 :);
                                                                       have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (bands p) _ (fun i => (Stage.e (q2 i)).d) (@Transfer.Prog.models_empty q1) q6 :);
                                                                       have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Axes p) _
                                                                       (fun i => Fin (Stage.e (q2 i)).d) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                                       (fixed ℝ) _ (fun i => ℝ) q9 (@Transfer.tr_std q1 Type ℝ) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :);
                                                                       have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Arr (Axes p) (fixed ℝ)) _ (fun i => Fin (Stage.e (q2 i)).d → ℝ) q5 q11 :);
                                                                       have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q14 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Stage) (fun ρ => Flash ρ.2 → Fin
                                                                       (Stage.e ρ.2).d → ℝ) (fun ρ => posY) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (Arr (Fuels p) (Arr (Axes p) (fixed ℝ)))
                                                                       (fun i => ⟨PUnit.unit, q2 i⟩) q4 q13 :); (Transfer.doneBase q1 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q15 :)
                                                                     exact Transfer.doneClose _ _ q17))

def mouth (f : Steps p) : Window p := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) (fun ρ => Slot (delta% (delta% ρ.1).2) → Prop) (fun ρ => Seat (Step.input (delta% ρ.2))) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Stage) (fun ρ => Step (delta% ρ.2)) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2
                                             (q4.run i))) (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                             (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q7 :);
                                             have q10 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.1.2 → Prop) (fun ρ => Seat (Step.input ρ.2)) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2)
                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q8 q9 :); (Transfer.doneBase q4.stage _ q10 :) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                             (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q12 :); (Transfer.discharge _ _ _ _ _ q13 q11 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q14 :)
                                           exact Transfer.doneClose _ _ q16))
def endZ (f : Steps p) : Window p := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) (fun ρ => Slot (delta% (delta% ρ.1).2) → Prop) (fun ρ => Seat (Step.output (delta% ρ.2))) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Stage) (fun ρ => Step (delta% ρ.2)) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2
                                            (q4.run i))) (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                            (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q7 :);
                                            have q10 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.1.2 → Prop) (fun ρ => Seat (Step.output ρ.2)) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2)
                                            (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q8 q9 :); (Transfer.doneBase q4.stage _ q10 :) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                            (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q12 :); (Transfer.discharge _ _ _ _ _ q13 q11 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q14 :)
                                          exact Transfer.doneClose _ _ q16))

/-- Solo recipe with given phases on a subset of labels. -/
def note (f : Steps p) (s : Notes p) (u : IPred (Fuels p)) : Stories p :=
  Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) × (Flash (delta% (delta% ρ.1).2) → ℤ)) × (Flash (delta% (delta% (delta% ρ.1).1).2) → Prop)) (fun ρ => Recipe (delta% (delta% (delta% (delta% ρ.1).1).1).2))
    (fun ρ => Recipe.filter (Step.solo (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) × (Flash (delta% (delta% ρ.1).2) → ℤ)) (fun ρ =>
    Flash (delta% (delta% (delta% ρ.1).1).2) → Prop) (IPred (Fuels p)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) (fun ρ => Flash (delta% (delta% ρ.1).2) → ℤ) (Notes p) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Stage) (fun ρ => Step (delta% ρ.2)) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) s) u) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe
    (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q29 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i))) (q6 : Rep q4.stage f q5) =>
         have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Fuels p) _ (fun i => Flash (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ p q2 q3 q4))) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _
         (fun i => ℤ) q7 (@Transfer.tr_std q4.stage Type ℤ) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q28 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Flash (q2 (q4.run
         (q10.run i))) → ℤ) (q12 : Rep q10.stage s q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
         (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Flash ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Fuels p) _ (fun i => Flash (q2 (q4.run
         (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q15 (@Transfer.tr_std q10.stage Type Prop) :);
         have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q26 := (fun (q18 : Reidx q10.stage) (q19 : (i : ShelfModel.Sample) → Flash (q2 (q4.run (q10.run (q18.run i)))) → Prop) (q20 : Rep q18.stage u q19) =>
         have q21 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q10.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q18) :);
         have q22 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ (fun i => q5 (q10.run (q18.run i))) q21 (Rep.reidx (Rep.reidx q6 q10) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Flash ρ.1.2 → ℤ)
         (Notes p) _ s _ (fun i => q11 (q18.run i)) q22 (Rep.reidx q12 q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Flash ρ.1.1.2 → Prop) (IPred (Fuels p)) _ u _ q19 q23 q20 :); have q25 := (Transfer.Prog.fits _ (fun ρ =>
         Recipe ρ.1.1.1.2) (fun ρ => Recipe.filter (Step.solo ρ.1.1.2 ρ.1.2) ρ.2) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
         (fixed Stage) Transfer.Prog.empty p)) _ q24 (@Transfer.Prog.rep_readType _ _ _ _ _ q21) :); (Transfer.doneBase q18.stage _ q25 :) :); (Transfer.discharge _ _ (IPred (Fuels p)) _ _ q17 q26 :) :); (Transfer.discharge _ _
         (Notes p) _ _ q9 q28 :) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q30 :);
         (Transfer.discharge _ _ _ _ _ q31 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q32 :)
       exact Transfer.doneClose _ _ q34))

namespace Console
variable {V : C.Obj} (a : Console p V)
variable (f : Steps p)

/-- Input palette subobject. -/
abbrev X := a.view (mouth f)

/-- Output palette subobject. -/
abbrev Z := a.view (endZ f)

theorem note_sz (s u) :
    (a.run (note f s u) f).image (a.X f) ≤ a.Z f := by
  apply a.play_sends; (suffices q0 : ∀ {p : Stage} (f : Step p) (s : Flash p → ℤ) (u : Flash p → Prop), Gate (Stage.stock p) (Recipe.table (Recipe.filter (Step.solo f s) u) f) ∧ ∀ (j i : (Stage.stock p).slot)
                         (y : (Stage.stock p).Y), Recipe.table (Recipe.filter (Step.solo f s) u) f j i y ≠ 0 → Seat (Step.input f) i → Seat (Step.output f) j from (by
                          set_option backward.isDefEq.respectTransparency false in
                          let q7 := GermKit.U.standard Type
                          let q48 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                          let q49 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q48
                          have q59 := fun (q23 : ShelfModel.Stage) => have q57 := (fun (q24 : ShelfModel.Sample → Stage) (q25 : Rep q23 p q24) => have q54 := (fun (q26 : Reidx q23) (q27 : (i : ShelfModel.Sample) → Step (q24 (q26.run i)))
                            (q28 : Rep q26.stage f q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Fuels p) _ (fun i => Flash (q24 (q26.run i))) (@Transfer.Prog.models_empty q26.stage)
                            (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx q23 _ _ p q24 q25 q26))) :);
                            have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed ℤ) _ (fun i => ℤ) q29 (@Transfer.tr_std q26.stage Type ℤ) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :);
                            have q53 := (fun (q32 : Reidx q26.stage) (q33 : (i : ShelfModel.Sample) → Flash (q24 (q26.run (q32.run i))) → ℤ) (q34 : Rep q32.stage s q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                            (fixed Stage) _ p _ (fun i => q24 (q26.run (q32.run i))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx q25 q26) q32) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Flash ρ.2) _ _ q35 :);
                            have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Fuels p) _ (fun i => Flash (q24 (q26.run (q32.run i)))) (@Transfer.Prog.models_empty q32.stage) q36 :); have q38 := (Transfer.Prog.models_push _
                            (fun ρ => Type) q7 _ (fixed Prop) _ (fun i => Prop) q37 (@Transfer.tr_std q32.stage Type Prop) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :); have q51 := (fun
                            (q40 : Reidx q32.stage) (q41 : (i : ShelfModel.Sample) → Flash (q24 (q26.run (q32.run (q40.run i)))) → Prop) (q42 : Rep q40.stage u q41) => have q43 := (Rep.reidx (Rep.reidx (Rep.reidx q25 q26) q32) q40 :);
                            have q44 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q24 (q26.run (q32.run (q40.run i)))) (@Transfer.Prog.models_empty q40.stage) q43 :);
                            have q45 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ (fun i => q27 (q32.run (q40.run i))) q44 (Rep.reidx (Rep.reidx q28 q32) q40) :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
                            Flash ρ.1.2 → ℤ) (Notes p) _ s _ (fun i => q33 (q40.run i)) q45 (Rep.reidx q34 q40) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Flash ρ.1.1.2 → Prop) (IPred (Fuels p)) _ u _ q41 q46 q42 :);
                            have q50 := (Transfer.Prog.fits _ (fun ρ => Recipe ρ.1.1.1.2) (fun ρ => Recipe.filter (Step.solo ρ.1.1.2 ρ.1.2) ρ.2) _ q49 _ q47 (@Transfer.Prog.rep_readType _ _ _ _ _ q44) :);
                            (Transfer.doneBase q40.stage _ q50 :) :); (Transfer.discharge _ _ (IPred (Fuels p)) _ _ q39 q51 :) :); (Transfer.discharge _ _ (Notes p) _ _ q31 q53 :) :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
                            Stage) (fixed Stage) _ p _ q24 (@Transfer.Prog.models_empty q23) q25 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q55 :); (Transfer.discharge _ _ _ _ _ q56 q54 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 Type Stage) q57 :)
                          let q67 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q48
                          have q68 := @run._proof_1 p (note f s u) f
                          let q81 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q48
                          have q86 := fun (q70 : ShelfModel.Stage) => have q84 := (fun (q71 : ShelfModel.Sample → Stage) (q72 : Rep q70 p q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q71
                            (@Transfer.Prog.models_empty q70) q72 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q73 :); have q83 := (fun (q75 : Reidx q70) (q76 : (i : ShelfModel.Sample) → Step (q71 (q75.run i)))
                            (q77 : Rep q75.stage f q76) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q71 (q75.run i)) (@Transfer.Prog.models_empty q75.stage) (Rep.reidx q72 q75) :);
                            have q79 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q76 q78 q77 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q78 :); have q82 := (Transfer.Prog.fits _ (fun ρ =>
                            Slot ρ.1.2 → Prop) (fun ρ => Seat (Step.input ρ.2)) _ q81 _ q79 q80 :); (Transfer.doneBase q75.stage _ q82 :) :); (Transfer.discharge _ _ _ _ _ q74 q83 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 Type Stage) q84 :)
                          have q104 := fun (q89 : ShelfModel.Stage) => have q102 := (fun (q90 : ShelfModel.Sample → Stage) (q91 : Rep q89 p q90) => have q92 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q90
                            (@Transfer.Prog.models_empty q89) q91 :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q92 :); have q101 := (fun (q94 : Reidx q89) (q95 : (i : ShelfModel.Sample) → Step (q90 (q94.run i)))
                            (q96 : Rep q94.stage f q95) => have q97 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q90 (q94.run i)) (@Transfer.Prog.models_empty q94.stage) (Rep.reidx q91 q94) :);
                            have q98 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q95 q97 q96 :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q97 :); have q100 := (Transfer.Prog.fits _ (fun ρ =>
                            Slot ρ.1.2 → Prop) (fun ρ => Seat (Step.output ρ.2)) _ q81 _ q98 q99 :); (Transfer.doneBase q94.stage _ q100 :) :); (Transfer.discharge _ _ _ _ _ q93 q101 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q89 Type Stage) q102 :)
                          have q120 := fun (q1 : ShelfModel.Stage) => have q118 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q115 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i)))
                            (q6 : Rep q4.stage f q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Fuels p) _ (fun i => Flash (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ p q2 q3 q4))) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed ℤ) _ (fun i =>
                            ℤ) q8 (@Transfer.tr_std q4.stage Type ℤ) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q114 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Flash (q2 (q4.run
                            (q11.run i))) → ℤ) (q13 : Rep q11.stage s q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage)
                            (Rep.reidx (Rep.reidx q3 q4) q11) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Flash ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Fuels p) _ (fun i => Flash (q2
                            (q4.run (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed Prop) _ (fun i => Prop) q16 (@Transfer.tr_std q11.stage Type Prop) :);
                            have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q112 := (fun (q19 : Reidx q11.stage) (q20 : (i : ShelfModel.Sample) → Flash (q2 (q4.run (q11.run (q19.run i)))) → Prop)
                            (q21 : Rep q19.stage u q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx
                            (Rep.reidx (Rep.reidx q3 q4) q11) q19) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ (fun i => q5 (q11.run (q19.run i))) q22 (Rep.reidx (Rep.reidx q6 q11) q19) :);
                            have q61 := (Transfer.Prog.models_push _ (fun ρ => Flash ρ.1.2 → ℤ) (Notes p) _ s _ (fun i => q12 (q19.run i)) q60 (Rep.reidx q13 q19) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Flash ρ.1.1.2 → Prop)
                            (IPred (Fuels p)) _ u _ q20 q61 q21 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ q62 :); have q64 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Stage) (fun ρ =>
                            Recipe ρ.2) q49 q48 (note f s u) (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q19.run i)))⟩) (fun i => Recipe.filter (Step.solo (q5 (q11.run (q19.run i))) (q12 (q19.run i))) (q20 i)) q22 q63 :);
                            have q65 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2) (Steps p) _ f _ (fun i => q5 (q11.run (q19.run i))) q64 (Rep.reidx (Rep.reidx q6 q11) q19) :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _
                            (@run._proof_1 p (note f s u) f) _ q65 :); have q69 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q67 q48 (Transfer.Prog.read
                            ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2)
                            (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q49 q48 (note f s u)) f) q67 q68) (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q19.run i)))⟩) (fun i =>
                            Recipe.table (Recipe.filter (Step.solo (q5 (q11.run (q19.run i))) (q12 (q19.run i))) (q20 i)) (q5 (q11.run (q19.run i)))) q22 q66 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _
                            (Transfer.doneClose _ _ q86) _ q60 :); have q88 := (@Transfer.Prog.models_push q19.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Scope ρ.1.2) q81 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage)
                            (fun ρ => Gates ρ.2) q67 q48 (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) (Transfer.Prog.push
                            ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q49 q48 (note f s u)) f) q67 q68)) (mouth f) (fun i =>
                            ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q19.run i)))⟩, Recipe.table (Recipe.filter (Step.solo (q5 (q11.run (q19.run i))) (q12 (q19.run i))) (q20 i)) (q5 (q11.run (q19.run i)))⟩) (fun i => Seat (Step.input (q5 (q11.run
                            (q19.run i))))) q69 q87 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q104) _ q60 :); have q106 := (@Transfer.Prog.models_push q19.stage
                            ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) (fun ρ => Scope ρ.1.1.2) q81 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Scope ρ.1.2) q81 (Transfer.Prog.push
                            ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q67 q48 (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ =>
                            Recipe.table ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q49 q48
                            (note f s u)) f) q67 q68)) (mouth f)) (endZ f) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q19.run i)))⟩, Recipe.table (Recipe.filter (Step.solo (q5 (q11.run (q19.run i))) (q12 (q19.run i))) (q20 i)) (q5
                            (q11.run (q19.run i)))⟩, Seat (Step.input (q5 (q11.run (q19.run i))))⟩) (fun i => Seat (Step.output (q5 (q11.run (q19.run i))))) q88 q105 :); have q107 := (Transfer.Prog.tr_readProp _ (fun ρ => Gate
                            (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ ∀ (j i : (Stage.stock ρ.1.1.1.2).slot) (y : (Stage.stock ρ.1.1.1.2).Y), ρ.1.1.2 j i y ≠ 0 → ρ.1.2 i → ρ.2 j) _ _ q106 :); have q110 := (fun (q108 : ShelfModel.Sample) => @q0 (q2
                            (q4.run (q11.run (q19.run q108)))) (q5 (q11.run (q19.run q108))) (q12 (q19.run q108)) (q20 q108) :); (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q107 q110) :) :); (Transfer.discharge _ _ (IPred
                            (Fuels p)) _ _ q18 q112 :) :); (Transfer.discharge _ _ (Notes p) _ _ q10 q114 :) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                            have q117 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q116 :); (Transfer.discharge _ _ _ _ _ q117 q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q118 :)
                          exact Transfer.doneClose _ _ q120); clear p a f note_sz s u; intro p f s u)
  exact ⟨Recipe.gate .., fun _ _ _ e _ => (f.solo_edge _ _ e).1.2⟩

/-- Run this solo recipe as an X-to-Z map. -/
def shift (s : Notes p) (u : IPred (Fuels p)) : (a.X f).obj ⟶ₕ (a.Z f).obj :=
  Hom.subMap _ _ _ (a.note_sz f s u)

@[simp] theorem shift_inc (s u) (x : (a.X f).obj.El ⊤) :
    (a.Z f).inc (a.shift f s u x) = a.run (note f s u) f ((a.X f).inc x) :=
  Hom.inc_subMap _ _ _ (a.note_sz f s u) x

variable [track : Track p G]
open scoped Track SAM.Clock

set_option maxHeartbeats 4000000 in
/-- SAM rig support requirement via missing-gate law. -/
theorem momentum (s : Notes p) (u : IPred (Fuels p)) (l r : IPred (Points p))
    (h : ∀ x, x ∈ l → ∀ y, y ∈ u → ∀ z,
      (∀ i, |poseX f x i - (poseZ f z i + poseY p y i)| ≤ ((meter p G).M : ℝˢ)⁻¹) → z ∈ r) :
    (a.shift f s u).image (a.zoom (mouth f) l) ≤ a.zoom (endZ f) r := by
  have e : (a.run (note f s u) f).image (a.view (aperture (mouth f) l)) ≤
      a.view (aperture (endZ f) r) := by
    have t := Track.tolerance (p:=p) (G:=G)
    apply a.play_missing
    (suffices q0 : ∀ {x15 : Stage}, ∀ (x16 : Node x15 → Prop), ∀ (x17 : Flash x15 → Prop), ∀ (x18 : Step x15), ∀ (capture : ℕ), ∀ (x20 : Node x15 → Prop), (∀ (x : Node x15), (x16 x) → ∀ (y : Flash x15), (x17 y) → ∀ (z : Node x15), (∀ (i : Fin
       (Stage.e x15).d), @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Step.posX x18 x i - (Step.posZ x18 z i + posY y i)))
       ((Nat.cast capture)⁻¹)) → x20 z) → (Stage.e x15).s ^ 2 ≤ (Nat.cast capture)⁻¹ → ∀ (s : Flash x15 → ℤ), Gate (Stage.stock x15) (Recipe.table (Recipe.filter (Step.solo x18 s) x17) x18) ∧ Missing (Stage.e x15) (Stage.stock x15) (onGate
       (fun i => ¬focus (Seat (Step.output x18)) x20 i) (Recipe.table (Recipe.filter (Step.solo x18 s) x17) x18) (focus (Seat (Step.input x18)) x16)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Stage
        let q5 := GermKit.U.standard Type
        let q6 := Points p
        let q10 := fixed Prop
        let q79 := fixed ℝ
        let q80 := Arr (Axes p) q79
        let q115 := Arr q6 q80
        let q117 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p
        have q124 := fun (q99 : ShelfModel.Stage) => have q122 := (fun (q100 : ShelfModel.Sample → Stage) (q101 : Rep q99 p q100) => have q119 := (fun (q102 : Reidx q99) (q103 : (i : ShelfModel.Sample) → Step (q100 (q102.run i)))
          (q104 : Rep q102.stage f q103) => have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q6 _ (fun i => Node (q100 (q102.run i))) (@Transfer.Prog.models_empty q102.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q102.stage) (@Rep.reidx q99 q4 _ p q100 q101 q102))) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q100
          (q102.run i)) (@Transfer.Prog.models_empty q102.stage) (Rep.reidx q101 q102) :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (bands._proof_1 p) _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (bands p) _ (fun i => (Stage.e (q100 (q102.run i))).d) (@Transfer.Prog.models_empty q102.stage) q107 :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q108 :); have q110 := (Transfer.Prog.models_push _
          (fun ρ => Type) q5 _ (Axes p) _ (fun i => Fin (Stage.e (q100 (q102.run i))).d) (@Transfer.Prog.models_empty q102.stage) q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q79 _ (fun i => ℝ) q110
          (@Transfer.tr_std q102.stage Type ℝ) :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q80 _ (fun i => Fin (Stage.e (q100
          (q102.run i))).d → ℝ) q105 q112 :); have q114 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q113 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q103 q106 q104 :);
          have q118 := (@Transfer.Prog.fits q102.stage ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Node ρ.1.2 → Fin (Stage.e ρ.1.2).d → ℝ) (fun ρ => Step.posX ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2)
          (Steps p) q117 f) q115 (fun i => ⟨⟨PUnit.unit, q100 (q102.run i)⟩, q103 i⟩) q116 q114 :); (Transfer.doneBase q102.stage _ q118 :) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q100
          (@Transfer.Prog.models_empty q99) q101 :); have q121 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q120 :); (Transfer.discharge _ _ _ _ _ q121 q119 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q99 Type Stage) q122 :)
        have q159 := fun (q138 : ShelfModel.Stage) => have q157 := (fun (q139 : ShelfModel.Sample → Stage) (q140 : Rep q138 p q139) => have q141 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q139
          (@Transfer.Prog.models_empty q138) q140 :); have q142 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q141 :); have q156 := (fun (q143 : Reidx q138) (q144 : (i : ShelfModel.Sample) → Step (q139 (q143.run i)))
          (q145 : Rep q143.stage f q144) => have q146 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q139 (q143.run i)) (@Transfer.Prog.models_empty q143.stage) (Rep.reidx q140 q143) :);
          have q147 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q144 q146 q145 :); have q148 := (Transfer.Prog.rep_readType _ (fun ρ => Node ρ.2) _ _ q146 :); have q149 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q5 _ q6 _ (fun i => Node (q139 (q143.run i))) (@Transfer.Prog.models_empty q143.stage) q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Axes p) _ (fun i => Fin (Stage.e (q139 (q143.run i))).d)
          (@Transfer.Prog.models_empty q143.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q143.stage) (@Transfer.Prog.rep_read _ _ _ _ q117 _
          (bands._proof_1 p) _ q146))) :); have q151 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q79 _ (fun i => ℝ) q150 (@Transfer.tr_std q143.stage Type ℝ) :); have q152 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q151 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q80 _ (fun i => Fin (Stage.e (q139 (q143.run i))).d → ℝ) q149 q152 :); have q154 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q153 :); have q155 := (@Transfer.Prog.fits q143.stage ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Node ρ.1.2 → Fin (Stage.e ρ.1.2).d → ℝ) (fun ρ => Step.posZ ρ.2) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) q117 f) q115 (fun i => ⟨⟨PUnit.unit, q139 (q143.run i)⟩, q144 i⟩) q147 q154 :); (Transfer.doneBase q143.stage _ q155 :) :); (Transfer.discharge _ _ _ _ _ q142 q156 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q138 Type Stage) q157 :)
        have q182 := fun (q168 : ShelfModel.Stage) => have q180 := (fun (q169 : ShelfModel.Sample → Stage) (q170 : Rep q168 p q169) => have q171 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q169
          (@Transfer.Prog.models_empty q168) q170 :); have q172 := (Transfer.Prog.rep_readType _ (fun ρ => Flash ρ.2) _ _ q171 :); have q173 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Fuels p) _ (fun i => Flash (q169 i))
          (@Transfer.Prog.models_empty q168) q172 :); have q174 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Axes p) _ (fun i => Fin (Stage.e (q169 i)).d) (@Transfer.Prog.models_empty q168) (@Transfer.Prog.rep_readType q168 _ _ _ _
          (@Transfer.Prog.models_push q168 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q168) (@Transfer.Prog.rep_read q168 _ _ _ q117 _ (bands._proof_1 p) _ q171))) :); have q175 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q5 _ q79 _ (fun i => ℝ) q174 (@Transfer.tr_std q168 Type ℝ) :); have q176 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q175 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q80 _ (fun i =>
          Fin (Stage.e (q169 i)).d → ℝ) q173 q176 :); have q178 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q177 :); have q179 := (@Transfer.Prog.fits q168 ((_ : PUnit.{1}) × Stage) (fun ρ => Flash ρ.2 → Fin
          (Stage.e ρ.2).d → ℝ) (fun ρ => posY) q117 (Arr (Fuels p) q80) (fun i => ⟨PUnit.unit, q169 i⟩) q171 q178 :); (Transfer.doneBase q168 _ q179 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q168 Type Stage) q180 :)
        let q199 : (Hy ℝ) := hnatCast (SAM.Clock.M (meter p G))
        have q200 := @hnatCast._proof_1 ℝ Real.instNatCast (SAM.Clock.M (meter p G))
        have q232 := fun (q225 : ShelfModel.Stage) => have q230 := (fun (q226 : ShelfModel.Sample → Stage) (q227 : Rep q225 p q226) => have q228 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q226
          (@Transfer.Prog.models_empty q225) q227 :); have q229 := (Transfer.Prog.fits _ (fun ρ => ℝ) ((fun ρ => (Stage.e ρ.2).s ^ 2 : ((_ : PUnit.{1}) × Stage → ℝ)) :) _ q79 _ q228 (@Transfer.tr_std q225 Type ℝ) :);
          (Transfer.doneBase q225 _ q229 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q225 Type Stage) q230 :)
        have q234 := Transfer.doneClose _ _ q232
        let q236 := SAM.Clock.M (G := G) (Track.dial p)
        have q237 := @instInvHy._proof_1 ℝ Real.instInv (hnatCast q236)
        let q281 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q117
        have q289 := fun (q254 : ShelfModel.Stage) => have q287 := (fun (q255 : ShelfModel.Sample → Stage) (q256 : Rep q254 p q255) => have q257 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q255
          (@Transfer.Prog.models_empty q254) q256 :); have q258 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q257 :); have q286 := (fun (q259 : Reidx q254) (q260 : (i : ShelfModel.Sample) → Step (q255 (q259.run i)))
          (q261 : Rep q259.stage f q260) => have q262 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q255 (q259.run i)) (@Transfer.Prog.models_empty q259.stage) (Rep.reidx q256 q259) :);
          have q263 := (Transfer.Prog.rep_readType _ (fun ρ => Flash ρ.2) _ _ q262 :); have q264 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Fuels p) _ (fun i => Flash (q255 (q259.run i)))
          (@Transfer.Prog.models_empty q259.stage) q263 :); have q265 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed ℤ) _ (fun i => ℤ) q264 (@Transfer.tr_std q259.stage Type ℤ) :); have q266 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q265 :); have q285 := (fun (q267 : Reidx q259.stage) (q268 : (i : ShelfModel.Sample) → Flash (q255 (q259.run (q267.run i))) → ℤ) (q269 : Rep q267.stage s q268) =>
          have q270 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Fuels p) _ (fun i => Flash (q255 (q259.run (q267.run i)))) (@Transfer.Prog.models_empty q267.stage) (@Transfer.Prog.rep_readType _ _ _ q117 _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q267.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx q256 q259) q267))) :); have q271 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q10 _
          (fun i => Prop) q270 (@Transfer.tr_std q267.stage Type Prop) :); have q272 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q271 :); have q283 := (fun (q273 : Reidx q267.stage) (q274 : (i : ShelfModel.Sample) → Flash
          (q255 (q259.run (q267.run (q273.run i)))) → Prop) (q275 : Rep q273.stage u q274) => have q276 := (Rep.reidx (Rep.reidx (Rep.reidx q256 q259) q267) q273 :); have q277 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _
          (fun i => q255 (q259.run (q267.run (q273.run i)))) (@Transfer.Prog.models_empty q273.stage) q276 :); have q278 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ (fun i => q260 (q267.run (q273.run i))) q277
          (Rep.reidx (Rep.reidx q261 q267) q273) :); have q279 := (Transfer.Prog.models_push _ (fun ρ => Flash ρ.1.2 → ℤ) (Notes p) _ s _ (fun i => q268 (q273.run i)) q278 (@Rep.reidx _ _ _ s q268 q269 q273) :);
          have q280 := (Transfer.Prog.models_push _ (fun ρ => Flash ρ.1.1.2 → Prop) (IPred (Fuels p)) _ u _ q274 q279 q275 :); have q282 := (Transfer.Prog.fits _ (fun ρ => Recipe ρ.1.1.1.2) (fun ρ => Recipe.filter
          (Step.solo ρ.1.1.2 ρ.1.2) ρ.2) _ q281 _ q280 (@Transfer.Prog.rep_readType _ _ _ q117 _ q277) :); (Transfer.doneBase q273.stage _ q282 :) :); (Transfer.discharge _ _ (IPred (Fuels p)) _ _ q272 q283 :) :); (Transfer.discharge _ _
          (Notes p) _ _ q266 q285 :) :); (Transfer.discharge _ _ _ _ _ q258 q286 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q254 Type Stage) q287 :)
        let q299 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q117
        have q300 := @run._proof_1 p (note f s u) f
        let q313 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q117
        have q318 := fun (q302 : ShelfModel.Stage) => have q316 := (fun (q303 : ShelfModel.Sample → Stage) (q304 : Rep q302 p q303) => have q305 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q303
          (@Transfer.Prog.models_empty q302) q304 :); have q306 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q305 :); have q315 := (fun (q307 : Reidx q302) (q308 : (i : ShelfModel.Sample) → Step (q303 (q307.run i)))
          (q309 : Rep q307.stage f q308) => have q310 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q303 (q307.run i)) (@Transfer.Prog.models_empty q307.stage) (Rep.reidx q304 q307) :);
          have q311 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q308 q310 q309 :); have q312 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q310 :); have q314 := (Transfer.Prog.fits _ (fun ρ =>
          Slot ρ.1.2 → Prop) (fun ρ => Seat (Step.output ρ.2)) _ q313 _ q311 q312 :); (Transfer.doneBase q307.stage _ q314 :) :); (Transfer.discharge _ _ _ _ _ q306 q315 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q302 Type Stage) q316 :)
        have q339 := fun (q324 : ShelfModel.Stage) => have q337 := (fun (q325 : ShelfModel.Sample → Stage) (q326 : Rep q324 p q325) => have q327 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q325
          (@Transfer.Prog.models_empty q324) q326 :); have q328 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q327 :); have q336 := (fun (q329 : Reidx q324) (q330 : (i : ShelfModel.Sample) → Step (q325 (q329.run i)))
          (q331 : Rep q329.stage f q330) => have q332 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q325 (q329.run i)) (@Transfer.Prog.models_empty q329.stage) (Rep.reidx q326 q329) :);
          have q333 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q330 q332 q331 :); have q334 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q332 :); have q335 := (Transfer.Prog.fits _ (fun ρ =>
          Slot ρ.1.2 → Prop) (fun ρ => Seat (Step.input ρ.2)) _ q313 _ q333 q334 :); (Transfer.doneBase q329.stage _ q335 :) :); (Transfer.discharge _ _ _ _ _ q328 q336 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q324 Type Stage) q337 :)
        have q363 := fun (q1 : ShelfModel.Stage) => have q361 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Node ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q6 _ (fun i => Node (q2 i)) (@Transfer.Prog.models_empty q1) q8 :);
          have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q10 _ (fun i => Prop) q9 (@Transfer.tr_std q1 Type Prop) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q360 := (fun
          (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Node (q2 (q13.run i)) → Prop) (q15 : Rep q13.stage l q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Fuels p) _ (fun i => Flash (q2 (q13.run i)))
          (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 q4 _ p q2 q3 q13))) :);
          have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q10 _ (fun i => Prop) q16 (@Transfer.tr_std q13.stage Type Prop) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q358 := (fun
          (q19 : Reidx q13.stage) (q20 : (i : ShelfModel.Sample) → Flash (q2 (q13.run (q19.run i))) → Prop) (q21 : Rep q19.stage u q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q13.run
          (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q13) q19) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q22 :); have q357 := (fun (q24 : Reidx q19.stage)
          (q25 : (i : ShelfModel.Sample) → Step (q2 (q13.run (q19.run (q24.run i))))) (q26 : Rep q24.stage f q25) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q6 _ (fun i => Node (q2 (q13.run (q19.run (q24.run i)))))
          (@Transfer.Prog.models_empty q24.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx
          (Rep.reidx q3 q13) q19) q24))) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q10 _ (fun i => Prop) q29 (@Transfer.tr_std q24.stage Type Prop) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q30 :); have q355 := (fun (q27 : ShelfModel.Sample → ℕ) (q28 : Rep q24.stage (SAM.Clock.M (meter p G)) q27) => have q354 := (fun (q32 : Reidx q24.stage) (q33 : (i : ShelfModel.Sample) → Node (q2 (q13.run (q19.run
          (q24.run (q32.run i))))) → Prop) (q34 : Rep q32.stage r q33) => have q35 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q19) q24) q32 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2
          (q13.run (q19.run (q24.run (q32.run i))))) (@Transfer.Prog.models_empty q32.stage) q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Node ρ.2) _ _ q36 :); have q221 := (fun (q38 : NSA.Obj.El q6) (q39 : Reidx q32.stage)
          (q40 : (i : ShelfModel.Sample) → Node (q2 (q13.run (q19.run (q24.run (q32.run (q39.run i))))))) (q41 : Rep q39.stage q38 q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q6 _ (fun i => Node (q2 (q13.run
          (q19.run (q24.run (q32.run (q39.run i))))))) (@Transfer.Prog.models_empty q39.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q39.stage)
          (@Rep.reidx _ q4 _ p _ q35 q39))) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q10 _ (fun i => Prop) q42 (@Transfer.tr_std q39.stage Type Prop) :); have q44 := (Rep.reidx (@Rep.reidx _ _ _ l _
          (@Rep.reidx _ _ _ l _ (@Rep.reidx _ _ _ l q14 q15 q19) q24) q32) q39 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q6 q10) _ l _ (fun i => q14 (q19.run (q24.run (q32.run (q39.run i))))) q43 q44 :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q6 _ q38 _ q40 q45 q41 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 q10 l q38) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
          Prop) q10 _ (ieval l q38) _ (fun i => q14 (q19.run (q24.run (q32.run (q39.run i)))) (q40 i)) (@Transfer.Prog.models_empty q39.stage) q47 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q48 :); have q219 := (fun
          (q50 : NSA.Obj.El (Fuels p)) (q51 : Reidx q39.stage) (q52 : (i : ShelfModel.Sample) → Flash (q2 (q13.run (q19.run (q24.run (q32.run (q39.run (q51.run i)))))))) (q53 : Rep q51.stage q50 q52) =>
          have q54 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q13.run (q19.run (q24.run (q32.run (q39.run (q51.run i))))))) (@Transfer.Prog.models_empty q51.stage) (@Rep.reidx _ q4 _ p _
          (@Rep.reidx _ q4 _ p _ q35 q39) q51) :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Flash ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Fuels p) _ (fun i => Flash (q2 (q13.run (q19.run
          (q24.run (q32.run (q39.run (q51.run i)))))))) (@Transfer.Prog.models_empty q51.stage) q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q10 _ (fun i => Prop) q56 (@Transfer.tr_std q51.stage Type Prop) :);
          have q58 := (Rep.reidx (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u q20 q21 q24) q32) q39) q51 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (Fuels p) q10) _ u _ (fun i => q20 (q24.run
          (q32.run (q39.run (q51.run i))))) q57 q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Fuels p) _ q50 _ q52 q59 q53 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1
          (Fuels p) q10 u q50) _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Prop) q10 _ (ieval u q50) _ (fun i => q20 (q24.run (q32.run (q39.run (q51.run i)))) (q52 i)) (@Transfer.Prog.models_empty q51.stage) q61 :);
          have q63 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q62 :); have q201 := (Rep.reidx (Rep.reidx (Rep.reidx q28 q32) q39) q51 :); have q217 := (fun (q64 : NSA.Obj.El q6) (q65 : Reidx q51.stage)
          (q66 : (i : ShelfModel.Sample) → Node (q2 (q13.run (q19.run (q24.run (q32.run (q39.run (q51.run (q65.run i))))))))) (q67 : Rep q65.stage q64 q66) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2
          (q13.run (q19.run (q24.run (q32.run (q39.run (q51.run (q65.run i)))))))) (@Transfer.Prog.models_empty q65.stage) (@Rep.reidx _ q4 _ p _ (@Rep.reidx _ q4 _ p _ (@Rep.reidx _ q4 _ p _ q35 q39) q51) q65) :);
          have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (bands._proof_1 p) _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (bands p) _ (fun i => (Stage.e (q2 (q13.run (q19.run (q24.run (q32.run (q39.run (q51.run
          (q65.run i))))))))).d) (@Transfer.Prog.models_empty q65.stage) q69 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q70 :); have q125 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _
          (@Rep.reidx _ _ _ f q25 q26 q32) q39) q51) q65 :); have q207 : (∀ (q72 : NSA.Obj.El (Axes p)) (q73 : Reidx q65.stage) (q74 : (i : ShelfModel.Sample) → Fin (Stage.e (q2 (q13.run (q19.run (q24.run (q32.run (q39.run (q51.run (q65.run
                                                               (q73.run i)))))))))).d), Rep q73.stage (α := fun (i : ShelfModel.Sample) => Fin (Stage.e (q2 (q13.run (q19.run (q24.run (q32.run (q39.run (q51.run (q65.run
                                                               (q73.run i)))))))))).d) q72 q74 → Transfer.Tr q73.stage (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun
                                                               (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) q79
                                                               (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) q79 Transfer.Prog.empty |ieval (ieval (poseX f) q38) q72 - (ieval (ieval (poseZ f) q64) q72 + ieval (ieval
                                                               (poseY p) q50) q72)|) q199⁻¹)) fun (i : ShelfModel.Sample) => LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk
                                                               (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |Step.posX (q25 (q32.run (q39.run (q51.run (q65.run (q73.run i)))))) (q40 (q51.run (q65.run
                                                               (q73.run i)))) (q74 i) - (Step.posZ (q25 (q32.run (q39.run (q51.run (q65.run (q73.run i)))))) (q66 (q73.run i)) (q74 i) + posY (q52 (q65.run (q73.run i))) (q74 i))|) (Nat.cast
                                                               (q27 (q32.run (q39.run (q51.run (q65.run (q73.run i)))))))⁻¹)) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk
                                                               (β := fun (ρ : Unit) => ℝ) () |Step.posX (q25 (q32.run (q39.run (q51.run (q65.run (q73.run i)))))) (q40 (q51.run (q65.run (q73.run i)))) (q74 i) - (Step.posZ (q25 (q32.run
                                                               (q39.run (q51.run (q65.run (q73.run i)))))) (q66 (q73.run i)) (q74 i) + posY (q52 (q65.run (q73.run i))) (q74 i))|) (Nat.cast (q27 (q32.run (q39.run (q51.run (q65.run
                                                               (q73.run i)))))))⁻¹) : ℝ)) := (fun (q72 : NSA.Obj.El (Axes p)) (q73 : Reidx q65.stage) (q74 : (i : ShelfModel.Sample) → Fin (Stage.e (q2 (q13.run (q19.run (q24.run (q32.run
          (q39.run (q51.run (q65.run (q73.run i)))))))))).d) (q75 : Rep q73.stage q72 q74) => let q81 := (ieval (ieval (poseX f) q38) q72 :); let q82 := (ieval (ieval (poseZ f) q64) q72 :); let q83 := (ieval (ieval (poseY p) q50) q72 :);
          let q84 := (q82 + q83 :); let q85 := (q81 - q84 :); have q90 := (fun (q76 : ShelfModel.Stage) => have q88 := (fun (q77 : ShelfModel.Sample → ℝ) (q78 : Rep q76 q85 q77) => have q86 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q79 _ q85 _ q77 (@Transfer.Prog.models_empty q76) q78 :); have q87 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q79 _ q86 (@Transfer.tr_std q76 Type ℝ) :); (Transfer.doneBase q76 _ q87 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76 Type ℝ) q88 :) :); have q91 := (@ieval._proof_1 (Axes p) q79 (ieval (poseX f) q38) q72 :); have q92 := (Rep.reidx (@Rep.reidx _ q4 _ p _ (@Rep.reidx _ q4 _ p _
          (@Rep.reidx _ q4 _ p _ q35 q39) q51) q65) q73 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q13.run (q19.run (q24.run (q32.run (q39.run (q51.run (q65.run (q73.run i)))))))))
          (@Transfer.Prog.models_empty q73.stage) q92 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (bands._proof_1 p) _ q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (bands p) _ (fun i => (Stage.e (q2
          (q13.run (q19.run (q24.run (q32.run (q39.run (q51.run (q65.run (q73.run i)))))))))).d) (@Transfer.Prog.models_empty q73.stage) q94 :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q95 :);
          have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Axes p) _ (fun i => Fin (Stage.e (q2 (q13.run (q19.run (q24.run (q32.run (q39.run (q51.run (q65.run (q73.run i)))))))))).d)
          (@Transfer.Prog.models_empty q73.stage) q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q79 _ (fun i => ℝ) q97 (@Transfer.tr_std q73.stage Type ℝ) :); have q126 := (Transfer.Prog.models_push _ (fun ρ =>
          Step ρ.2) (Steps p) _ f _ (fun i => q25 (q32.run (q39.run (q51.run (q65.run (q73.run i)))))) q93 (Rep.reidx q125 q73) :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q124) _ q126 :);
          have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q6 _ (fun i => Node (q2 (q13.run (q19.run (q24.run (q32.run (q39.run (q51.run (q65.run (q73.run i)))))))))) (@Transfer.Prog.models_empty q73.stage)
          (@Transfer.Prog.rep_readType _ _ _ q117 _ q93) :); have q129 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q98 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q80 _ (fun i => Fin (Stage.e (q2
          (q13.run (q19.run (q24.run (q32.run (q39.run (q51.run (q65.run (q73.run i)))))))))).d → ℝ) q128 q129 :); have q131 := (@Transfer.Prog.models_push q73.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q115
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty q6) q80) (poseX f) (fun i => ⟨⟨PUnit.unit, Node (q2 (q13.run (q19.run (q24.run (q32.run (q39.run
          (q51.run (q65.run (q73.run i)))))))))⟩, Fin (Stage.e (q2 (q13.run (q19.run (q24.run (q32.run (q39.run (q51.run (q65.run (q73.run i)))))))))).d → ℝ⟩) (fun i => Step.posX (q25 (q32.run (q39.run (q51.run (q65.run
          (q73.run i))))))) q130 q127 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q6 _ q38 _ (fun i => q40 (q51.run (q65.run (q73.run i)))) q131 (@Rep.reidx _ q6 _ q38 _ (@Rep.reidx _ q6 _ q38 _
          (@Rep.reidx _ q6 _ q38 q40 q41 q51) q65) q73) :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 q80 (poseX f) q38) _ q132 :); have q134 := (@Transfer.Prog.models_push q73.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q80 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty (Axes p)) q79) (ieval
          (poseX f) q38) (fun i => ⟨⟨PUnit.unit, Fin (Stage.e (q2 (q13.run (q19.run (q24.run (q32.run (q39.run (q51.run (q65.run (q73.run i)))))))))).d⟩, ℝ⟩) (fun i => Step.posX (q25 (q32.run (q39.run (q51.run (q65.run (q73.run i)))))) (q40
          (q51.run (q65.run (q73.run i))))) q98 q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Axes p) _ q72 _ q74 q134 q75 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q79 _ q81 _ (fun i => Step.posX
          (q25 (q32.run (q39.run (q51.run (q65.run (q73.run i)))))) (q40 (q51.run (q65.run (q73.run i)))) (q74 i)) (@Transfer.Prog.models_empty q73.stage) (Transfer.Prog.rep_read _ _ _ _ _ q91 _ q135) :); have q137 := (@ieval._proof_1
          (Axes p) q79 (ieval (poseZ f) q64) q72 :); have q160 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q159) _ q126 :); have q161 := (@Transfer.Prog.models_push q73.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          ρ.1.2 → ρ.2) q115 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty q6) q80) (poseZ f) (fun i => ⟨⟨PUnit.unit, Node (q2 (q13.run (q19.run (q24.run
          (q32.run (q39.run (q51.run (q65.run (q73.run i)))))))))⟩, Fin (Stage.e (q2 (q13.run (q19.run (q24.run (q32.run (q39.run (q51.run (q65.run (q73.run i)))))))))).d → ℝ⟩) (fun i => Step.posZ (q25 (q32.run (q39.run (q51.run (q65.run
          (q73.run i))))))) q130 q160 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q6 _ q64 _ (fun i => q66 (q73.run i)) q161 (@Rep.reidx _ q6 _ q64 q66 q67 q73) :); have q163 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 q6 q80 (poseZ f) q64) _ q162 :); have q164 := (@Transfer.Prog.models_push q73.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q80 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty (Axes p)) q79) (ieval (poseZ f) q64) (fun i => ⟨⟨PUnit.unit, Fin (Stage.e (q2 (q13.run (q19.run (q24.run (q32.run (q39.run (q51.run (q65.run
          (q73.run i)))))))))).d⟩, ℝ⟩) (fun i => Step.posZ (q25 (q32.run (q39.run (q51.run (q65.run (q73.run i)))))) (q66 (q73.run i))) q98 q163 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
          (Axes p) _ q72 _ q74 q164 q75 :); have q166 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q79 _ q82 _ (fun i => Step.posZ (q25 (q32.run (q39.run (q51.run (q65.run (q73.run i)))))) (q66 (q73.run i)) (q74 i))
          (@Transfer.Prog.models_empty q73.stage) (Transfer.Prog.rep_read _ _ _ _ _ q137 _ q165) :); have q167 := (@ieval._proof_1 (Axes p) q79 (ieval (poseY p) q50) q72 :); have q183 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q182) _ q93 :); have q184 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Fuels p) _ (fun i => Flash (q2 (q13.run (q19.run (q24.run (q32.run (q39.run (q51.run (q65.run (q73.run i))))))))))
          (@Transfer.Prog.models_empty q73.stage) (@Transfer.Prog.rep_readType _ _ _ q117 _ q93) :); have q185 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q80 _ (fun i => Fin (Stage.e (q2 (q13.run (q19.run (q24.run (q32.run
          (q39.run (q51.run (q65.run (q73.run i)))))))))).d → ℝ) q184 q129 :); have q186 := (@Transfer.Prog.models_push q73.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Fuels p) q80) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty (Fuels p)) q80) (poseY p) (fun i => ⟨⟨PUnit.unit, Flash (q2 (q13.run (q19.run (q24.run (q32.run (q39.run (q51.run
          (q65.run (q73.run i)))))))))⟩, Fin (Stage.e (q2 (q13.run (q19.run (q24.run (q32.run (q39.run (q51.run (q65.run (q73.run i)))))))))).d → ℝ⟩) (fun i => posY) q185 q183 :); have q187 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
          (Fuels p) _ q50 _ (fun i => q52 (q65.run (q73.run i))) q186 (@Rep.reidx _ _ _ q50 _ (@Rep.reidx _ _ _ q50 q52 q53 q65) q73) :); have q188 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Fuels p) q80
          (poseY p) q50) _ q187 :); have q189 := (@Transfer.Prog.models_push q73.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q80 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty (Axes p)) q79) (ieval (poseY p) q50) (fun i => ⟨⟨PUnit.unit, Fin (Stage.e (q2 (q13.run (q19.run (q24.run (q32.run (q39.run (q51.run (q65.run
          (q73.run i)))))))))).d⟩, ℝ⟩) (fun i => posY (q52 (q65.run (q73.run i)))) q98 q188 :); have q190 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Axes p) _ q72 _ q74 q189 q75 :); have q191 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q79 _ q83 _ (fun i => posY (q52 (q65.run (q73.run i))) (q74 i)) q166 (Transfer.Prog.rep_read _ _ _ _ _ q167 _ q190) :); have q192 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℝ Real.instAdd q82 q83) _ q191 :); have q193 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q79 _ q84 _ (fun i => Step.posZ (q25 (q32.run (q39.run (q51.run (q65.run (q73.run i)))))) (q66 (q73.run i))
          (q74 i) + posY (q52 (q65.run (q73.run i))) (q74 i)) q136 q192 :); have q194 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q81 q84) _ q193 :); have q195 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q79 _ q85 _ (fun i => Step.posX (q25 (q32.run (q39.run (q51.run (q65.run (q73.run i)))))) (q40 (q51.run (q65.run (q73.run i)))) (q74 i) - (Step.posZ (q25 (q32.run (q39.run (q51.run (q65.run (q73.run i)))))) (q66 (q73.run i))
          (q74 i) + posY (q52 (q65.run (q73.run i))) (q74 i))) (@Transfer.Prog.models_empty q73.stage) q194 :); have q196 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q90) _ q195 :); have q197 := (Transfer.rep_rewrite _ _ _
          (@internal_abs ℝ _ _ _) _ _ q196 :); have q198 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q79 _ (|q85|) _ (fun i => |Step.posX (q25 (q32.run (q39.run (q51.run (q65.run (q73.run i)))))) (q40 (q51.run (q65.run (q73.run i))))
          (q74 i) - (Step.posZ (q25 (q32.run (q39.run (q51.run (q65.run (q73.run i)))))) (q66 (q73.run i)) (q74 i) + posY (q52 (q65.run (q73.run i))) (q74 i))|) (@Transfer.Prog.models_empty q73.stage) q197 :);
          have q202 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (SAM.Clock.M (meter p G)) _ (fun i => q27 (q32.run (q39.run (q51.run (q65.run (q73.run i)))))) (@Transfer.Prog.models_empty q73.stage) (Rep.reidx
          (Rep.reidx q201 q65) q73) :); have q203 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q79 _ q199 _ (fun i => Nat.cast (q27 (q32.run (q39.run (q51.run (q65.run (q73.run i))))))) (@Transfer.Prog.models_empty q73.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q200 _ q202) :); have q204 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv q199) _ q203 :); have q205 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q79 _ (q199⁻¹) _
          (fun i => (Nat.cast (q27 (q32.run (q39.run (q51.run (q65.run (q73.run i)))))))⁻¹) q198 q204 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q205 :) :); have q208 := (@Transfer.tr_all q65.stage (Axes p) (fun i => Fin
          (Stage.e (q2 (q13.run (q19.run (q24.run (q32.run (q39.run (q51.run (q65.run i))))))))).d) (fun i => |ieval (ieval (poseX f) q38) i - (ieval (ieval (poseZ f) q64) i + ieval (ieval (poseY p) q50) i)| ≤ q199⁻¹) (fun i i_1 =>
          |Step.posX (q25 (q32.run (q39.run (q51.run (q65.run i))))) (q40 (q51.run (q65.run i))) i_1 - (Step.posZ (q25 (q32.run (q39.run (q51.run (q65.run i))))) (q66 i) i_1 + posY (q52 (q65.run i)) i_1)| ≤ (Nat.cast (q27 (q32.run (q39.run
          (q51.run (q65.run i))))))⁻¹) q71 q207 :); have q209 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q6 _ (fun i => Node (q2 (q13.run (q19.run (q24.run (q32.run (q39.run (q51.run (q65.run i)))))))))
          (@Transfer.Prog.models_empty q65.stage) (@Transfer.Prog.rep_readType _ _ _ q117 _ q68) :); have q210 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q10 _ (fun i => Prop) q209 (@Transfer.tr_std q65.stage Type Prop) :);
          have q211 := (Rep.reidx (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q33 q34 q39) q51) q65 :); have q212 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q6 q10) _ r _ (fun i => q33 (q39.run (q51.run
          (q65.run i)))) q210 q211 :); have q213 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q6 _ q64 _ q66 q212 q67 :); have q214 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 q10 r q64) _ q213 :);
          have q215 := (Transfer.Prog.models_push _ (fun ρ => Prop) q10 _ (ieval r q64) _ (fun i => q33 (q39.run (q51.run (q65.run i))) (q66 i)) (@Transfer.Prog.models_empty q65.stage) q214 :); have q216 := (Transfer.Prog.tr_readProp _
          (fun ρ => ρ.2) _ _ q215 :); (Transfer.tr_arrow _ (q64 ∈ r) _ _ q208 q216 :) :); have q218 := (Transfer.tr_all _ _ (fun z => (∀ (i : NSA.Obj.El (Axes p)), |ieval (ieval (poseX f) q38) i - (ieval (ieval (poseZ f) z) i + ieval (ieval
          (poseY p) q50) i)| ≤ q199⁻¹) → z ∈ r) (fun i z => (∀ (i_1 : Fin (Stage.e (q2 (q13.run (q19.run (q24.run (q32.run (q39.run (q51.run i)))))))).d), |Step.posX (q25 (q32.run (q39.run (q51.run i)))) (q40 (q51.run i)) i_1 - (Step.posZ
          (q25 (q32.run (q39.run (q51.run i)))) z i_1 + posY (q52 i) i_1)| ≤ (Nat.cast (q27 (q32.run (q39.run (q51.run i)))))⁻¹) → q33 (q39.run (q51.run i)) z) (@Transfer.Prog.rep_readType _ _ _ _ _ q54) q217 :); (Transfer.tr_arrow
          (q50 ∈ u) _ _ _ q63 q218 :) :); have q220 := (Transfer.tr_all _ _ (fun y => y ∈ u → ∀ (z : NSA.Obj.El q6), (∀ (i : NSA.Obj.El (Axes p)), |ieval (ieval (poseX f) q38) i - (ieval (ieval (poseZ f) z) i + ieval (ieval
          (poseY p) y) i)| ≤ q199⁻¹) → z ∈ r) (fun i y => q20 (q24.run (q32.run (q39.run i))) y → ∀ (z : Node (q2 (q13.run (q19.run (q24.run (q32.run (q39.run i))))))), (∀ (i_1 : Fin (Stage.e (q2 (q13.run (q19.run (q24.run (q32.run
          (q39.run i))))))).d), |Step.posX (q25 (q32.run (q39.run i))) (q40 i) i_1 - (Step.posZ (q25 (q32.run (q39.run i))) z i_1 + posY y i_1)| ≤ (Nat.cast (q27 (q32.run (q39.run i))))⁻¹) → q33 (q39.run i) z)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ q4 _ p _ q35 q39))) q219 :); (Transfer.tr_arrow (q38 ∈ l) _ _ _ q49 q220 :) :);
          have q222 := (Transfer.tr_all _ _ (fun x => x ∈ l → ∀ y ∈ u, ∀ (z : NSA.Obj.El q6), (∀ (i : NSA.Obj.El (Axes p)), |ieval (ieval (poseX f) x) i - (ieval (ieval (poseZ f) z) i + ieval (ieval (poseY p) y) i)| ≤ q199⁻¹) → z ∈ r)
          (fun i x => q14 (q19.run (q24.run (q32.run i))) x → ∀ (y : Flash (q2 (q13.run (q19.run (q24.run (q32.run i)))))), q20 (q24.run (q32.run i)) y → ∀ (z : Node (q2 (q13.run (q19.run (q24.run (q32.run i)))))), (∀ (i_1 : Fin (Stage.e
          (q2 (q13.run (q19.run (q24.run (q32.run i)))))).d), |Step.posX (q25 (q32.run i)) x i_1 - (Step.posZ (q25 (q32.run i)) z i_1 + posY y i_1)| ≤ (Nat.cast (q27 (q32.run i)))⁻¹) → q33 i z) q37 q221 :); have q353 := (fun
          (q223 : Reidx q32.stage) (q224 : ∀ (i : ShelfModel.Sample) (x : Node (q2 (q13.run (q19.run (q24.run (q32.run (q223.run i))))))), q14 (q19.run (q24.run (q32.run (q223.run i)))) x → ∀ (y : Flash (q2 (q13.run (q19.run (q24.run
          (q32.run (q223.run i))))))), q20 (q24.run (q32.run (q223.run i))) y → ∀ (z : Node (q2 (q13.run (q19.run (q24.run (q32.run (q223.run i))))))), (∀ (i_1 : Fin (Stage.e (q2 (q13.run (q19.run (q24.run (q32.run
          (q223.run i))))))).d), |Step.posX (q25 (q32.run (q223.run i))) x i_1 - (Step.posZ (q25 (q32.run (q223.run i))) z i_1 + posY y i_1)| ≤ (Nat.cast (q27 (q32.run (q223.run i))))⁻¹) → q33 (q223.run i) z) =>
          have q233 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q232) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q223.stage) (@Rep.reidx _ q4 _ p _ q35 q223)) :);
          have q235 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q79 _ (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => (Stage.e ρ.2).s ^ 2) q117 q79 q234 :) _ (fun i => (Stage.e (q2 (q13.run (q19.run (q24.run (q32.run
          (q223.run i))))))).s ^ 2 :) (@Transfer.Prog.models_empty q223.stage) q233 :); have q238 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q236 _ (fun i => q27 (q32.run (q223.run i))) (@Transfer.Prog.models_empty q223.stage)
          (Rep.reidx (Rep.reidx q28 q32) q223) :); have q239 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q236) _ q238 :); have q240 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q79 _ (hnatCast q236) _
          (fun i => Nat.cast (q27 (q32.run (q223.run i)))) (@Transfer.Prog.models_empty q223.stage) q239 :); have q241 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q79 _ ((hnatCast q236)⁻¹) _ (fun i => (Nat.cast (q27 (q32.run
          (q223.run i))))⁻¹) q235 (Transfer.Prog.rep_read _ _ _ _ _ q237 _ q240) :); have q242 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q241 :); have q342 := (Rep.reidx (@Rep.reidx _ _ _ l _ (@Rep.reidx _ _ _ l _
          (@Rep.reidx _ _ _ l q14 q15 q19) q24) q32) q223 :); have q352 := (fun (q243 : Reidx q223.stage) (q244 : (∀ (i : ShelfModel.Sample), (Stage.e (q2 (q13.run (q19.run (q24.run (q32.run (q223.run (q243.run i)))))))).s ^ 2 ≤ (Nat.cast
          (q27 (q32.run (q223.run (q243.run i)))))⁻¹ :)) => have q245 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q13.run (q19.run (q24.run (q32.run (q223.run (q243.run i)))))))
          (@Transfer.Prog.models_empty q243.stage) (@Rep.reidx _ q4 _ p _ (@Rep.reidx _ q4 _ p _ q35 q223) q243) :); have q246 := (Transfer.Prog.rep_readType _ (fun ρ => Flash ρ.2) _ _ q245 :); have q247 := (Transfer.Prog.models_push _
          (fun ρ => Type) q5 _ (Fuels p) _ (fun i => Flash (q2 (q13.run (q19.run (q24.run (q32.run (q223.run (q243.run i)))))))) (@Transfer.Prog.models_empty q243.stage) q246 :); have q248 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q5 _ (fixed ℤ) _ (fun i => ℤ) q247 (@Transfer.tr_std q243.stage Type ℤ) :); have q249 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q248 :); have q293 := (Rep.reidx (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u _
          (@Rep.reidx _ _ _ u q20 q21 q24) q32) q223) q243 :); have q351 := (fun (q250 : Reidx q243.stage) (q251 : (i : ShelfModel.Sample) → Flash (q2 (q13.run (q19.run (q24.run (q32.run (q223.run (q243.run (q250.run i)))))))) → ℤ)
          (q252 : Rep q250.stage s q251) => have q253 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q13.run (q19.run (q24.run (q32.run (q223.run (q243.run (q250.run i))))))))
          (@Transfer.Prog.models_empty q250.stage) (@Rep.reidx _ q4 _ p _ (@Rep.reidx _ q4 _ p _ (@Rep.reidx _ q4 _ p _ q35 q223) q243) q250) :); have q290 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _
          (@Rep.reidx _ _ _ f q25 q26 q32) q223) q243) q250 :); have q291 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ (fun i => q25 (q32.run (q223.run (q243.run (q250.run i))))) q253 q290 :);
          have q292 := (Transfer.Prog.models_push _ (fun ρ => Flash ρ.1.2 → ℤ) (Notes p) _ s _ q251 q291 q252 :); have q294 := (Transfer.Prog.models_push _ (fun ρ => Flash ρ.1.1.2 → Prop) (IPred (Fuels p)) _ u _ (fun i => q20 (q24.run
          (q32.run (q223.run (q243.run (q250.run i)))))) q292 (Rep.reidx q293 q250) :); have q295 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q289) _ q294 :); have q296 := (@Transfer.Prog.models_push q250.stage
          ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q281 q117 (note f s u) (fun i => ⟨PUnit.unit, q2 (q13.run (q19.run (q24.run (q32.run (q223.run (q243.run (q250.run i)))))))⟩) (fun i => Recipe.filter (Step.solo (q25 (q32.run
          (q223.run (q243.run (q250.run i))))) (q251 i)) (q20 (q24.run (q32.run (q223.run (q243.run (q250.run i))))))) q253 q295 :); have q297 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2) (Steps p) _ f _ (fun i => q25 (q32.run
          (q223.run (q243.run (q250.run i))))) q296 q290 :); have q298 := (Transfer.Prog.rep_read _ _ _ _ _ (@run._proof_1 p (note f s u) f) _ q297 :); have q301 := (@Transfer.Prog.models_push q250.stage ((_ : PUnit.{1}) × Stage) (fun ρ =>
          Gates ρ.2) q299 q117 (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q281 q117 (note f s u)) f) q299 q300) (fun i => ⟨PUnit.unit, q2 (q13.run (q19.run
          (q24.run (q32.run (q223.run (q243.run (q250.run i)))))))⟩) (fun i => Recipe.table (Recipe.filter (Step.solo (q25 (q32.run (q223.run (q243.run (q250.run i))))) (q251 i)) (q20 (q24.run (q32.run (q223.run (q243.run (q250.run i)))))))
          (q25 (q32.run (q223.run (q243.run (q250.run i)))))) q253 q298 :); have q319 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q318) _ q291 :); have q320 := (@Transfer.Prog.models_push q250.stage
          ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q313 q117 (endZ f) (fun i => ⟨PUnit.unit, q2 (q13.run (q19.run (q24.run (q32.run (q223.run (q243.run (q250.run i)))))))⟩) (fun i => Seat (Step.output (q25 (q32.run (q223.run (q243.run
          (q250.run i))))))) q253 q319 :); have q321 := (Transfer.Prog.models_push _ (fun ρ => Node ρ.1.2 → Prop) (IPred q6) _ r _ (fun i => q33 (q223.run (q243.run (q250.run i)))) q320 (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _
          (@Rep.reidx _ _ _ r q33 q34 q223) q243) q250) :); have q322 := (Transfer.Prog.rep_read _ _ _ _ _ (@aperture._proof_1 p (endZ f) r) _ q321 :); have q323 := (@Transfer.Prog.models_push q250.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Scope ρ.1.2) q313 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q299 q117 (Transfer.Prog.read
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2)
          (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q281 q117 (note f s u)) f) q299 q300)) (aperture (endZ f) r) (fun i => ⟨⟨PUnit.unit, q2 (q13.run (q19.run (q24.run (q32.run (q223.run (q243.run
          (q250.run i)))))))⟩, Recipe.table (Recipe.filter (Step.solo (q25 (q32.run (q223.run (q243.run (q250.run i))))) (q251 i)) (q20 (q24.run (q32.run (q223.run (q243.run (q250.run i))))))) (q25 (q32.run (q223.run (q243.run
          (q250.run i)))))⟩) (fun i => focus (Seat (Step.output (q25 (q32.run (q223.run (q243.run (q250.run i))))))) (q33 (q223.run (q243.run (q250.run i))))) q301 q322 :); have q340 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q339) _ q291 :); have q341 := (@Transfer.Prog.models_push q250.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q313 q117 (mouth f) (fun i => ⟨PUnit.unit, q2 (q13.run (q19.run (q24.run (q32.run
          (q223.run (q243.run (q250.run i)))))))⟩) (fun i => Seat (Step.input (q25 (q32.run (q223.run (q243.run (q250.run i))))))) q253 q340 :); have q343 := (Transfer.Prog.models_push _ (fun ρ => Node ρ.1.2 → Prop) (IPred q6) _ l _
          (fun i => q14 (q19.run (q24.run (q32.run (q223.run (q243.run (q250.run i))))))) q341 (Rep.reidx (Rep.reidx q342 q243) q250) :); have q344 := (Transfer.Prog.rep_read _ _ _ _ _ (@aperture._proof_1 p (mouth f) l) _ q343 :);
          have q345 := (@Transfer.Prog.models_push q250.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) (fun ρ => Scope ρ.1.1.2) q313 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ =>
          Scope ρ.1.2) q313 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q299 q117 (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2))
          (fun ρ => Recipe.table ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q281 q117
          (note f s u)) f) q299 q300)) (aperture (endZ f) r)) (aperture (mouth f) l) (fun i => ⟨⟨⟨PUnit.unit, q2 (q13.run (q19.run (q24.run (q32.run (q223.run (q243.run (q250.run i)))))))⟩, Recipe.table (Recipe.filter (Step.solo (q25
          (q32.run (q223.run (q243.run (q250.run i))))) (q251 i)) (q20 (q24.run (q32.run (q223.run (q243.run (q250.run i))))))) (q25 (q32.run (q223.run (q243.run
          (q250.run i)))))⟩, focus (Seat (Step.output (q25 (q32.run (q223.run (q243.run (q250.run i))))))) (q33 (q223.run (q243.run (q250.run i))))⟩) (fun i =>
          focus (Seat (Step.input (q25 (q32.run (q223.run (q243.run (q250.run i))))))) (q14 (q19.run (q24.run (q32.run (q223.run (q243.run (q250.run i)))))))) q323 q344 :); have q346 := (@Transfer.Prog.tr_readProp q250.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) × Scope ρ.1.1.2) (fun ρ => Gate (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Missing (Stage.e ρ.1.1.1.2) (Stage.stock ρ.1.1.1.2) (onGate (fun i => ¬ρ.1.2 i) ρ.1.1.2 ρ.2))
          (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) (fun ρ => Scope ρ.1.1.2) q313 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Scope ρ.1.2) q313 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q299 q117 (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2)
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q281 q117 (note f s u)) f) q299 q300)) (aperture (endZ f) r))
          (aperture (mouth f) l)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q13.run (q19.run (q24.run (q32.run (q223.run (q243.run (q250.run i)))))))⟩, Recipe.table (Recipe.filter (Step.solo (q25 (q32.run (q223.run (q243.run (q250.run i))))) (q251 i))
          (q20 (q24.run (q32.run (q223.run (q243.run (q250.run i))))))) (q25 (q32.run (q223.run (q243.run (q250.run i)))))⟩, focus (Seat (Step.output (q25 (q32.run (q223.run (q243.run (q250.run i))))))) (q33 (q223.run (q243.run
          (q250.run i))))⟩, focus (Seat (Step.input (q25 (q32.run (q223.run (q243.run (q250.run i))))))) (q14 (q19.run (q24.run (q32.run (q223.run (q243.run (q250.run i)))))))⟩) q345 :); have q349 := (fun (q347 : ShelfModel.Sample) =>
          q0 _ _ _ _ _ (q224 (q243.run (q250.run q347))) (q244 (q250.run q347)) (q251 q347) :); (Transfer.doneBase q250.stage _ (Transfer.finish _ _ q346 q349) :) :); (Transfer.discharge _ _ (Notes p) _ _ q249 q351 :) :);
          (Transfer.dischargeProof _ _ _ t _ q242 q352 :) :); (Transfer.dischargeProof _ _ _ h _ q222 q353 :) :); (Transfer.discharge _ _ (IPred q6) _ _ q31 q354 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q24.stage Type ℕ) q355 :) :); (Transfer.discharge _ _ _ _ _ q23 q357 :) :); (Transfer.discharge _ _ (IPred (Fuels p)) _ _ q18 q358 :) :); (Transfer.discharge _ _ (IPred q6) _ _ q12 q360 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q361 :)
        exact Transfer.doneClose _ _ q363); clear p a f track momentum s u l r h t; intro p l u f capture r h t s)
    exact ⟨Recipe.gate .., f.solo_missing _ _ _ _
      (fun _ hx _ hy _ k => h _ hx _ hy _ (fun i => (k i).trans t))⟩
  rw [Hom.image_le_iff,zoom,zoom]
  intro x hx
  rw [Hom.mem_preimage] at hx ⊢
  rw [a.shift_inc]
  exact Hom.map_mem e hx

/-- Sampling rig; shift family doesn't depend on translation test. -/
def rig : SAM.Rig (Axes p) (Tests p) (meter p G) (a.X f).obj (a.Z f).obj where
  A := Points p
  B := Fuels p
  C' := Points p
  x := poseX f
  y := poseY p
  z := poseZ f
  sx := a.screen _
  sz := a.screen _
  u := a.subBeat (mouth f) (by (suffices q0 : ∀ {p : Stage} (f : Step p), Rotates (Seat (Step.input f)) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   let q14 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
                                   have q24 := fun (q8 : ShelfModel.Stage) => have q22 := (fun (q9 : ShelfModel.Sample → Stage) (q10 : Rep q8 p q9) => have q19 := (fun (q11 : Reidx q8) (q12 : (i : ShelfModel.Sample) → Step (q9 (q11.run i)))
                                     (q13 : Rep q11.stage f q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q9 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q10 q11) :);
                                     have q16 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q12 q15 q13 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q15 :); have q18 := (Transfer.Prog.fits _
                                     (fun ρ => Slot ρ.1.2 → Prop) (fun ρ => Seat (Step.input ρ.2)) _ q14 _ q16 q17 :); (Transfer.doneBase q11.stage _ q18 :) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                     (fixed Stage) _ p _ q9 (@Transfer.Prog.models_empty q8) q10 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q20 :); (Transfer.discharge _ _ _ _ _ q21 q19 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type Stage) q22 :)
                                   have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q32 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i)))
                                     (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                     have q25 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q5 q7 q6 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q25 :);
                                     have q27 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (mouth f) (fun i =>
                                     ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Seat (Step.input (q5 i))) q7 q26 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => Rotates ρ.2) _ _ q27 :); have q30 := (fun (q29 : ShelfModel.Sample) => @q0
                                     (q2 (q4.run q29)) (q5 q29) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q28 q30) :) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                     (@Transfer.Prog.models_empty q1) q3 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q33 :); (Transfer.discharge _ _ _ _ _ q34 q32 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q35 :)
                                   exact Transfer.doneClose _ _ q37); clear p a f track rig; intro p f); exact f.rotates_input)
  v := a.subBeat (endZ f) (by (suffices q0 : ∀ {p : Stage} (f : Step p), Rotates (Seat (Step.output f)) from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  let q14 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
                                  have q24 := fun (q8 : ShelfModel.Stage) => have q22 := (fun (q9 : ShelfModel.Sample → Stage) (q10 : Rep q8 p q9) => have q19 := (fun (q11 : Reidx q8) (q12 : (i : ShelfModel.Sample) → Step (q9 (q11.run i)))
                                    (q13 : Rep q11.stage f q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q9 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q10 q11) :);
                                    have q16 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q12 q15 q13 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q15 :); have q18 := (Transfer.Prog.fits _
                                    (fun ρ => Slot ρ.1.2 → Prop) (fun ρ => Seat (Step.output ρ.2)) _ q14 _ q16 q17 :); (Transfer.doneBase q11.stage _ q18 :) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                    (fixed Stage) _ p _ q9 (@Transfer.Prog.models_empty q8) q10 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q20 :); (Transfer.discharge _ _ _ _ _ q21 q19 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type Stage) q22 :)
                                  have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q32 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i)))
                                    (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                    have q25 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q5 q7 q6 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q25 :);
                                    have q27 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (endZ f) (fun i =>
                                    ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Seat (Step.output (q5 i))) q7 q26 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => Rotates ρ.2) _ _ q27 :); have q30 := (fun (q29 : ShelfModel.Sample) => @q0
                                    (q2 (q4.run q29)) (q5 q29) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q28 q30) :) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                    (@Transfer.Prog.models_empty q1) q3 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q33 :); (Transfer.discharge _ _ _ _ _ q34 q32 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q35 :)
                                  exact Transfer.doneClose _ _ q37); clear p a f track rig; intro p f); exact f.rotates_output)
  stable_x l := a.subBeat_stable _ _ l
  stable_z r := a.subBeat_stable _ _ r
  shift _ := a.shift f
  legal_shift := by unfold shift; exact fun I => plot_fun fun J r x a_1 => plot_fun fun J_1 r x a_2 => plot_fun fun J r x_1 a_3 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_subMap J) (legal_auto V J))
                      (legal_auto V J)) (Plot.app (Plot.app (legal_run a J) (Transfer.Prog.plot_read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) × (Flash ρ.1.2 → ℤ)) × (Flash ρ.1.1.2 → Prop)) (fun ρ => Recipe ρ.1.1.1.2) (fun ρ =>
                      Recipe.filter (Step.solo ρ.1.1.2 ρ.1.2) ρ.2) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) × (Flash ρ.1.2 → ℤ)) (fun ρ => Flash ρ.1.1.2 → Prop) (Transfer.Prog.plot_push
                      ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Flash ρ.1.2 → ℤ) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                      (fixed Stage) Transfer.Prog.empty p) f) J) (Plot.app (Plot.asLegal ‹Plot x› J) (Plot.app (legal_ieval_const r J) (plot_id J)))) ‹Plot x_1›))) (legal_auto f J))) (legal_auto (X a f) J)) (legal_auto (Z a f) J))
                      (plot_proof fun i => note_sz a f (x (ieval r i)) (x_1 i))
  lock _ s u n := by
    ext x; apply (a.Z f).inc_injective
    simp only [Hom.comp_apply,shift_inc,subBeat_inc]
    simpa using Hom.congr (a.run_lock (note f s u) f n) ((a.X f).inc x)
  plus _ s {u v w} h disj := by
    have e : a.run (note f s w) f = a.run (note f s u) f + a.run (note f s v) f := by
      apply a.run_add; (suffices q0 : ∀ {p : Stage} {w u v : Flash p → Prop}, (∀ (b : Flash p), w b ↔ u b ∨ v b) → (∀ (b : Flash p), u b → v b → False) → ∀ (f : Step p) (s : Flash p → ℤ), Recipe.table (Recipe.filter
                          (Step.solo f s) w) f = Recipe.table (Recipe.filter (Step.solo f s) u) f + Recipe.table (Recipe.filter (Step.solo f s) v) f from (by
                           set_option backward.isDefEq.respectTransparency false in
                           let q4 := fixed Stage
                           let q5 := GermKit.U.standard Type
                           let q9 := fixed Prop
                           let q15 := IPred (Fuels p)
                           let q122 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p)
                           have q131 := fun (q97 : ShelfModel.Stage) => have q129 := (fun (q98 : ShelfModel.Sample → Stage) (q99 : Rep q97 p q98) => have q126 := (fun (q100 : Reidx q97) (q101 : (i : ShelfModel.Sample) → Step (q98
                             (q100.run i))) (q102 : Rep q100.stage f q101) => have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Fuels p) _ (fun i => Flash (q98 (q100.run i))) (@Transfer.Prog.models_empty q100.stage)
                             (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q100.stage) (@Rep.reidx q97 q4 _ p q98 q99 q100))) :);
                             have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed ℤ) _ (fun i => ℤ) q103 (@Transfer.tr_std q100.stage Type ℤ) :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ =>
                             ρ.1.2 → ρ.2) _ _ q104 :); have q125 := (fun (q106 : Reidx q100.stage) (q107 : (i : ShelfModel.Sample) → Flash (q98 (q100.run (q106.run i))) → ℤ) (q108 : Rep q106.stage s q107) =>
                             have q109 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q98 (q100.run (q106.run i))) (@Transfer.Prog.models_empty q106.stage) (Rep.reidx (Rep.reidx q99 q100) q106) :);
                             have q110 := (Transfer.Prog.rep_readType _ (fun ρ => Flash ρ.2) _ _ q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Fuels p) _ (fun i => Flash (q98 (q100.run (q106.run i))))
                             (@Transfer.Prog.models_empty q106.stage) q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q9 _ (fun i => Prop) q111 (@Transfer.tr_std q106.stage Type Prop) :);
                             have q113 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q112 :); have q124 := (fun (q114 : Reidx q106.stage) (q115 : (i : ShelfModel.Sample) → Flash (q98 (q100.run (q106.run (q114.run i)))) → Prop)
                             (q116 : Rep q114.stage w q115) => have q117 := (Rep.reidx (Rep.reidx (Rep.reidx q99 q100) q106) q114 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q98 (q100.run (q106.run
                             (q114.run i)))) (@Transfer.Prog.models_empty q114.stage) q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ (fun i => q101 (q106.run (q114.run i))) q118 (Rep.reidx
                             (Rep.reidx q102 q106) q114) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Flash ρ.1.2 → ℤ) (Notes p) _ s _ (fun i => q107 (q114.run i)) q119 (Rep.reidx q108 q114) :);
                             have q121 := (Transfer.Prog.models_push _ (fun ρ => Flash ρ.1.1.2 → Prop) q15 _ w _ q115 q120 q116 :); have q123 := (Transfer.Prog.fits _ (fun ρ => Recipe ρ.1.1.1.2) (fun ρ => Recipe.filter
                             (Step.solo ρ.1.1.2 ρ.1.2) ρ.2) _ q122 _ q121 (@Transfer.Prog.rep_readType _ _ _ _ _ q118) :); (Transfer.doneBase q114.stage _ q123 :) :); (Transfer.discharge _ _ q15 _ _ q113 q124 :) :); (Transfer.discharge _ _
                             (Notes p) _ _ q105 q125 :) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q98 (@Transfer.Prog.models_empty q97) q99 :); have q128 := (Transfer.Prog.rep_readType _ (fun ρ =>
                             Step ρ.2) _ _ q127 :); (Transfer.discharge _ _ _ _ _ q128 q126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q97 Type Stage) q129 :)
                           have q172 := fun (q139 : ShelfModel.Stage) => have q170 := (fun (q140 : ShelfModel.Sample → Stage) (q141 : Rep q139 p q140) => have q167 := (fun (q142 : Reidx q139) (q143 : (i : ShelfModel.Sample) → Step (q140
                             (q142.run i))) (q144 : Rep q142.stage f q143) => have q145 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Fuels p) _ (fun i => Flash (q140 (q142.run i))) (@Transfer.Prog.models_empty q142.stage)
                             (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q142.stage) (@Rep.reidx q139 q4 _ p q140 q141 q142))) :);
                             have q146 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed ℤ) _ (fun i => ℤ) q145 (@Transfer.tr_std q142.stage Type ℤ) :); have q147 := (Transfer.Prog.rep_readType _ (fun ρ =>
                             ρ.1.2 → ρ.2) _ _ q146 :); have q166 := (fun (q148 : Reidx q142.stage) (q149 : (i : ShelfModel.Sample) → Flash (q140 (q142.run (q148.run i))) → ℤ) (q150 : Rep q148.stage s q149) =>
                             have q151 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q140 (q142.run (q148.run i))) (@Transfer.Prog.models_empty q148.stage) (Rep.reidx (Rep.reidx q141 q142) q148) :);
                             have q152 := (Transfer.Prog.rep_readType _ (fun ρ => Flash ρ.2) _ _ q151 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Fuels p) _ (fun i => Flash (q140 (q142.run (q148.run i))))
                             (@Transfer.Prog.models_empty q148.stage) q152 :); have q154 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q9 _ (fun i => Prop) q153 (@Transfer.tr_std q148.stage Type Prop) :);
                             have q155 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q154 :); have q165 := (fun (q156 : Reidx q148.stage) (q157 : (i : ShelfModel.Sample) → Flash (q140 (q142.run (q148.run
                             (q156.run i)))) → Prop) (q158 : Rep q156.stage u q157) => have q159 := (Rep.reidx (Rep.reidx (Rep.reidx q141 q142) q148) q156 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i =>
                             q140 (q142.run (q148.run (q156.run i)))) (@Transfer.Prog.models_empty q156.stage) q159 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ (fun i => q143 (q148.run
                             (q156.run i))) q160 (Rep.reidx (Rep.reidx q144 q148) q156) :); have q162 := (Transfer.Prog.models_push _ (fun ρ => Flash ρ.1.2 → ℤ) (Notes p) _ s _ (fun i => q149 (q156.run i)) q161 (Rep.reidx q150 q156) :);
                             have q163 := (Transfer.Prog.models_push _ (fun ρ => Flash ρ.1.1.2 → Prop) q15 _ u _ q157 q162 q158 :); have q164 := (Transfer.Prog.fits _ (fun ρ => Recipe ρ.1.1.1.2) (fun ρ => Recipe.filter
                             (Step.solo ρ.1.1.2 ρ.1.2) ρ.2) _ q122 _ q163 (@Transfer.Prog.rep_readType _ _ _ _ _ q160) :); (Transfer.doneBase q156.stage _ q164 :) :); (Transfer.discharge _ _ q15 _ _ q155 q165 :) :); (Transfer.discharge _ _
                             (Notes p) _ _ q147 q166 :) :); have q168 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q140 (@Transfer.Prog.models_empty q139) q141 :); have q169 := (Transfer.Prog.rep_readType _ (fun ρ =>
                             Step ρ.2) _ _ q168 :); (Transfer.discharge _ _ _ _ _ q169 q167 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q139 Type Stage) q170 :)
                           have q210 := fun (q177 : ShelfModel.Stage) => have q208 := (fun (q178 : ShelfModel.Sample → Stage) (q179 : Rep q177 p q178) => have q205 := (fun (q180 : Reidx q177) (q181 : (i : ShelfModel.Sample) → Step (q178
                             (q180.run i))) (q182 : Rep q180.stage f q181) => have q183 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Fuels p) _ (fun i => Flash (q178 (q180.run i))) (@Transfer.Prog.models_empty q180.stage)
                             (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q180.stage) (@Rep.reidx q177 q4 _ p q178 q179 q180))) :);
                             have q184 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed ℤ) _ (fun i => ℤ) q183 (@Transfer.tr_std q180.stage Type ℤ) :); have q185 := (Transfer.Prog.rep_readType _ (fun ρ =>
                             ρ.1.2 → ρ.2) _ _ q184 :); have q204 := (fun (q186 : Reidx q180.stage) (q187 : (i : ShelfModel.Sample) → Flash (q178 (q180.run (q186.run i))) → ℤ) (q188 : Rep q186.stage s q187) =>
                             have q189 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q178 (q180.run (q186.run i))) (@Transfer.Prog.models_empty q186.stage) (Rep.reidx (Rep.reidx q179 q180) q186) :);
                             have q190 := (Transfer.Prog.rep_readType _ (fun ρ => Flash ρ.2) _ _ q189 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Fuels p) _ (fun i => Flash (q178 (q180.run (q186.run i))))
                             (@Transfer.Prog.models_empty q186.stage) q190 :); have q192 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q9 _ (fun i => Prop) q191 (@Transfer.tr_std q186.stage Type Prop) :);
                             have q193 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q192 :); have q203 := (fun (q194 : Reidx q186.stage) (q195 : (i : ShelfModel.Sample) → Flash (q178 (q180.run (q186.run
                             (q194.run i)))) → Prop) (q196 : Rep q194.stage v q195) => have q197 := (Rep.reidx (Rep.reidx (Rep.reidx q179 q180) q186) q194 :); have q198 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i =>
                             q178 (q180.run (q186.run (q194.run i)))) (@Transfer.Prog.models_empty q194.stage) q197 :); have q199 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ (fun i => q181 (q186.run
                             (q194.run i))) q198 (Rep.reidx (Rep.reidx q182 q186) q194) :); have q200 := (Transfer.Prog.models_push _ (fun ρ => Flash ρ.1.2 → ℤ) (Notes p) _ s _ (fun i => q187 (q194.run i)) q199 (Rep.reidx q188 q194) :);
                             have q201 := (Transfer.Prog.models_push _ (fun ρ => Flash ρ.1.1.2 → Prop) q15 _ v _ q195 q200 q196 :); have q202 := (Transfer.Prog.fits _ (fun ρ => Recipe ρ.1.1.1.2) (fun ρ => Recipe.filter
                             (Step.solo ρ.1.1.2 ρ.1.2) ρ.2) _ q122 _ q201 (@Transfer.Prog.rep_readType _ _ _ _ _ q198) :); (Transfer.doneBase q194.stage _ q202 :) :); (Transfer.discharge _ _ q15 _ _ q193 q203 :) :); (Transfer.discharge _ _
                             (Notes p) _ _ q185 q204 :) :); have q206 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q178 (@Transfer.Prog.models_empty q177) q179 :); have q207 := (Transfer.Prog.rep_readType _ (fun ρ =>
                             Step ρ.2) _ _ q206 :); (Transfer.discharge _ _ _ _ _ q207 q205 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q177 Type Stage) q208 :)
                           have q230 := fun (q1 : ShelfModel.Stage) => have q228 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2
                             (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Flash ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Fuels p) _ (fun i => Flash (q2 i))
                             (@Transfer.Prog.models_empty q1) q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q9 _ (fun i => Prop) q8 (@Transfer.tr_std q1 Type Prop) :); have q11 := (Transfer.Prog.rep_readType _
                             (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q227 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Flash (q2 (q12.run i)) → Prop) (q14 : Rep q12.stage w q13) => have q16 := (Transfer.Prog.models_push _
                             (fun ρ => Type) q5 _ (Fuels p) _ (fun i => Flash (q2 (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _
                             (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx q1 q4 _ p q2 q3 q12))) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q9 _ (fun i => Prop) q16 (@Transfer.tr_std q12.stage Type Prop) :);
                             have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q226 := (fun (q19 : Reidx q12.stage) (q20 : (i : ShelfModel.Sample) → Flash (q2 (q12.run (q19.run i))) → Prop)
                             (q21 : Rep q19.stage u q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q12.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx
                             (Rep.reidx q3 q12) q19) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Flash ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Fuels p) _ (fun i => Flash (q2 (q12.run
                             (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q9 _ (fun i => Prop) q24 (@Transfer.tr_std q19.stage Type Prop) :);
                             have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q225 := (fun (q27 : Reidx q19.stage) (q28 : (i : ShelfModel.Sample) → Flash (q2 (q12.run (q19.run (q27.run i)))) → Prop)
                             (q29 : Rep q27.stage v q28) => have q55 := (fun (q30 : NSA.Obj.El (Fuels p)) (q31 : Reidx q27.stage) (q32 : (i : ShelfModel.Sample) → Flash (q2 (q12.run (q19.run (q27.run (q31.run i))))))
                             (q33 : Rep q31.stage q30 q32) => have q34 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q19) q27) q31 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q12.run
                             (q19.run (q27.run (q31.run i))))) (@Transfer.Prog.models_empty q31.stage) q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Flash ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
                             Type) q5 _ (Fuels p) _ (fun i => Flash (q2 (q12.run (q19.run (q27.run (q31.run i)))))) (@Transfer.Prog.models_empty q31.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q9 _ (fun i =>
                             Prop) q37 (@Transfer.tr_std q31.stage Type Prop) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (Fuels p) q9) _ w _ (fun i => q13 (q19.run (q27.run (q31.run i)))) q38
                             (@Rep.reidx _ q15 _ w _ (@Rep.reidx _ q15 _ w _ (@Rep.reidx _ q15 _ w q13 q14 q19) q27) q31) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Fuels p) _ q30 _ q32 q39 q33 :);
                             have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Fuels p) q9 w q30) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Prop) q9 _ (ieval w q30) _ (fun i => q13 (q19.run (q27.run
                             (q31.run i))) (q32 i)) (@Transfer.Prog.models_empty q31.stage) q41 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr
                             (Fuels p) q9) _ u _ (fun i => q20 (q27.run (q31.run i))) q38 (@Rep.reidx _ q15 _ u _ (@Rep.reidx _ q15 _ u q20 q21 q27) q31) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
                             (Fuels p) _ q30 _ q32 q44 q33 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Fuels p) q9 u q30) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Prop) q9 _ (ieval u q30) _
                             (fun i => q20 (q27.run (q31.run i)) (q32 i)) (@Transfer.Prog.models_empty q31.stage) q46 :); have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
                             ρ.1.2 → ρ.2) (Arr (Fuels p) q9) _ v _ (fun i => q28 (q31.run i)) q38 (@Rep.reidx _ q15 _ v q28 q29 q31) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Fuels p) _ q30 _ q32 q49 q33 :);
                             have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Fuels p) q9 v q30) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Prop) q9 _ (ieval v q30) _ (fun i => q28 (q31.run i) (q32 i))
                             (@Transfer.Prog.models_empty q31.stage) q51 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q52 :); (Transfer.tr_iff (q30 ∈ w) _ _ _ q43 (Transfer.tr_or (q30 ∈ u) (q30 ∈ v) _ _ q48 q53) :) :);
                             have q56 := (Transfer.tr_all _ _ (fun b => b ∈ w ↔ b ∈ u ∨ b ∈ v) (fun i b => q13 (q19.run (q27.run i)) b ↔ q20 (q27.run i) b ∨ q28 i b) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                             (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx q3 q12) q19) q27))) q55 :); have q224 := (fun (q57 : Reidx q27.stage) (q58 : ∀ (i : ShelfModel.Sample)
                             (b : Flash (q2 (q12.run (q19.run (q27.run (q57.run i)))))), q13 (q19.run (q27.run (q57.run i))) b ↔ q20 (q27.run (q57.run i)) b ∨ q28 (q57.run i) b) => have q78 := (fun (q59 : NSA.Obj.El (Fuels p))
                             (q60 : Reidx q57.stage) (q61 : (i : ShelfModel.Sample) → Flash (q2 (q12.run (q19.run (q27.run (q57.run (q60.run i))))))) (q62 : Rep q60.stage q59 q61) => have q63 := (Transfer.Prog.models_push _ (fun ρ =>
                             Stage) q4 _ p _ (fun i => q2 (q12.run (q19.run (q27.run (q57.run (q60.run i)))))) (@Transfer.Prog.models_empty q60.stage) (@Rep.reidx _ q4 _ p _ (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx
                             (Rep.reidx q3 q12) q19) q27) q57) q60) :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Flash ρ.2) _ _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Fuels p) _ (fun i => Flash (q2
                             (q12.run (q19.run (q27.run (q57.run (q60.run i))))))) (@Transfer.Prog.models_empty q60.stage) q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q9 _ (fun i => Prop) q65
                             (@Transfer.tr_std q60.stage Type Prop) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (Fuels p) q9) _ u _ (fun i => q20 (q27.run (q57.run (q60.run i)))) q66 (@Rep.reidx _ q15 _ u _
                             (@Rep.reidx _ q15 _ u _ (@Rep.reidx _ q15 _ u q20 q21 q27) q57) q60) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Fuels p) _ q59 _ q61 q67 q62 :);
                             have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Fuels p) q9 u q59) _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Prop) q9 _ (ieval u q59) _ (fun i => q20 (q27.run (q57.run
                             (q60.run i))) (q61 i)) (@Transfer.Prog.models_empty q60.stage) q69 :); have q71 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr
                             (Fuels p) q9) _ v _ (fun i => q28 (q57.run (q60.run i))) q66 (@Rep.reidx _ q15 _ v _ (@Rep.reidx _ q15 _ v q28 q29 q57) q60) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
                             (Fuels p) _ q59 _ q61 q72 q62 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Fuels p) q9 v q59) _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Prop) q9 _ (ieval v q59) _
                             (fun i => q28 (q57.run (q60.run i)) (q61 i)) (@Transfer.Prog.models_empty q60.stage) q74 :); have q76 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q75 :); have q77 := (Transfer.tr_arrow (q59 ∈ v) _ _ _ q76
                             (@Transfer.tr_const q60.stage False) :); (Transfer.tr_arrow (q59 ∈ u) _ _ _ q71 q77 :) :); have q79 := (Transfer.tr_all _ _ (fun b => b ∈ u → b ∈ v → False) (fun i b => q20 (q27.run (q57.run i)) b → q28
                             (q57.run i) b → False) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx
                             (Rep.reidx q3 q12) q19) q27) q57))) q78 :); have q223 := (fun (q80 : Reidx q57.stage) (q81 : ∀ (i : ShelfModel.Sample) (b : Flash (q2 (q12.run (q19.run (q27.run (q57.run (q80.run i))))))), q20 (q27.run (q57.run
                             (q80.run i))) b → q28 (q57.run (q80.run i)) b → False) => have q82 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q12.run (q19.run (q27.run (q57.run (q80.run i))))))
                             (@Transfer.Prog.models_empty q80.stage) (@Rep.reidx _ q4 _ p _ (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q19) q27) q57) q80) :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ =>
                             Step ρ.2) _ _ q82 :); have q132 := (Rep.reidx (@Rep.reidx _ q15 _ w _ (@Rep.reidx _ q15 _ w _ (@Rep.reidx _ q15 _ w q13 q14 q19) q27) q57) q80 :); have q222 := (fun (q84 : Reidx q80.stage)
                             (q85 : (i : ShelfModel.Sample) → Step (q2 (q12.run (q19.run (q27.run (q57.run (q80.run (q84.run i)))))))) (q86 : Rep q84.stage f q85) => have q87 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _
                             (fun i => q2 (q12.run (q19.run (q27.run (q57.run (q80.run (q84.run i))))))) (@Transfer.Prog.models_empty q84.stage) (@Rep.reidx _ q4 _ p _ (@Rep.reidx _ q4 _ p _ (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx
                             (Rep.reidx q3 q12) q19) q27) q57) q80) q84) :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => Flash ρ.2) _ _ q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Fuels p) _ (fun i =>
                             Flash (q2 (q12.run (q19.run (q27.run (q57.run (q80.run (q84.run i)))))))) (@Transfer.Prog.models_empty q84.stage) q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed ℤ) _ (fun i =>
                             ℤ) q89 (@Transfer.tr_std q84.stage Type ℤ) :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q90 :); have q173 := (Rep.reidx (@Rep.reidx _ q15 _ u _ (@Rep.reidx _ q15 _ u _
                             (@Rep.reidx _ q15 _ u q20 q21 q27) q57) q80) q84 :); have q220 := (fun (q92 : Reidx q84.stage) (q93 : (i : ShelfModel.Sample) → Flash (q2 (q12.run (q19.run (q27.run (q57.run (q80.run (q84.run
                             (q92.run i)))))))) → ℤ) (q94 : Rep q92.stage s q93) => have q95 := (Rep.reidx (@Rep.reidx _ q4 _ p _ (@Rep.reidx _ q4 _ p _ (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx
                             (Rep.reidx q3 q12) q19) q27) q57) q80) q84) q92 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q12.run (q19.run (q27.run (q57.run (q80.run (q84.run (q92.run i))))))))
                             (@Transfer.Prog.models_empty q92.stage) q95 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ (fun i => q85 (q92.run i)) q96 (@Rep.reidx _ _ _ f q85 q86 q92) :);
                             have q134 := (Transfer.Prog.models_push _ (fun ρ => Flash ρ.1.2 → ℤ) (Notes p) _ s _ q93 q133 q94 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Flash ρ.1.1.2 → Prop) q15 _ w _ (fun i => q13 (q19.run
                             (q27.run (q57.run (q80.run (q84.run (q92.run i))))))) q134 (Rep.reidx (Rep.reidx q132 q84) q92) :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q131) _ q135 :);
                             have q137 := (@Transfer.Prog.models_push q92.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q122 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) (note f s w) (fun i =>
                             ⟨PUnit.unit, q2 (q12.run (q19.run (q27.run (q57.run (q80.run (q84.run (q92.run i)))))))⟩) (fun i => Recipe.filter (Step.solo (q85 (q92.run i)) (q93 i)) (q13 (q19.run (q27.run (q57.run (q80.run (q84.run
                             (q92.run i)))))))) q96 q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2) (Steps p) _ f _ (fun i => q85 (q92.run i)) q137 (@Rep.reidx _ _ _ f q85 q86 q92) :);
                             have q174 := (Transfer.Prog.models_push _ (fun ρ => Flash ρ.1.1.2 → Prop) q15 _ u _ (fun i => q20 (q27.run (q57.run (q80.run (q84.run (q92.run i)))))) q134 (Rep.reidx q173 q92) :);
                             have q175 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q172) _ q174 :); have q176 := (@Transfer.Prog.models_push q92.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2)
                             (fun ρ => Recipe ρ.1.1.2) q122 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q122
                             (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) (note f s w)) f) (note f s u) (fun i => ⟨⟨⟨PUnit.unit, q2 (q12.run (q19.run (q27.run (q57.run (q80.run (q84.run
                             (q92.run i)))))))⟩, Recipe.filter (Step.solo (q85 (q92.run i)) (q93 i)) (q13 (q19.run (q27.run (q57.run (q80.run (q84.run (q92.run i)))))))⟩, q85 (q92.run i)⟩) (fun i => Recipe.filter (Step.solo (q85
                             (q92.run i)) (q93 i)) (q20 (q27.run (q57.run (q80.run (q84.run (q92.run i))))))) q138 q175 :); have q211 := (Rep.reidx (@Rep.reidx _ q15 _ v _ (@Rep.reidx _ q15 _ v _
                             (@Rep.reidx _ q15 _ v q28 q29 q57) q80) q84) q92 :); have q212 := (Transfer.Prog.models_push _ (fun ρ => Flash ρ.1.1.2 → Prop) q15 _ v _ (fun i => q28 (q57.run (q80.run (q84.run (q92.run i))))) q134 q211 :);
                             have q213 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q210) _ q212 :); have q214 := (@Transfer.Prog.models_push q92.stage
                             ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) × Recipe ρ.1.1.2) (fun ρ => Recipe ρ.1.1.1.2) q122 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2)
                             (fun ρ => Recipe ρ.1.1.2) q122 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q122
                             (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) (note f s w)) f) (note f s u)) (note f s v) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q12.run (q19.run (q27.run (q57.run (q80.run (q84.run
                             (q92.run i)))))))⟩, Recipe.filter (Step.solo (q85 (q92.run i)) (q93 i)) (q13 (q19.run (q27.run (q57.run (q80.run (q84.run (q92.run i)))))))⟩, q85 (q92.run i)⟩, Recipe.filter (Step.solo (q85 (q92.run i)) (q93 i))
                             (q20 (q27.run (q57.run (q80.run (q84.run (q92.run i))))))⟩) (fun i => Recipe.filter (Step.solo (q85 (q92.run i)) (q93 i)) (q28 (q57.run (q80.run (q84.run (q92.run i)))))) q176 q213 :);
                             have q215 := (Transfer.Prog.tr_readProp _ (fun ρ => Recipe.table ρ.1.1.1.2 ρ.1.1.2 = Recipe.table ρ.1.2 ρ.1.1.2 + Recipe.table ρ.2 ρ.1.1.2) _ _ q214 :); have q218 := (fun (q216 : ShelfModel.Sample) => q0 (q58
                             (q80.run (q84.run (q92.run q216)))) (q81 (q84.run (q92.run q216))) (q85 (q92.run q216)) (q93 q216) :); (Transfer.doneBase q92.stage _ (Transfer.finish _ _ q215 q218) :) :); (Transfer.discharge _ _ (Arr (Fuels p)
                             (fixed ℤ)) _ _ q91 q220 :) :); (Transfer.discharge _ _ _ _ _ q83 q222 :) :); (Transfer.dischargeProof _ _ _ disj _ q79 q223 :) :); (Transfer.dischargeProof _ _ _ h _ q56 q224 :) :);
                             (Transfer.discharge _ _ q15 _ _ q26 q225 :) :); (Transfer.discharge _ _ q15 _ _ q18 q226 :) :); (Transfer.discharge _ _ q15 _ _ q11 q227 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q228 :)
                           exact Transfer.doneClose _ _ q230); rename_i qc0; clear p a f track rig qc0 s u v w h disj; intro p w u v h disj f s)
      exact Recipe.plus _ _ h disj
    ext x; apply (a.Z f).inc_injective
    simp [e]
  phase _ s t u j h := by
    have e : a.run (note f t u) f = (a.wave j).comp (a.run (note f s u) f) := by
      apply a.phase; (suffices q0 : ∀ {p : Stage} (u : Flash p → Prop) (t s : Flash p → ℤ) (j : ℤ), (∀ (b : Flash p), u b → t b = s b + j) → ∀ (f : Step p), Recipe.filter (Step.solo f t) u = Recipe.offset (Recipe.filter
                        (Step.solo f s) u) j from (by
                         set_option backward.isDefEq.respectTransparency false in
                         let q4 := GermKit.U.standard Type
                         let q13 := IPred (Fuels p)
                         let q87 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
                         have q96 := fun (q62 : ShelfModel.Stage) => have q94 := (fun (q63 : ShelfModel.Sample → Stage) (q64 : Rep q62 p q63) => have q91 := (fun (q65 : Reidx q62) (q66 : (i : ShelfModel.Sample) → Step (q63 (q65.run i)))
                           (q67 : Rep q65.stage f q66) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Fuels p) _ (fun i => Flash (q63 (q65.run i))) (@Transfer.Prog.models_empty q65.stage)
                           (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q65.stage) (@Rep.reidx q62 _ _ p q63 q64 q65))) :);
                           have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q68 (@Transfer.tr_std q65.stage Type ℤ) :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q69 :);
                           have q90 := (fun (q71 : Reidx q65.stage) (q72 : (i : ShelfModel.Sample) → Flash (q63 (q65.run (q71.run i))) → ℤ) (q73 : Rep q71.stage t q72) => have q74 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                           (fixed Stage) _ p _ (fun i => q63 (q65.run (q71.run i))) (@Transfer.Prog.models_empty q71.stage) (Rep.reidx (Rep.reidx q64 q65) q71) :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Flash ρ.2) _ _ q74 :);
                           have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Fuels p) _ (fun i => Flash (q63 (q65.run (q71.run i)))) (@Transfer.Prog.models_empty q71.stage) q75 :); have q77 := (Transfer.Prog.models_push _
                           (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q76 (@Transfer.tr_std q71.stage Type Prop) :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q77 :); have q89 := (fun
                           (q79 : Reidx q71.stage) (q80 : (i : ShelfModel.Sample) → Flash (q63 (q65.run (q71.run (q79.run i)))) → Prop) (q81 : Rep q79.stage u q80) => have q82 := (Rep.reidx (Rep.reidx (Rep.reidx q64 q65) q71) q79 :);
                           have q83 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q63 (q65.run (q71.run (q79.run i)))) (@Transfer.Prog.models_empty q79.stage) q82 :); have q84 := (Transfer.Prog.models_push _
                           (fun ρ => Step ρ.2) (Steps p) _ f _ (fun i => q66 (q71.run (q79.run i))) q83 (Rep.reidx (Rep.reidx q67 q71) q79) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Flash ρ.1.2 → ℤ) (Notes p) _ t _ (fun i =>
                           q72 (q79.run i)) q84 (Rep.reidx q73 q79) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Flash ρ.1.1.2 → Prop) q13 _ u _ q80 q85 q81 :); have q88 := (Transfer.Prog.fits _ (fun ρ => Recipe ρ.1.1.1.2)
                           (fun ρ => Recipe.filter (Step.solo ρ.1.1.2 ρ.1.2) ρ.2) _ q87 _ q86 (@Transfer.Prog.rep_readType _ _ _ _ _ q83) :); (Transfer.doneBase q79.stage _ q88 :) :); (Transfer.discharge _ _ q13 _ _ q78 q89 :) :);
                           (Transfer.discharge _ _ (Notes p) _ _ q70 q90 :) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q63 (@Transfer.Prog.models_empty q62) q64 :);
                           have q93 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q92 :); (Transfer.discharge _ _ _ _ _ q93 q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62 Type Stage) q94 :)
                         have q137 := fun (q104 : ShelfModel.Stage) => have q135 := (fun (q105 : ShelfModel.Sample → Stage) (q106 : Rep q104 p q105) => have q132 := (fun (q107 : Reidx q104) (q108 : (i : ShelfModel.Sample) → Step (q105
                           (q107.run i))) (q109 : Rep q107.stage f q108) => have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Fuels p) _ (fun i => Flash (q105 (q107.run i))) (@Transfer.Prog.models_empty q107.stage)
                           (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q107.stage) (@Rep.reidx q104 _ _ p q105 q106 q107))) :);
                           have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q110 (@Transfer.tr_std q107.stage Type ℤ) :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q111 :);
                           have q131 := (fun (q113 : Reidx q107.stage) (q114 : (i : ShelfModel.Sample) → Flash (q105 (q107.run (q113.run i))) → ℤ) (q115 : Rep q113.stage s q114) => have q116 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                           (fixed Stage) _ p _ (fun i => q105 (q107.run (q113.run i))) (@Transfer.Prog.models_empty q113.stage) (Rep.reidx (Rep.reidx q106 q107) q113) :); have q117 := (Transfer.Prog.rep_readType _ (fun ρ =>
                           Flash ρ.2) _ _ q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Fuels p) _ (fun i => Flash (q105 (q107.run (q113.run i)))) (@Transfer.Prog.models_empty q113.stage) q117 :);
                           have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q118 (@Transfer.tr_std q113.stage Type Prop) :); have q120 := (Transfer.Prog.rep_readType _ (fun ρ =>
                           ρ.1.2 → ρ.2) _ _ q119 :); have q130 := (fun (q121 : Reidx q113.stage) (q122 : (i : ShelfModel.Sample) → Flash (q105 (q107.run (q113.run (q121.run i)))) → Prop) (q123 : Rep q121.stage u q122) =>
                           have q124 := (Rep.reidx (Rep.reidx (Rep.reidx q106 q107) q113) q121 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q105 (q107.run (q113.run (q121.run i))))
                           (@Transfer.Prog.models_empty q121.stage) q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ (fun i => q108 (q113.run (q121.run i))) q125 (Rep.reidx
                           (Rep.reidx q109 q113) q121) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Flash ρ.1.2 → ℤ) (Notes p) _ s _ (fun i => q114 (q121.run i)) q126 (Rep.reidx q115 q121) :);
                           have q128 := (Transfer.Prog.models_push _ (fun ρ => Flash ρ.1.1.2 → Prop) q13 _ u _ q122 q127 q123 :); have q129 := (Transfer.Prog.fits _ (fun ρ => Recipe ρ.1.1.1.2) (fun ρ => Recipe.filter
                           (Step.solo ρ.1.1.2 ρ.1.2) ρ.2) _ q87 _ q128 (@Transfer.Prog.rep_readType _ _ _ _ _ q125) :); (Transfer.doneBase q121.stage _ q129 :) :); (Transfer.discharge _ _ q13 _ _ q120 q130 :) :); (Transfer.discharge _ _
                           (Notes p) _ _ q112 q131 :) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q105 (@Transfer.Prog.models_empty q104) q106 :); have q134 := (Transfer.Prog.rep_readType _ (fun ρ =>
                           Step ρ.2) _ _ q133 :); (Transfer.discharge _ _ _ _ _ q134 q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q104 Type Stage) q135 :)
                         have q161 := fun (q1 : ShelfModel.Stage) => have q159 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                           (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Flash ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Fuels p) _ (fun i => Flash (q2 i))
                           (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q7 (@Transfer.tr_std q1 Type Prop) :); have q9 := (Transfer.Prog.rep_readType _
                           (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q158 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Flash (q2 (q10.run i)) → Prop) (q12 : Rep q10.stage u q11) => have q14 := (Transfer.Prog.models_push _
                           (fun ρ => Type) q4 _ (Fuels p) _ (fun i => Flash (q2 (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _
                           (@Transfer.Prog.models_empty q10.stage) (@Rep.reidx q1 _ _ p q2 q3 q10))) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q14 (@Transfer.tr_std q10.stage Type ℤ) :);
                           have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q156 := (fun (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → Flash (q2 (q10.run (q17.run i))) → ℤ)
                           (q19 : Rep q17.stage t q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q10.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx
                           (Rep.reidx q3 q10) q17) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Flash ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Fuels p) _ (fun i => Flash (q2 (q10.run
                           (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q22 (@Transfer.tr_std q17.stage Type ℤ) :);
                           have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q154 := (fun (q25 : Reidx q17.stage) (q26 : (i : ShelfModel.Sample) → Flash (q2 (q10.run (q17.run (q25.run i)))) → ℤ)
                           (q27 : Rep q25.stage s q26) => have q152 := (fun (q28 : ShelfModel.Sample → ℤ) (q29 : Rep q25.stage j q28) => have q55 := (fun (q30 : NSA.Obj.El (Fuels p)) (q31 : Reidx q25.stage)
                           (q32 : (i : ShelfModel.Sample) → Flash (q2 (q10.run (q17.run (q25.run (q31.run i)))))) (q33 : Rep q31.stage q30 q32) => have q34 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q17) q25) q31 :);
                           have q35 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q10.run (q17.run (q25.run (q31.run i))))) (@Transfer.Prog.models_empty q31.stage) q34 :);
                           have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Flash ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Fuels p) _ (fun i => Flash (q2 (q10.run (q17.run (q25.run (q31.run i))))))
                           (@Transfer.Prog.models_empty q31.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q37 (@Transfer.tr_std q31.stage Type Prop) :);
                           have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (Fuels p) (fixed Prop)) _ u _ (fun i => q11 (q17.run (q25.run (q31.run i)))) q38 (@Rep.reidx _ q13 _ u _ (@Rep.reidx _ q13 _ u _
                           (@Rep.reidx _ q13 _ u q11 q12 q17) q25) q31) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Fuels p) _ q30 _ q32 q39 q33 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1
                           (Fuels p) (fixed Prop) u q30) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval u q30) _ (fun i => q11 (q17.run (q25.run (q31.run i))) (q32 i))
                           (@Transfer.Prog.models_empty q31.stage) q41 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q37
                           (@Transfer.tr_std q31.stage Type ℤ) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (Fuels p) (fixed ℤ)) _ t _ (fun i => q18 (q25.run (q31.run i))) q44 (Rep.reidx
                           (@Rep.reidx _ _ _ t q18 q19 q25) q31) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Fuels p) _ q30 _ q32 q45 q33 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Fuels p)
                           (fixed ℤ) t q30) _ q46 :); have q48 := (@instAddHy._proof_1 ℤ Int.instAdd (ieval s q30) j :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (Fuels p) (fixed ℤ)) _ s _ (fun i => q26
                           (q31.run i)) q44 (@Rep.reidx _ _ _ s q26 q27 q31) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Fuels p) _ q30 _ q32 q49 q33 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1
                           (Fuels p) (fixed ℤ) s q30) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (ieval s q30) _ (fun i => q26 (q31.run i) (q32 i)) (@Transfer.Prog.models_empty q31.stage) q51 :);
                           have q53 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ j _ (fun i => q28 (q31.run i)) q52 (Rep.reidx q29 q31) :); have q54 := (Transfer.tr_eq _ _ (ieval t q30) _ _ _ q47
                           (Transfer.Prog.rep_read _ _ _ _ _ q48 _ q53) :); (Transfer.tr_arrow (q30 ∈ u) _ _ _ q43 q54 :) :); have q56 := (Transfer.tr_all _ _ (fun b => b ∈ u → ieval t b = ieval s b + j) (fun i b => q11 (q17.run
                           (q25.run i)) b → q18 (q25.run i) b = q26 i b + q28 i) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx
                           (Rep.reidx q3 q10) q17) q25))) q55 :); have q151 := (fun (q57 : Reidx q25.stage) (q58 : ∀ (i : ShelfModel.Sample) (b : Flash (q2 (q10.run (q17.run (q25.run (q57.run i)))))), q11 (q17.run (q25.run
                           (q57.run i))) b → q18 (q25.run (q57.run i)) b = q26 (q57.run i) b + q28 (q57.run i)) => have q147 := (fun (q59 : Reidx q57.stage) (q60 : (i : ShelfModel.Sample) → Step (q2 (q10.run (q17.run (q25.run (q57.run
                           (q59.run i))))))) (q61 : Rep q59.stage f q60) => have q97 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q10.run (q17.run (q25.run (q57.run (q59.run i))))))
                           (@Transfer.Prog.models_empty q59.stage) (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q17) q25) q57) q59) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2)
                           (Steps p) _ f _ q60 q97 q61 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Flash ρ.1.2 → ℤ) (Notes p) _ t _ (fun i => q18 (q25.run (q57.run (q59.run i)))) q98 (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t _
                           (@Rep.reidx _ _ _ t q18 q19 q25) q57) q59) :); have q100 := (Rep.reidx (@Rep.reidx _ q13 _ u _ (@Rep.reidx _ q13 _ u _ (@Rep.reidx _ q13 _ u q11 q12 q17) q25) q57) q59 :); have q101 := (Transfer.Prog.models_push _
                           (fun ρ => Flash ρ.1.1.2 → Prop) q13 _ u _ (fun i => q11 (q17.run (q25.run (q57.run (q59.run i))))) q99 q100 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q96) _ q101 :);
                           have q103 := (@Transfer.Prog.models_push q59.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q87 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (note f t u) (fun i =>
                           ⟨PUnit.unit, q2 (q10.run (q17.run (q25.run (q57.run (q59.run i)))))⟩) (fun i => Recipe.filter (Step.solo (q60 i) (q18 (q25.run (q57.run (q59.run i))))) (q11 (q17.run (q25.run (q57.run (q59.run i)))))) q97 q102 :);
                           have q138 := (Transfer.Prog.models_push _ (fun ρ => Flash ρ.1.2 → ℤ) (Notes p) _ s _ (fun i => q26 (q57.run (q59.run i))) q98 (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s q26 q27 q57) q59) :);
                           have q139 := (Transfer.Prog.models_push _ (fun ρ => Flash ρ.1.1.2 → Prop) q13 _ u _ (fun i => q11 (q17.run (q25.run (q57.run (q59.run i))))) q138 q100 :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _
                           (Transfer.doneClose _ _ q137) _ q139 :); have q141 := (@Transfer.Prog.models_push q59.stage ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Recipe ρ.1.2) q87 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage)
                           (fun ρ => Recipe ρ.2) q87 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (note f t u)) (note f s u) (fun i => ⟨⟨PUnit.unit, q2 (q10.run (q17.run (q25.run (q57.run
                           (q59.run i)))))⟩, Recipe.filter (Step.solo (q60 i) (q18 (q25.run (q57.run (q59.run i))))) (q11 (q17.run (q25.run (q57.run (q59.run i)))))⟩) (fun i => Recipe.filter (Step.solo (q60 i) (q26 (q57.run (q59.run i))))
                           (q11 (q17.run (q25.run (q57.run (q59.run i)))))) q103 q140 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ j _ (fun i => q28 (q57.run (q59.run i))) q141 (Rep.reidx
                           (Rep.reidx q29 q57) q59) :); have q143 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.1.2 = Recipe.offset ρ.1.2 ρ.2) _ _ q142 :); have q145 := (fun (q144 : ShelfModel.Sample) => q0 _ _ _ _ (q58 (q59.run q144))
                           (q60 q144) :); (Transfer.doneBase q59.stage _ (Transfer.finish _ _ q143 q145) :) :); have q148 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q17) q25) q57 :); have q149 := (Transfer.Prog.models_push _
                           (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q10.run (q17.run (q25.run (q57.run i))))) (@Transfer.Prog.models_empty q57.stage) q148 :); have q150 := (Transfer.Prog.rep_readType _ (fun ρ =>
                           Step ρ.2) _ _ q149 :); (Transfer.discharge _ _ _ _ _ q150 q147 :) :); (Transfer.dischargeProof _ _ _ h _ q56 q151 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25.stage Type ℤ) q152 :) :);
                           (Transfer.discharge _ _ (Arr (Fuels p) (fixed ℤ)) _ _ q24 q154 :) :); (Transfer.discharge _ _ (Arr (Fuels p) (fixed ℤ)) _ _ q16 q156 :) :); (Transfer.discharge _ _ q13 _ _ q9 q158 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q159 :)
                         exact Transfer.doneClose _ _ q161); rename_i qc0; clear p a f track rig qc0 s t u j h; intro p u t s j h f)
      exact f.solo_phase _ _ h
    ext x; apply (a.Z f).inc_injective
    simp [e]
  momentum _ := a.momentum f

end Console
end OAI.NumberTheory.EllipticRank.Geo
