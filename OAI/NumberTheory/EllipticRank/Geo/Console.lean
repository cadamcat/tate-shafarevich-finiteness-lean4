-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Geo.Switch
public import OAI.NumberTheory.EllipticRank.Housing.Ready
public import OAI.NumberTheory.RankCircuits.HX.Image
public import OAI.NumberTheory.EllipticRank.Housing.Action

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

abbrev Chips (p : (fixed Stage)) : Type := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
abbrev GatesH (p : (fixed Stage)) : Type := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)

/-- Internal slot mask. -/
abbrev Window (p : (fixed Stage)) : Type := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
abbrev Ferries (p : (fixed Stage)) : Type := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)

def model (p : (fixed Stage)) : (fixed Env) := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Env) (fun ρ => Stage.e (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed Env) (by
                                                   (set_option backward.isDefEq.respectTransparency false in
                                                    have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                      (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ (fixed Env) _ q4
                                                      (@Transfer.tr_std q1 Type Env) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                                    exact Transfer.doneClose _ _ q8))
abbrev Hosts (e : (fixed Env)) : Type 1 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)
def host (p : (fixed Stage)) : Hosts (model p) := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Stock (Stage.e (delta% ρ.2)).d) (fun ρ => Stage.stock (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p))) (by
                                                      (set_option backward.isDefEq.respectTransparency false in
                                                       have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → Stage) (q7 : Rep q5 p q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                         (fixed Stage) _ p _ q6 (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ (fixed Env) _ q8
                                                         (@Transfer.tr_std q5 Type Env) :); (Transfer.doneBase q5 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Stage) q10 :)
                                                       have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                         (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q4 :);
                                                         have q14 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q2 i)) (@Transfer.Prog.models_empty q1) q13 :);
                                                         have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q14 :); have q16 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock (Stage.e ρ.2).d) (fun ρ =>
                                                         Stage.stock ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d)
                                                         (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p))) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q15 :); (Transfer.doneBase q1 _ q16 :) :);
                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q17 :)
                                                       exact Transfer.doneClose _ _ q19))

/-- Action hypotheses for veto on our design. -/
structure Console (p : (fixed Stage)) (V : C.Obj) where
  hostAction : Action (model p) (host p) V
  live (g : GatesH p) :
    (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) (fun ρ => Ready (Stage.e (delta% (delta% ρ.1).2)) (Stage.stock (delta% (delta% ρ.1).2)) (delta% (delta% ρ.1).2).L⁻¹ (delta% ρ.2)) (Transfer.Prog.push
      ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p))
      (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) g)) → (
                                    hostAction.gate (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) (fun ρ => Gates (delta% (delta% ρ.1).2)) (fun ρ => (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage)
                                      (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p))
                                      (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) g) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2))
                                      (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                                      (fixed Env) Transfer.Prog.empty (model p))) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p)) (host p))) (by
                                                        (set_option backward.isDefEq.respectTransparency false in
                                                         let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                                                         let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
                                                         have q19 := fun (q11 : ShelfModel.Stage) => have q17 := (fun (q12 : ShelfModel.Sample → Stage) (q13 : Rep q11 p q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                           (fixed Stage) _ p _ q12 (@Transfer.Prog.models_empty q11) q13 :); have q15 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ (fixed Env) _ q14
                                                           (@Transfer.tr_std q11 Type Env) :); (Transfer.doneBase q11 (Transfer.Prog.Fits ((_ : PUnit.{1}) × Stage) (fun ρ => Env) (fun ρ => Stage.e ρ.2) q7 (fixed Env)) q15 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type Stage) q17 :)
                                                         let q29 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p)
                                                         let q30 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q29
                                                         have q34 := fun (q22 : ShelfModel.Stage) => have q32 := (fun (q23 : ShelfModel.Sample → Stage) (q24 : Rep q22 p q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                           (fixed Stage) _ p _ q23 (@Transfer.Prog.models_empty q22) q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q19) _ q25 :);
                                                           have q27 := (@Transfer.Prog.models_push q22 (PUnit.{1}) (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p) (fun i => PUnit.unit) (fun i => Stage.e (q23 i))
                                                           (@Transfer.Prog.models_empty q22) q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q27 :); have q31 := (@Transfer.Prog.fits q22 ((_ : PUnit.{1}) × Stage)
                                                           (fun ρ => Stock (Stage.e ρ.2).d) (fun ρ => Stage.stock ρ.2) q7 q30 (fun i => ⟨PUnit.unit, q23 i⟩) q25 q28 :); (Transfer.doneBase q22 _ q31 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type Stage) q32 :)
                                                         have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q39 := (fun (q4 : Reidx q1)
                                                           (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i))) (q6 : Rep q4.stage g q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2
                                                           (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g
                                                           (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) q5 q9 q6 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q19) _ q9 :); have q21 := (Transfer.Prog.models_push _
                                                           (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q20 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _
                                                           (Transfer.doneClose _ _ q34) _ q9 :); have q36 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q30 q29 (host p) (fun i => ⟨PUnit.unit, Stage.e
                                                           (q2 (q4.run i))⟩) (fun i => Stage.stock (q2 (q4.run i))) q21 q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q36 :);
                                                           have q38 := (@Transfer.Prog.fits.{0, 0} q4.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage)
                                                           (fun ρ => Gates ρ.2) q8 q7 g) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Table ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ =>
                                                           Stock ρ.2.d) q30 q29 (host p))) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q10 q37 :); (Transfer.doneBase q4.stage _ q38 :) :); have q40 := (Transfer.Prog.models_push _
                                                           (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q40 :);
                                                           (Transfer.discharge _ _ _ _ _ q41 q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q42 :)
                                                         exact Transfer.doneClose _ _ q44)))).ker = ⊥
  length : V.dim = 1
  odd : (Hom.id V + Hom.id V).ker = ⊥

namespace Console

variable {p : (fixed Stage)} {V : C.Obj} (a : Console p V)

/-- Evaluate a scalar matrix. -/
def chip (u : Chips p) := a.hostAction.scalar (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar (delta% ρ.2)) (fun ρ => ChipScalar (delta% (delta% ρ.1).2)) (fun ρ => (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage)
  (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) u) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p)))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p)) (host p))) (by
                                                  (set_option backward.isDefEq.respectTransparency false in
                                                   let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                                                   let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7
                                                   have q19 := fun (q11 : ShelfModel.Stage) => have q17 := (fun (q12 : ShelfModel.Sample → Stage) (q13 : Rep q11 p q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                     (fixed Stage) _ p _ q12 (@Transfer.Prog.models_empty q11) q13 :); have q15 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ (fixed Env) _ q14
                                                     (@Transfer.tr_std q11 Type Env) :); (Transfer.doneBase q11 (Transfer.Prog.Fits ((_ : PUnit.{1}) × Stage) (fun ρ => Env) (fun ρ => Stage.e ρ.2) q7 (fixed Env)) q15 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type Stage) q17 :)
                                                   let q29 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p)
                                                   let q30 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q29
                                                   have q34 := fun (q22 : ShelfModel.Stage) => have q32 := (fun (q23 : ShelfModel.Sample → Stage) (q24 : Rep q22 p q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                     (fixed Stage) _ p _ q23 (@Transfer.Prog.models_empty q22) q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q19) _ q25 :);
                                                     have q27 := (@Transfer.Prog.models_push q22 (PUnit.{1}) (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p) (fun i => PUnit.unit) (fun i => Stage.e (q23 i))
                                                     (@Transfer.Prog.models_empty q22) q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q27 :); have q31 := (@Transfer.Prog.fits q22 ((_ : PUnit.{1}) × Stage)
                                                     (fun ρ => Stock (Stage.e ρ.2).d) (fun ρ => Stage.stock ρ.2) q7 q30 (fun i => ⟨PUnit.unit, q23 i⟩) q25 q28 :); (Transfer.doneBase q22 _ q31 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type Stage) q32 :)
                                                   have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q39 := (fun (q4 : Reidx q1)
                                                     (q5 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run i))) (q6 : Rep q4.stage u q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2
                                                     (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 u
                                                     (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) q5 q9 q6 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q19) _ q9 :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q20 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _
                                                     (Transfer.doneClose _ _ q34) _ q9 :); have q36 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q30 q29 (host p) (fun i => ⟨PUnit.unit, Stage.e (q2
                                                     (q4.run i))⟩) (fun i => Stage.stock (q2 (q4.run i))) q21 q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q36 :);
                                                     have q38 := (@Transfer.Prog.fits.{0, 0} q4.stage ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage)
                                                     (fun ρ => ChipScalar ρ.2) q8 q7 u) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Scalar ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ =>
                                                     Stock ρ.2.d) q30 q29 (host p))) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q10 q37 :); (Transfer.doneBase q4.stage _ q38 :) :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q40 :);
                                                     (Transfer.discharge _ _ _ _ _ q41 q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q42 :)
                                                   exact Transfer.doneClose _ _ q44)))

/-- Evaluate a gate table. -/
def play (g : GatesH p) := a.hostAction.gate (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) (fun ρ => Gates (delta% (delta% ρ.1).2)) (fun ρ => (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ =>
  Gates (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p) g) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
  (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p))) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
  (fixed Env) Transfer.Prog.empty (model p)) (host p))) (by
                                                 (set_option backward.isDefEq.respectTransparency false in
                                                  let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                                                  let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
                                                  have q19 := fun (q11 : ShelfModel.Stage) => have q17 := (fun (q12 : ShelfModel.Sample → Stage) (q13 : Rep q11 p q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                    (fixed Stage) _ p _ q12 (@Transfer.Prog.models_empty q11) q13 :); have q15 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ (fixed Env) _ q14
                                                    (@Transfer.tr_std q11 Type Env) :); (Transfer.doneBase q11 (Transfer.Prog.Fits ((_ : PUnit.{1}) × Stage) (fun ρ => Env) (fun ρ => Stage.e ρ.2) q7 (fixed Env)) q15 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type Stage) q17 :)
                                                  let q29 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p)
                                                  let q30 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q29
                                                  have q34 := fun (q22 : ShelfModel.Stage) => have q32 := (fun (q23 : ShelfModel.Sample → Stage) (q24 : Rep q22 p q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                    (fixed Stage) _ p _ q23 (@Transfer.Prog.models_empty q22) q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q19) _ q25 :);
                                                    have q27 := (@Transfer.Prog.models_push q22 (PUnit.{1}) (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p) (fun i => PUnit.unit) (fun i => Stage.e (q23 i))
                                                    (@Transfer.Prog.models_empty q22) q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q27 :); have q31 := (@Transfer.Prog.fits q22 ((_ : PUnit.{1}) × Stage)
                                                    (fun ρ => Stock (Stage.e ρ.2).d) (fun ρ => Stage.stock ρ.2) q7 q30 (fun i => ⟨PUnit.unit, q23 i⟩) q25 q28 :); (Transfer.doneBase q22 _ q31 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type Stage) q32 :)
                                                  have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q39 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2
                                                    (q4.run i))) (q6 : Rep q4.stage g q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                                    (Rep.reidx q3 q4) :); have q10 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) q5 q9 q6 :);
                                                    have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q19) _ q9 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q2
                                                    (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q20 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q34) _ q9 :);
                                                    have q36 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q30 q29 (host p) (fun i => ⟨PUnit.unit, Stage.e (q2 (q4.run i))⟩) (fun i => Stage.stock (q2
                                                    (q4.run i))) q21 q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q36 :); have q38 := (@Transfer.Prog.fits.{0, 0} q4.stage
                                                    ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g) (Transfer.Prog.readType
                                                    ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Table ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q30 q29 (host p))) (fun i => ⟨⟨PUnit.unit, q2
                                                    (q4.run i)⟩, q5 i⟩) q10 q37 :); (Transfer.doneBase q4.stage _ q38 :) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                                    (@Transfer.Prog.models_empty q1) q3 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q40 :); (Transfer.discharge _ _ _ _ _ q41 q39 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q42 :)
                                                  exact Transfer.doneClose _ _ q44)))

theorem legal_chip : Legal a.chip := by unfold chip; exact fun I => plot_fun fun J r x a_1 => Plot.app (a.hostAction.legal_scalar J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2)
  (fun ρ => ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) J) ‹Plot x›))
theorem legal_play : Legal a.play := by unfold play; exact fun I => plot_fun fun J r x a_1 => Plot.app (a.hostAction.legal_gate J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2)
  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) J) ‹Plot x›))

variable {u v w : Chips p} {f g h : GatesH p}

theorem ready (g : GatesH p) (e : (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) (fun ρ => Ready (Stage.e (delta% (delta% ρ.1).2)) (Stage.stock (delta% (delta% ρ.1).2)) (delta% (delta% ρ.1).2).L⁻¹ (delta% ρ.2))
  (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) g))) :
    (a.play g).ker = ⊥ := a.live g e

theorem chip_identity (e : (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar (delta% ρ.2)) (fun ρ => (delta% ρ.2) = Stock.identity (Stage.stock (delta% (delta% ρ.1).2))) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage)
  (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) u))) : a.chip u = Hom.id V := by
  unfold chip
  rw [←a.hostAction.identity]
  congr 1
  (suffices q0 : ∀ {x9 : Stage}, ∀ {x10 : ChipScalar x9}, (x10 = Stock.identity (Stage.stock x9)) → @Eq (Stock.Scalar (Stage.stock x9)) x10 (Stock.identity (Stage.stock x9)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q25 := fun (q18 : ShelfModel.Stage) => have q23 := (fun (q19 : ShelfModel.Sample → Stage) (q20 : Rep q18 p q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q19
        (@Transfer.Prog.models_empty q18) q20 :); have q22 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ (fixed Env) _ q21 (@Transfer.tr_std q18 Type Env) :); (Transfer.doneBase q18 _ q22 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type Stage) q23 :)
      let q33 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p)
      let q34 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q33
      have q41 := fun (q29 : ShelfModel.Stage) => have q39 := (fun (q30 : ShelfModel.Sample → Stage) (q31 : Rep q29 p q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q30
        (@Transfer.Prog.models_empty q29) q31 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q25) _ q32 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e
        (q30 i)) (@Transfer.Prog.models_empty q29) q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q36 :); have q38 := (@Transfer.Prog.fits q29 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock (Stage.e ρ.2).d)
        (fun ρ => Stage.stock ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) q34 (fun i => ⟨PUnit.unit, q30 i⟩) q32 q37 :); (Transfer.doneBase q29 _ q38 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 Type Stage) q39 :)
      let q45 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Scalar ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q34 q33 (host p))
      have q53 := fun (q12 : ShelfModel.Stage) => have q51 := (fun (q13 : ShelfModel.Sample → Stage) (q14 : Rep q12 p q13) => have q48 := (fun (q15 : Reidx q12) (q16 : (i : ShelfModel.Sample) → ChipScalar (q13 (q15.run i)))
        (q17 : Rep q15.stage u q16) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q13 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q14 q15) :);
        have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q25) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q13 (q15.run i)))
        (@Transfer.Prog.models_empty q15.stage) q27 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q26 :); have q43 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Env) (fun ρ =>
        Stock ρ.2.d) q34 q33 (host p) (fun i => ⟨PUnit.unit, Stage.e (q13 (q15.run i))⟩) (fun i => Stage.stock (q13 (q15.run i))) q28 q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q43 :);
        have q46 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
        (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) u (fun i => ⟨PUnit.unit, q13 (q15.run i)⟩) q16 q26 q17 :); have q47 := (@Transfer.Prog.fits q15.stage
        ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ =>
        ChipScalar ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) u) q45 (fun i => ⟨⟨PUnit.unit, q13
        (q15.run i)⟩, q16 i⟩) q46 q44 :); (Transfer.doneBase q15.stage _ q47 :) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q13 (@Transfer.Prog.models_empty q12) q14 :);
        have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q49 :); (Transfer.discharge _ _ _ _ _ q50 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type Stage) q51 :)
      have q69 := fun (q55 : ShelfModel.Stage) => have q67 := (fun (q56 : ShelfModel.Sample → Env) (q57 : Rep q55 (model p) q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ q56
        (@Transfer.Prog.models_empty q55) q57 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q58 :); have q66 := (fun (q60 : Reidx q55) (q61 : (i : ShelfModel.Sample) → Stock (q56 (q60.run i)).d)
        (q62 : Rep q60.stage (host p) q61) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => q56 (q60.run i)) (@Transfer.Prog.models_empty q60.stage) (Rep.reidx q57 q60) :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q34 _ (host p) _ q61 q63 q62 :); have q65 := (Transfer.Prog.fits _ (fun ρ => Stock.Scalar ρ.2) (fun ρ => Stock.identity ρ.2) _ q45 _ q64
        (@Transfer.Prog.rep_readType _ _ _ _ _ q64) :); (Transfer.doneBase q60.stage _ q65 :) :); (Transfer.discharge _ _ _ _ _ q59 q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55 Type Env) q67 :)
      have q84 := fun (q1 : ShelfModel.Stage) => have q82 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q79 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run i)))
        (q6 : Rep q4.stage u q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q8 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
        (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) u (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) q5 q7 q6 :); have q9 := (@Transfer.Prog.tr_readProp q4.stage
        ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ρ.2 = Stock.identity (Stage.stock ρ.1.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ =>
        ChipScalar ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) u) (fun i => ⟨⟨PUnit.unit, q2
        (q4.run i)⟩, q5 i⟩) q8 :); have q78 := (fun (q10 : Reidx q4.stage) (q11 : ∀ (i : ShelfModel.Sample), q5 (q10.run i) = Stock.identity (Stage.stock (q2 (q4.run (q10.run i))))) => have q54 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q53) _ (@Transfer.Prog.models_push _ _ _ _ _ u _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx q3 q4) q10))
        (@Rep.reidx _ _ _ u q5 q6 q10)) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
        have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q25) _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q2 (q4.run (q10.run i))))
        (@Transfer.Prog.models_empty q10.stage) q71 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q70 :); have q74 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Env) (fun ρ =>
        Stock ρ.2.d) q34 q33 (host p) (fun i => ⟨PUnit.unit, Stage.e (q2 (q4.run (q10.run i)))⟩) (fun i => Stage.stock (q2 (q4.run (q10.run i)))) q72 q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q69) _ q74 :); have q77 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q54 q75) (fun (q76 : ShelfModel.Sample) => q0 (q11 q76)) :); (Transfer.doneBase q10.stage _ q77 :) :);
        (Transfer.dischargeProof _ _ _ e _ q9 q78 :) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ChipScalar ρ.2) _ _ q80 :); (Transfer.discharge _ _ _ _ _ q81 q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q82 :)
      exact Transfer.doneClose _ _ q84); clear p a u chip_identity e; intro p u e); exact e

theorem chip_mul (e : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar (delta% ρ.2)) × ChipScalar (delta% (delta% ρ.1).2)) × ChipScalar (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Scalar (Stage.stock
  (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2) ∧ Scalar (Stage.stock (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% ρ.1).2) ∧ (delta% ρ.2) = Stock.mul (Stage.stock
  (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar (delta% ρ.2)) × ChipScalar (delta% (delta% ρ.1).2)) (fun ρ =>
  ChipScalar (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar (delta% ρ.2)) (fun ρ => ChipScalar (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) u) v) w))) :
    a.chip w = (a.chip u).comp (a.chip v) := by
  unfold chip
  rw [←a.hostAction.mul]
  · congr 1
    (suffices q0 : ∀ {x11 : Stage}, ∀ {x12 : ChipScalar x11}, ∀ {x13 : ChipScalar x11}, ∀ {x14 : ChipScalar x11}, (Scalar (Stage.stock x11) x12 ∧ Scalar (Stage.stock x11) x13 ∧ x14 = Stock.mul (Stage.stock x11) x12 x13) → @Eq (Stock.Scalar
       (Stage.stock x11)) x14 (Stock.mul (Stage.stock x11) x12 x13) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Stage
        let q8 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p
        let q9 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8
        let q20 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q9 q8 u
        let q40 := fixed Env
        have q44 := fun (q36 : ShelfModel.Stage) => have q42 := (fun (q37 : ShelfModel.Sample → Stage) (q38 : Rep q36 p q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q37 (@Transfer.Prog.models_empty q36) q38 :);
          have q41 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ q40 _ q39 (@Transfer.tr_std q36 Type Env) :); (Transfer.doneBase q36 _ q41 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 Type Stage) q42 :)
        let q51 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) q40 Transfer.Prog.empty (model p)
        let q52 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q51
        have q59 := fun (q47 : ShelfModel.Stage) => have q57 := (fun (q48 : ShelfModel.Sample → Stage) (q49 : Rep q47 p q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q48 (@Transfer.Prog.models_empty q47) q49 :);
          have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q44) _ q50 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Env) q40 _ (model p) _ (fun i => Stage.e (q48 i)) (@Transfer.Prog.models_empty q47) q53 :);
          have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q54 :); have q56 := (@Transfer.Prog.fits q47 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock (Stage.e ρ.2).d) (fun ρ => Stage.stock ρ.2) q8 q52 (fun i =>
          ⟨PUnit.unit, q48 i⟩) q50 q55 :); (Transfer.doneBase q47 _ q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 Type Stage) q57 :)
        let q63 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Scalar ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q52 q51 (host p))
        have q68 := fun (q26 : ShelfModel.Stage) => have q66 := (fun (q27 : ShelfModel.Sample → Stage) (q28 : Rep q26 p q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q27 (@Transfer.Prog.models_empty q26) q28 :);
          have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q29 :); have q65 := (fun (q31 : Reidx q26) (q32 : (i : ShelfModel.Sample) → ChipScalar (q27 (q31.run i))) (q33 : Rep q31.stage w q32) =>
          have q34 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q27 (q31.run i)) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx q28 q31) :); have q35 := (@Transfer.Prog.models_push q31.stage
          ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q9 q8 w (fun i => ⟨PUnit.unit, q27 (q31.run i)⟩) q32 q34 q33 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q44) _ q34 :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => Env) q40 _ (model p) _ (fun i => Stage.e (q27 (q31.run i))) (@Transfer.Prog.models_empty q31.stage) q45 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q59) _ q34 :); have q61 := (@Transfer.Prog.models_push q31.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q52 q51 (host p) (fun i => ⟨PUnit.unit, Stage.e (q27 (q31.run i))⟩) (fun i => Stage.stock (q27
          (q31.run i))) q46 q60 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q61 :); have q64 := (@Transfer.Prog.fits q31.stage ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2)
          (fun ρ => ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q9 q8 w) q63 (fun i => ⟨⟨PUnit.unit, q27 (q31.run i)⟩, q32 i⟩) q35 q62 :); (Transfer.doneBase q31.stage _ q64 :) :);
          (Transfer.discharge _ _ _ _ _ q30 q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type Stage) q66 :)
        have q103 := fun (q84 : ShelfModel.Stage) => have q101 := (fun (q85 : ShelfModel.Sample → Stage) (q86 : Rep q84 p q85) => have q87 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q85
          (@Transfer.Prog.models_empty q84) q86 :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q87 :); have q100 := (fun (q89 : Reidx q84) (q90 : (i : ShelfModel.Sample) → ChipScalar (q85 (q89.run i)))
          (q91 : Rep q89.stage u q90) => have q92 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q85 (q89.run i)) (@Transfer.Prog.models_empty q89.stage) (Rep.reidx q86 q89) :);
          have q93 := (@Transfer.Prog.models_push q89.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q9 q8 u (fun i => ⟨PUnit.unit, q85 (q89.run i)⟩) q90 q92 q91 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q44) _ q92 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Env) q40 _ (model p) _ (fun i => Stage.e (q85 (q89.run i))) (@Transfer.Prog.models_empty q89.stage) q94 :);
          have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ q92 :); have q97 := (@Transfer.Prog.models_push q89.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q52 q51 (host p) (fun i => ⟨PUnit.unit, Stage.e
          (q85 (q89.run i))⟩) (fun i => Stage.stock (q85 (q89.run i))) q95 q96 :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q97 :); have q99 := (@Transfer.Prog.fits q89.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => ρ.2) q20 q63 (fun i => ⟨⟨PUnit.unit, q85 (q89.run i)⟩, q90 i⟩) q93 q98 :); (Transfer.doneBase q89.stage _ q99 :) :);
          (Transfer.discharge _ _ _ _ _ q88 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q84 Type Stage) q101 :)
        have q104 := Transfer.doneClose _ _ q103
        let q105 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => ρ.2) q20 q63 q104
        let q112 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q9 q8 v
        have q132 := fun (q113 : ShelfModel.Stage) => have q130 := (fun (q114 : ShelfModel.Sample → Stage) (q115 : Rep q113 p q114) => have q116 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q114
          (@Transfer.Prog.models_empty q113) q115 :); have q117 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q116 :); have q129 := (fun (q118 : Reidx q113) (q119 : (i : ShelfModel.Sample) → ChipScalar (q114 (q118.run i)))
          (q120 : Rep q118.stage v q119) => have q121 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q114 (q118.run i)) (@Transfer.Prog.models_empty q118.stage) (Rep.reidx q115 q118) :);
          have q122 := (@Transfer.Prog.models_push q118.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q9 q8 v (fun i => ⟨PUnit.unit, q114 (q118.run i)⟩) q119 q121 q120 :); have q123 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q44) _ q121 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Env) q40 _ (model p) _ (fun i => Stage.e (q114 (q118.run i))) (@Transfer.Prog.models_empty q118.stage) q123 :);
          have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ q121 :); have q126 := (@Transfer.Prog.models_push q118.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q52 q51 (host p) (fun i =>
          ⟨PUnit.unit, Stage.e (q114 (q118.run i))⟩) (fun i => Stage.stock (q114 (q118.run i))) q124 q125 :); have q127 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q126 :); have q128 := (@Transfer.Prog.fits q118.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => ρ.2) q112 q63 (fun i => ⟨⟨PUnit.unit, q114 (q118.run i)⟩, q119 i⟩) q122 q127 :); (Transfer.doneBase q118.stage _ q128 :) :);
          (Transfer.discharge _ _ _ _ _ q117 q129 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q113 Type Stage) q130 :)
        have q133 := Transfer.doneClose _ _ q132
        let q134 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => ρ.2) q112 q63 q133
        have q146 := fun (q70 : ShelfModel.Stage) => have q144 := (fun (q71 : ShelfModel.Sample → Env) (q72 : Rep q70 (model p) q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Env) q40 _ (model p) _ q71
          (@Transfer.Prog.models_empty q70) q72 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q73 :); have q143 := (fun (q75 : Reidx q70) (q76 : (i : ShelfModel.Sample) → Stock (q71 (q75.run i)).d)
          (q77 : Rep q75.stage (host p) q76) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Env) q40 _ (model p) _ (fun i => q71 (q75.run i)) (@Transfer.Prog.models_empty q75.stage) (Rep.reidx q72 q75) :);
          have q79 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q52 _ (host p) _ q76 q78 q77 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q79 :); have q142 := (fun (q81 : Reidx q75.stage)
          (q82 : (i : ShelfModel.Sample) → Stock.Scalar (q76 (q81.run i))) (q83 : Rep q81.stage q105 q82) => have q106 := (Transfer.Prog.models_push _ (fun ρ => Env) q40 _ (model p) _ (fun i => q71 (q75.run (q81.run i)))
          (@Transfer.Prog.models_empty q81.stage) (Rep.reidx (Rep.reidx q72 q75) q81) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q52 _ (host p) _ (fun i => q76 (q81.run i)) q106 (Rep.reidx q77 q81) :);
          have q108 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q107 :); have q141 := (fun (q109 : Reidx q81.stage) (q110 : (i : ShelfModel.Sample) → Stock.Scalar (q76 (q81.run (q109.run i))))
          (q111 : Rep q109.stage q134 q110) => have q135 := (Rep.reidx (Rep.reidx (Rep.reidx q72 q75) q81) q109 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Env) q40 _ (model p) _ (fun i => q71 (q75.run (q81.run (q109.run i))))
          (@Transfer.Prog.models_empty q109.stage) q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q52 _ (host p) _ (fun i => q76 (q81.run (q109.run i))) q136 (@Rep.reidx _ q52 _ _ _ (Rep.reidx q77 q81) q109) :);
          have q138 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.2) q63 _ q105 _ (fun i => q82 (q109.run i)) q137 (Rep.reidx q83 q109) :); have q139 := (Transfer.Prog.models_push _ (fun ρ =>
          Stock.Scalar ρ.1.2) q63 _ q134 _ q110 q138 q111 :); have q140 := (Transfer.Prog.fits _ (fun ρ => Stock.Scalar ρ.1.1.2) (fun ρ => Stock.mul ρ.1.1.2 ρ.1.2 ρ.2) _ q63 _ q139 (@Transfer.Prog.rep_readType _ _ _ _ _ q137) :);
          (Transfer.doneBase q109.stage _ q140 :) :); (Transfer.discharge _ _ _ _ _ q108 q141 :) :); (Transfer.discharge _ _ _ _ _ q80 q142 :) :); (Transfer.discharge _ _ _ _ _ q74 q143 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 Type Env) q144 :)
        have q168 := fun (q1 : ShelfModel.Stage) => have q166 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q163 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → ChipScalar (q2 (q5.run i)))
          (q7 : Rep q5.stage u q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.rep_readType _
          (fun ρ => ChipScalar ρ.2) _ _ q10 :); have q162 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → ChipScalar (q2 (q5.run (q12.run i)))) (q14 : Rep q12.stage v q13) => have q159 := (fun (q15 : Reidx q12.stage)
          (q16 : (i : ShelfModel.Sample) → ChipScalar (q2 (q5.run (q12.run (q15.run i))))) (q17 : Rep q15.stage w q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run (q15.run i))))
          (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q15) :); have q19 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q9 q8 u (fun i => ⟨PUnit.unit, q2
          (q5.run (q12.run (q15.run i)))⟩) (fun i => q6 (q12.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q7 q12) q15) :); have q21 := (@Transfer.Prog.models_push q15.stage ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ =>
          ChipScalar ρ.1.2) q9 q20 v (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run (q15.run i)))⟩, q6 (q12.run (q15.run i))⟩) (fun i => q13 (q15.run i)) q19 (Rep.reidx q14 q15) :); have q22 := (@Transfer.Prog.models_push q15.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q9 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q9 q20 v) w (fun i =>
          ⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q15.run i)))⟩, q6 (q12.run (q15.run i))⟩, q13 (q15.run i)⟩) q16 q21 q17 :); have q23 := (@Transfer.Prog.tr_readProp q15.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) × ChipScalar ρ.1.1.2) (fun ρ => Scalar (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ ρ.2 = Stock.mul
          (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ρ.1.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q9 (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q9 q20 v) w) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q15.run i)))⟩, q6 (q12.run (q15.run i))⟩, q13 (q15.run i)⟩, q16 i⟩) q22 :); have q158 := (fun
          (q24 : Reidx q15.stage) (q25 : ∀ (i : ShelfModel.Sample), Scalar (Stage.stock (q2 (q5.run (q12.run (q15.run (q24.run i)))))) (q6 (q12.run (q15.run (q24.run i)))) ∧ Scalar (Stage.stock (q2 (q5.run (q12.run (q15.run (q24.run i))))))
          (q13 (q15.run (q24.run i))) ∧ q16 (q24.run i) = Stock.mul (Stage.stock (q2 (q5.run (q12.run (q15.run (q24.run i)))))) (q6 (q12.run (q15.run (q24.run i)))) (q13 (q15.run (q24.run i)))) =>
          have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q68) _ (@Transfer.Prog.models_push _ _ _ q9 q8 w _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q15) q24)) (@Rep.reidx _ q9 _ w q16 q17 q24)) :); have q147 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q44) _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q15) q24)) :); have q148 := (Transfer.Prog.models_push _ (fun ρ => Env) q40 _ (model p) _
          (fun i => Stage.e (q2 (q5.run (q12.run (q15.run (q24.run i)))))) (@Transfer.Prog.models_empty q24.stage) q147 :); have q149 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q15) q24)) :); have q150 := (@Transfer.Prog.models_push q24.stage ((_ : PUnit.{1}) × Env)
          (fun ρ => Stock ρ.2.d) q52 q51 (host p) (fun i => ⟨PUnit.unit, Stage.e (q2 (q5.run (q12.run (q15.run (q24.run i)))))⟩) (fun i => Stage.stock (q2 (q5.run (q12.run (q15.run (q24.run i)))))) q148 q149 :);
          have q151 := (Transfer.Prog.rep_read _ _ _ _ _ q104 _ (@Transfer.Prog.models_push _ _ _ q9 q8 u _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q5) q12) q15) q24)) (@Rep.reidx _ q9 _ u _ (Rep.reidx (Rep.reidx q7 q12) q15) q24)) :); have q152 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.2) q63 _ q105 _ (fun i => q6 (q12.run (q15.run
          (q24.run i)))) q150 q151 :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _ q133 _ (@Transfer.Prog.models_push _ _ _ q9 q8 v _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q24.stage)
          (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q15) q24)) (@Rep.reidx _ q9 _ v _ (Rep.reidx q14 q15) q24)) :); have q154 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.1.2) q63 _ q134 _ (fun i => q13
          (q15.run (q24.run i))) q152 q153 :); have q155 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q146) _ q154 :); have q157 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q69 q155) (fun
          (q156 : ShelfModel.Sample) => q0 (q25 q156)) :); (Transfer.doneBase q24.stage _ q157 :) :); (Transfer.dischargeProof _ _ _ e _ q23 q158 :) :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2
          (q5.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :); have q161 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q160 :); (Transfer.discharge _ _ _ _ _ q161 q159 :) :);
          (Transfer.discharge _ _ _ _ _ q11 q162 :) :); have q164 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q165 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ChipScalar ρ.2) _ _ q164 :); (Transfer.discharge _ _ _ _ _ q165 q163 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q166 :)
        exact Transfer.doneClose _ _ q168); clear p a u v w chip_mul e; intro p u v w e); exact e.2.2
  · (suffices q0 : ∀ {p : Stage} {u v w : ChipScalar p}, Scalar (Stage.stock p) u ∧ Scalar (Stage.stock p) v ∧ w = Stock.mul (Stage.stock p) u v → Scalar (Stage.stock p) u from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
        let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7
        let q19 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 u
        have q32 := fun (q25 : ShelfModel.Stage) => have q30 := (fun (q26 : ShelfModel.Sample → Stage) (q27 : Rep q25 p q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q26
          (@Transfer.Prog.models_empty q25) q27 :); have q29 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ (fixed Env) _ q28 (@Transfer.tr_std q25 Type Env) :); (Transfer.doneBase q25 _ q29 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type Stage) q30 :)
        let q39 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p)
        let q40 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q39
        have q47 := fun (q35 : ShelfModel.Stage) => have q45 := (fun (q36 : ShelfModel.Sample → Stage) (q37 : Rep q35 p q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q36
          (@Transfer.Prog.models_empty q35) q37 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q38 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e
          (q36 i)) (@Transfer.Prog.models_empty q35) q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q42 :); have q44 := (@Transfer.Prog.fits q35 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock (Stage.e ρ.2).d)
          (fun ρ => Stage.stock ρ.2) q7 q40 (fun i => ⟨PUnit.unit, q36 i⟩) q38 q43 :); (Transfer.doneBase q35 _ q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type Stage) q45 :)
        let q65 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Scalar ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40 q39 (host p))
        have q70 := fun (q50 : ShelfModel.Stage) => have q68 := (fun (q51 : ShelfModel.Sample → Stage) (q52 : Rep q50 p q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q51
          (@Transfer.Prog.models_empty q50) q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q53 :); have q67 := (fun (q55 : Reidx q50) (q56 : (i : ShelfModel.Sample) → ChipScalar (q51 (q55.run i)))
          (q57 : Rep q55.stage u q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q51 (q55.run i)) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q52 q55) :);
          have q59 := (@Transfer.Prog.models_push q55.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 u (fun i => ⟨PUnit.unit, q51 (q55.run i)⟩) q56 q58 q57 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q32) _ q58 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q51 (q55.run i))) (@Transfer.Prog.models_empty q55.stage) q60 :);
          have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ q58 :); have q63 := (@Transfer.Prog.models_push q55.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40 q39 (host p) (fun i => ⟨PUnit.unit, Stage.e
          (q51 (q55.run i))⟩) (fun i => Stage.stock (q51 (q55.run i))) q61 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q63 :); have q66 := (@Transfer.Prog.fits q55.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => ρ.2) q19 q65 (fun i => ⟨⟨PUnit.unit, q51 (q55.run i)⟩, q56 i⟩) q59 q64 :); (Transfer.doneBase q55.stage _ q66 :) :);
          (Transfer.discharge _ _ _ _ _ q54 q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 Type Stage) q68 :)
        have q72 := Transfer.doneClose _ _ q70
        have q87 := fun (q1 : ShelfModel.Stage) => have q85 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q82 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run i)))
          (q6 : Rep q4.stage u q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
          have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q9 :); have q81 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage v q12) =>
          have q78 := (fun (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run (q11.run (q14.run i))))) (q16 : Rep q14.stage w q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _
          (fun i => q2 (q4.run (q11.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) :); have q18 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Stage) (fun ρ =>
          ChipScalar ρ.2) q8 q7 u (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run i)))⟩) (fun i => q5 (q11.run (q14.run i))) q17 (Rep.reidx (Rep.reidx q6 q11) q14) :); have q20 := (@Transfer.Prog.models_push q14.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q8 q19 v (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run i)))⟩, q5 (q11.run (q14.run i))⟩) (fun i => q12 (q14.run i)) q18 (Rep.reidx q13 q14) :);
          have q21 := (@Transfer.Prog.models_push q14.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2)
          (fun ρ => ChipScalar ρ.1.2) q8 q19 v) w (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run i)))⟩, q5 (q11.run (q14.run i))⟩, q12 (q14.run i)⟩) q15 q20 q16 :); have q22 := (@Transfer.Prog.tr_readProp q14.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) × ChipScalar ρ.1.1.2) (fun ρ => Scalar (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ ρ.2 = Stock.mul
          (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ρ.1.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q8 (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q8 q19 v) w) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run i)))⟩, q5 (q11.run (q14.run i))⟩, q12 (q14.run i)⟩, q15 i⟩) q21 :); have q77 := (fun
          (q23 : Reidx q14.stage) (q24 : ∀ (i : ShelfModel.Sample), Scalar (Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i)))))) (q5 (q11.run (q14.run (q23.run i)))) ∧ Scalar (Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i))))))
          (q12 (q14.run (q23.run i))) ∧ q15 (q23.run i) = Stock.mul (Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i)))))) (q5 (q11.run (q14.run (q23.run i)))) (q12 (q14.run (q23.run i)))) =>
          have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q11) q14) q23)) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q2 (q4.run (q11.run (q14.run (q23.run i))))))
          (@Transfer.Prog.models_empty q23.stage) q33 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q23.stage)
          (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q23)) :); have q49 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40 q39 (host p) (fun i => ⟨PUnit.unit, Stage.e (q2
          (q4.run (q11.run (q14.run (q23.run i)))))⟩) (fun i => Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i)))))) q34 q48 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q70) _
          (@Transfer.Prog.models_push _ _ _ q8 q7 u _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q23))
          (@Rep.reidx _ q8 _ u _ (Rep.reidx (Rep.reidx q6 q11) q14) q23)) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.2) q65 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ =>
          ChipScalar ρ.1.2) (fun ρ => ρ.2) q19 q65 q72) _ (fun i => q5 (q11.run (q14.run (q23.run i)))) q49 q71 :); have q74 := (Transfer.Prog.tr_readProp _ (fun ρ => Scalar ρ.1.2 ρ.2) _ _ q73 :); have q76 := (Transfer.finish _ _ q74 (fun
          (q75 : ShelfModel.Sample) => q0 (q24 q75)) :); (Transfer.doneBase q23.stage _ q76 :) :); (Transfer.dischargeProof _ _ _ e _ q22 q77 :) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2
          (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q79 :); (Transfer.discharge _ _ _ _ _ q80 q78 :) :);
          (Transfer.discharge _ _ _ _ _ q10 q81 :) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ChipScalar ρ.2) _ _ q83 :); (Transfer.discharge _ _ _ _ _ q84 q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q85 :)
        exact Transfer.doneClose _ _ q87); clear p a u v w chip_mul e; intro p u v w e); exact e.1
  · (suffices q0 : ∀ {p : Stage} {u v w : ChipScalar p}, Scalar (Stage.stock p) u ∧ Scalar (Stage.stock p) v ∧ w = Stock.mul (Stage.stock p) u v → Scalar (Stage.stock p) v from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
        let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7
        let q19 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 u
        have q32 := fun (q25 : ShelfModel.Stage) => have q30 := (fun (q26 : ShelfModel.Sample → Stage) (q27 : Rep q25 p q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q26
          (@Transfer.Prog.models_empty q25) q27 :); have q29 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ (fixed Env) _ q28 (@Transfer.tr_std q25 Type Env) :); (Transfer.doneBase q25 _ q29 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type Stage) q30 :)
        let q39 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p)
        let q40 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q39
        have q47 := fun (q35 : ShelfModel.Stage) => have q45 := (fun (q36 : ShelfModel.Sample → Stage) (q37 : Rep q35 p q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q36
          (@Transfer.Prog.models_empty q35) q37 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q38 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e
          (q36 i)) (@Transfer.Prog.models_empty q35) q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q42 :); have q44 := (@Transfer.Prog.fits q35 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock (Stage.e ρ.2).d)
          (fun ρ => Stage.stock ρ.2) q7 q40 (fun i => ⟨PUnit.unit, q36 i⟩) q38 q43 :); (Transfer.doneBase q35 _ q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type Stage) q45 :)
        let q65 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Scalar ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40 q39 (host p))
        let q66 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 v
        have q71 := fun (q50 : ShelfModel.Stage) => have q69 := (fun (q51 : ShelfModel.Sample → Stage) (q52 : Rep q50 p q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q51
          (@Transfer.Prog.models_empty q50) q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q53 :); have q68 := (fun (q55 : Reidx q50) (q56 : (i : ShelfModel.Sample) → ChipScalar (q51 (q55.run i)))
          (q57 : Rep q55.stage v q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q51 (q55.run i)) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q52 q55) :);
          have q59 := (@Transfer.Prog.models_push q55.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 v (fun i => ⟨PUnit.unit, q51 (q55.run i)⟩) q56 q58 q57 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q32) _ q58 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q51 (q55.run i))) (@Transfer.Prog.models_empty q55.stage) q60 :);
          have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ q58 :); have q63 := (@Transfer.Prog.models_push q55.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40 q39 (host p) (fun i => ⟨PUnit.unit, Stage.e
          (q51 (q55.run i))⟩) (fun i => Stage.stock (q51 (q55.run i))) q61 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q63 :); have q67 := (@Transfer.Prog.fits q55.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => ρ.2) q66 q65 (fun i => ⟨⟨PUnit.unit, q51 (q55.run i)⟩, q56 i⟩) q59 q64 :); (Transfer.doneBase q55.stage _ q67 :) :);
          (Transfer.discharge _ _ _ _ _ q54 q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 Type Stage) q69 :)
        have q73 := Transfer.doneClose _ _ q71
        have q88 := fun (q1 : ShelfModel.Stage) => have q86 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q83 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run i)))
          (q6 : Rep q4.stage u q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
          have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q9 :); have q82 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage v q12) =>
          have q79 := (fun (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run (q11.run (q14.run i))))) (q16 : Rep q14.stage w q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _
          (fun i => q2 (q4.run (q11.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) :); have q18 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Stage) (fun ρ =>
          ChipScalar ρ.2) q8 q7 u (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run i)))⟩) (fun i => q5 (q11.run (q14.run i))) q17 (Rep.reidx (Rep.reidx q6 q11) q14) :); have q20 := (@Transfer.Prog.models_push q14.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q8 q19 v (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run i)))⟩, q5 (q11.run (q14.run i))⟩) (fun i => q12 (q14.run i)) q18 (Rep.reidx q13 q14) :);
          have q21 := (@Transfer.Prog.models_push q14.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2)
          (fun ρ => ChipScalar ρ.1.2) q8 q19 v) w (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run i)))⟩, q5 (q11.run (q14.run i))⟩, q12 (q14.run i)⟩) q15 q20 q16 :); have q22 := (@Transfer.Prog.tr_readProp q14.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) × ChipScalar ρ.1.1.2) (fun ρ => Scalar (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ ρ.2 = Stock.mul
          (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ρ.1.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q8 (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q8 q19 v) w) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run i)))⟩, q5 (q11.run (q14.run i))⟩, q12 (q14.run i)⟩, q15 i⟩) q21 :); have q78 := (fun
          (q23 : Reidx q14.stage) (q24 : ∀ (i : ShelfModel.Sample), Scalar (Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i)))))) (q5 (q11.run (q14.run (q23.run i)))) ∧ Scalar (Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i))))))
          (q12 (q14.run (q23.run i))) ∧ q15 (q23.run i) = Stock.mul (Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i)))))) (q5 (q11.run (q14.run (q23.run i)))) (q12 (q14.run (q23.run i)))) =>
          have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q11) q14) q23)) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q2 (q4.run (q11.run (q14.run (q23.run i))))))
          (@Transfer.Prog.models_empty q23.stage) q33 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q23.stage)
          (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q23)) :); have q49 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40 q39 (host p) (fun i => ⟨PUnit.unit, Stage.e (q2
          (q4.run (q11.run (q14.run (q23.run i)))))⟩) (fun i => Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i)))))) q34 q48 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q71) _
          (@Transfer.Prog.models_push _ _ _ q8 q7 v _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q23))
          (@Rep.reidx _ q8 _ v _ (Rep.reidx q13 q14) q23)) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.2) q65 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2)
          (fun ρ => ρ.2) q66 q65 q73) _ (fun i => q12 (q14.run (q23.run i))) q49 q72 :); have q75 := (Transfer.Prog.tr_readProp _ (fun ρ => Scalar ρ.1.2 ρ.2) _ _ q74 :); have q77 := (Transfer.finish _ _ q75 (fun (q76 : ShelfModel.Sample) =>
          q0 (q24 q76)) :); (Transfer.doneBase q23.stage _ q77 :) :); (Transfer.dischargeProof _ _ _ e _ q22 q78 :) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i)))
          (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q80 :); (Transfer.discharge _ _ _ _ _ q81 q79 :) :);
          (Transfer.discharge _ _ _ _ _ q10 q82 :) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ChipScalar ρ.2) _ _ q84 :); (Transfer.discharge _ _ _ _ _ q85 q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q86 :)
        exact Transfer.doneClose _ _ q88); clear p a u v w chip_mul e; intro p u v w e); exact e.2.1

theorem chip_add (e : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar (delta% ρ.2)) × ChipScalar (delta% (delta% ρ.1).2)) × ChipScalar (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Scalar (Stage.stock
  (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2) ∧ Scalar (Stage.stock (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% ρ.1).2) ∧ Scalar (Stage.stock
  (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% ρ.2) ∧ (delta% ρ.2) = (delta% (delta% (delta% ρ.1).1).2) + (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar (delta% ρ.2)) × ChipScalar
  (delta% (delta% ρ.1).2)) (fun ρ => ChipScalar (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar (delta% ρ.2)) (fun ρ => ChipScalar (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar
  (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage)
  (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) u) v) w))) :
    a.chip w = a.chip u + a.chip v := by
  unfold chip
  rw [←a.hostAction.add_scalar]
  · congr 1
    (suffices q0 : ∀ {x11 : Stage}, ∀ {x12 : ChipScalar x11}, ∀ {x13 : ChipScalar x11}, ∀ {x14 : ChipScalar x11}, (Scalar (Stage.stock x11) x12 ∧ Scalar (Stage.stock x11) x13 ∧ Scalar (Stage.stock x11) x14 ∧ x14 = x12 + x13) → @Eq
       (Stock.Scalar (Stage.stock x11)) x14 (@HAdd.hAdd (Stock.Scalar (Stage.stock x11)) (Stock.Scalar (Stage.stock x11)) (Stock.Scalar (Stage.stock x11)) _ x12 x13) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Stage
        let q8 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p
        let q9 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8
        let q20 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q9 q8 u
        let q40 := fixed Env
        have q44 := fun (q36 : ShelfModel.Stage) => have q42 := (fun (q37 : ShelfModel.Sample → Stage) (q38 : Rep q36 p q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q37 (@Transfer.Prog.models_empty q36) q38 :);
          have q41 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ q40 _ q39 (@Transfer.tr_std q36 Type Env) :); (Transfer.doneBase q36 _ q41 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 Type Stage) q42 :)
        let q51 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) q40 Transfer.Prog.empty (model p)
        let q52 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q51
        have q59 := fun (q47 : ShelfModel.Stage) => have q57 := (fun (q48 : ShelfModel.Sample → Stage) (q49 : Rep q47 p q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q48 (@Transfer.Prog.models_empty q47) q49 :);
          have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q44) _ q50 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Env) q40 _ (model p) _ (fun i => Stage.e (q48 i)) (@Transfer.Prog.models_empty q47) q53 :);
          have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q54 :); have q56 := (@Transfer.Prog.fits q47 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock (Stage.e ρ.2).d) (fun ρ => Stage.stock ρ.2) q8 q52 (fun i =>
          ⟨PUnit.unit, q48 i⟩) q50 q55 :); (Transfer.doneBase q47 _ q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 Type Stage) q57 :)
        let q63 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Scalar ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q52 q51 (host p))
        have q68 := fun (q26 : ShelfModel.Stage) => have q66 := (fun (q27 : ShelfModel.Sample → Stage) (q28 : Rep q26 p q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q27 (@Transfer.Prog.models_empty q26) q28 :);
          have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q29 :); have q65 := (fun (q31 : Reidx q26) (q32 : (i : ShelfModel.Sample) → ChipScalar (q27 (q31.run i))) (q33 : Rep q31.stage w q32) =>
          have q34 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q27 (q31.run i)) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx q28 q31) :); have q35 := (@Transfer.Prog.models_push q31.stage
          ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q9 q8 w (fun i => ⟨PUnit.unit, q27 (q31.run i)⟩) q32 q34 q33 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q44) _ q34 :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => Env) q40 _ (model p) _ (fun i => Stage.e (q27 (q31.run i))) (@Transfer.Prog.models_empty q31.stage) q45 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q59) _ q34 :); have q61 := (@Transfer.Prog.models_push q31.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q52 q51 (host p) (fun i => ⟨PUnit.unit, Stage.e (q27 (q31.run i))⟩) (fun i => Stage.stock (q27
          (q31.run i))) q46 q60 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q61 :); have q64 := (@Transfer.Prog.fits q31.stage ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2)
          (fun ρ => ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q9 q8 w) q63 (fun i => ⟨⟨PUnit.unit, q27 (q31.run i)⟩, q32 i⟩) q35 q62 :); (Transfer.doneBase q31.stage _ q64 :) :);
          (Transfer.discharge _ _ _ _ _ q30 q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type Stage) q66 :)
        have q103 := fun (q84 : ShelfModel.Stage) => have q101 := (fun (q85 : ShelfModel.Sample → Stage) (q86 : Rep q84 p q85) => have q87 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q85
          (@Transfer.Prog.models_empty q84) q86 :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q87 :); have q100 := (fun (q89 : Reidx q84) (q90 : (i : ShelfModel.Sample) → ChipScalar (q85 (q89.run i)))
          (q91 : Rep q89.stage u q90) => have q92 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q85 (q89.run i)) (@Transfer.Prog.models_empty q89.stage) (Rep.reidx q86 q89) :);
          have q93 := (@Transfer.Prog.models_push q89.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q9 q8 u (fun i => ⟨PUnit.unit, q85 (q89.run i)⟩) q90 q92 q91 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q44) _ q92 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Env) q40 _ (model p) _ (fun i => Stage.e (q85 (q89.run i))) (@Transfer.Prog.models_empty q89.stage) q94 :);
          have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ q92 :); have q97 := (@Transfer.Prog.models_push q89.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q52 q51 (host p) (fun i => ⟨PUnit.unit, Stage.e
          (q85 (q89.run i))⟩) (fun i => Stage.stock (q85 (q89.run i))) q95 q96 :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q97 :); have q99 := (@Transfer.Prog.fits q89.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => ρ.2) q20 q63 (fun i => ⟨⟨PUnit.unit, q85 (q89.run i)⟩, q90 i⟩) q93 q98 :); (Transfer.doneBase q89.stage _ q99 :) :);
          (Transfer.discharge _ _ _ _ _ q88 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q84 Type Stage) q101 :)
        have q104 := Transfer.doneClose _ _ q103
        let q105 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => ρ.2) q20 q63 q104
        let q112 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q9 q8 v
        have q132 := fun (q113 : ShelfModel.Stage) => have q130 := (fun (q114 : ShelfModel.Sample → Stage) (q115 : Rep q113 p q114) => have q116 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q114
          (@Transfer.Prog.models_empty q113) q115 :); have q117 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q116 :); have q129 := (fun (q118 : Reidx q113) (q119 : (i : ShelfModel.Sample) → ChipScalar (q114 (q118.run i)))
          (q120 : Rep q118.stage v q119) => have q121 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q114 (q118.run i)) (@Transfer.Prog.models_empty q118.stage) (Rep.reidx q115 q118) :);
          have q122 := (@Transfer.Prog.models_push q118.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q9 q8 v (fun i => ⟨PUnit.unit, q114 (q118.run i)⟩) q119 q121 q120 :); have q123 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q44) _ q121 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Env) q40 _ (model p) _ (fun i => Stage.e (q114 (q118.run i))) (@Transfer.Prog.models_empty q118.stage) q123 :);
          have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ q121 :); have q126 := (@Transfer.Prog.models_push q118.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q52 q51 (host p) (fun i =>
          ⟨PUnit.unit, Stage.e (q114 (q118.run i))⟩) (fun i => Stage.stock (q114 (q118.run i))) q124 q125 :); have q127 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q126 :); have q128 := (@Transfer.Prog.fits q118.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => ρ.2) q112 q63 (fun i => ⟨⟨PUnit.unit, q114 (q118.run i)⟩, q119 i⟩) q122 q127 :); (Transfer.doneBase q118.stage _ q128 :) :);
          (Transfer.discharge _ _ _ _ _ q117 q129 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q113 Type Stage) q130 :)
        have q133 := Transfer.doneClose _ _ q132
        let q134 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => ρ.2) q112 q63 q133
        have q146 := fun (q70 : ShelfModel.Stage) => have q144 := (fun (q71 : ShelfModel.Sample → Env) (q72 : Rep q70 (model p) q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Env) q40 _ (model p) _ q71
          (@Transfer.Prog.models_empty q70) q72 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q73 :); have q143 := (fun (q75 : Reidx q70) (q76 : (i : ShelfModel.Sample) → Stock (q71 (q75.run i)).d)
          (q77 : Rep q75.stage (host p) q76) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Env) q40 _ (model p) _ (fun i => q71 (q75.run i)) (@Transfer.Prog.models_empty q75.stage) (Rep.reidx q72 q75) :);
          have q79 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q52 _ (host p) _ q76 q78 q77 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q79 :); have q142 := (fun (q81 : Reidx q75.stage)
          (q82 : (i : ShelfModel.Sample) → Stock.Scalar (q76 (q81.run i))) (q83 : Rep q81.stage q105 q82) => have q106 := (Transfer.Prog.models_push _ (fun ρ => Env) q40 _ (model p) _ (fun i => q71 (q75.run (q81.run i)))
          (@Transfer.Prog.models_empty q81.stage) (Rep.reidx (Rep.reidx q72 q75) q81) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q52 _ (host p) _ (fun i => q76 (q81.run i)) q106 (Rep.reidx q77 q81) :);
          have q108 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q107 :); have q141 := (fun (q109 : Reidx q81.stage) (q110 : (i : ShelfModel.Sample) → Stock.Scalar (q76 (q81.run (q109.run i))))
          (q111 : Rep q109.stage q134 q110) => have q135 := (Rep.reidx (Rep.reidx (Rep.reidx q72 q75) q81) q109 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Env) q40 _ (model p) _ (fun i => q71 (q75.run (q81.run (q109.run i))))
          (@Transfer.Prog.models_empty q109.stage) q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q52 _ (host p) _ (fun i => q76 (q81.run (q109.run i))) q136 (@Rep.reidx _ q52 _ _ _ (Rep.reidx q77 q81) q109) :);
          have q138 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.2) q63 _ q105 _ (fun i => q82 (q109.run i)) q137 (Rep.reidx q83 q109) :); have q139 := (Transfer.Prog.models_push _ (fun ρ =>
          Stock.Scalar ρ.1.2) q63 _ q134 _ q110 q138 q111 :); have q140 := (Transfer.Prog.fits _ (fun ρ => Stock.Scalar ρ.1.1.2) (fun ρ => ρ.1.2 + ρ.2) _ q63 _ q139 (@Transfer.Prog.rep_readType _ _ _ _ _ q137) :);
          (Transfer.doneBase q109.stage _ q140 :) :); (Transfer.discharge _ _ _ _ _ q108 q141 :) :); (Transfer.discharge _ _ _ _ _ q80 q142 :) :); (Transfer.discharge _ _ _ _ _ q74 q143 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 Type Env) q144 :)
        have q168 := fun (q1 : ShelfModel.Stage) => have q166 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q163 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → ChipScalar (q2 (q5.run i)))
          (q7 : Rep q5.stage u q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.rep_readType _
          (fun ρ => ChipScalar ρ.2) _ _ q10 :); have q162 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → ChipScalar (q2 (q5.run (q12.run i)))) (q14 : Rep q12.stage v q13) => have q159 := (fun (q15 : Reidx q12.stage)
          (q16 : (i : ShelfModel.Sample) → ChipScalar (q2 (q5.run (q12.run (q15.run i))))) (q17 : Rep q15.stage w q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run (q15.run i))))
          (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q15) :); have q19 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q9 q8 u (fun i => ⟨PUnit.unit, q2
          (q5.run (q12.run (q15.run i)))⟩) (fun i => q6 (q12.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q7 q12) q15) :); have q21 := (@Transfer.Prog.models_push q15.stage ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ =>
          ChipScalar ρ.1.2) q9 q20 v (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run (q15.run i)))⟩, q6 (q12.run (q15.run i))⟩) (fun i => q13 (q15.run i)) q19 (Rep.reidx q14 q15) :); have q22 := (@Transfer.Prog.models_push q15.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q9 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q9 q20 v) w (fun i =>
          ⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q15.run i)))⟩, q6 (q12.run (q15.run i))⟩, q13 (q15.run i)⟩) q16 q21 q17 :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => Scalar (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar
          (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.2 ∧ ρ.2 = ρ.1.1.2 + ρ.1.2) _ _ q22 :); have q158 := (fun (q24 : Reidx q15.stage) (q25 : ∀ (i : ShelfModel.Sample), Scalar (Stage.stock (q2 (q5.run (q12.run (q15.run
          (q24.run i)))))) (q6 (q12.run (q15.run (q24.run i)))) ∧ Scalar (Stage.stock (q2 (q5.run (q12.run (q15.run (q24.run i)))))) (q13 (q15.run (q24.run i))) ∧ Scalar (Stage.stock (q2 (q5.run (q12.run (q15.run (q24.run i)))))) (q16
          (q24.run i)) ∧ q16 (q24.run i) = q6 (q12.run (q15.run (q24.run i))) + q13 (q15.run (q24.run i))) => have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q68) _ (@Transfer.Prog.models_push _ _ _ q9 q8 w _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q15) q24)) (@Rep.reidx _ q9 _ w q16 q17 q24)) :);
          have q147 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q44) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q5) q12) q15) q24)) :); have q148 := (Transfer.Prog.models_push _ (fun ρ => Env) q40 _ (model p) _ (fun i => Stage.e (q2 (q5.run (q12.run (q15.run (q24.run i)))))) (@Transfer.Prog.models_empty q24.stage) q147 :);
          have q149 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q5) q12) q15) q24)) :); have q150 := (@Transfer.Prog.models_push q24.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q52 q51 (host p) (fun i => ⟨PUnit.unit, Stage.e (q2 (q5.run (q12.run (q15.run
          (q24.run i)))))⟩) (fun i => Stage.stock (q2 (q5.run (q12.run (q15.run (q24.run i)))))) q148 q149 :); have q151 := (Transfer.Prog.rep_read _ _ _ _ _ q104 _ (@Transfer.Prog.models_push _ _ _ q9 q8 u _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q15) q24)) (@Rep.reidx _ q9 _ u _ (Rep.reidx (Rep.reidx q7 q12) q15) q24)) :);
          have q152 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.2) q63 _ q105 _ (fun i => q6 (q12.run (q15.run (q24.run i)))) q150 q151 :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _ q133 _
          (@Transfer.Prog.models_push _ _ _ q9 q8 v _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q15) q24))
          (@Rep.reidx _ q9 _ v _ (Rep.reidx q14 q15) q24)) :); have q154 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.1.2) q63 _ q134 _ (fun i => q13 (q15.run (q24.run i))) q152 q153 :);
          have q155 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q146) _ q154 :); have q157 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q69 q155) (fun (q156 : ShelfModel.Sample) => q0 (q25 q156)) :);
          (Transfer.doneBase q24.stage _ q157 :) :); (Transfer.dischargeProof _ _ _ e _ q23 q158 :) :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run i)))
          (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :); have q161 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q160 :); (Transfer.discharge _ _ _ _ _ q161 q159 :) :);
          (Transfer.discharge _ _ _ _ _ q11 q162 :) :); have q164 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q165 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ChipScalar ρ.2) _ _ q164 :); (Transfer.discharge _ _ _ _ _ q165 q163 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q166 :)
        exact Transfer.doneClose _ _ q168); clear p a u v w chip_add e; intro p u v w e); exact e.2.2.2
  · (suffices q0 : ∀ {p : Stage} {u v w : ChipScalar p}, Scalar (Stage.stock p) u ∧ Scalar (Stage.stock p) v ∧ Scalar (Stage.stock p) w ∧ w = u + v → Scalar (Stage.stock p) u from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
        let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7
        let q19 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 u
        have q32 := fun (q25 : ShelfModel.Stage) => have q30 := (fun (q26 : ShelfModel.Sample → Stage) (q27 : Rep q25 p q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q26
          (@Transfer.Prog.models_empty q25) q27 :); have q29 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ (fixed Env) _ q28 (@Transfer.tr_std q25 Type Env) :); (Transfer.doneBase q25 _ q29 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type Stage) q30 :)
        let q39 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p)
        let q40 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q39
        have q47 := fun (q35 : ShelfModel.Stage) => have q45 := (fun (q36 : ShelfModel.Sample → Stage) (q37 : Rep q35 p q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q36
          (@Transfer.Prog.models_empty q35) q37 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q38 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e
          (q36 i)) (@Transfer.Prog.models_empty q35) q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q42 :); have q44 := (@Transfer.Prog.fits q35 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock (Stage.e ρ.2).d)
          (fun ρ => Stage.stock ρ.2) q7 q40 (fun i => ⟨PUnit.unit, q36 i⟩) q38 q43 :); (Transfer.doneBase q35 _ q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type Stage) q45 :)
        let q65 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Scalar ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40 q39 (host p))
        have q70 := fun (q50 : ShelfModel.Stage) => have q68 := (fun (q51 : ShelfModel.Sample → Stage) (q52 : Rep q50 p q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q51
          (@Transfer.Prog.models_empty q50) q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q53 :); have q67 := (fun (q55 : Reidx q50) (q56 : (i : ShelfModel.Sample) → ChipScalar (q51 (q55.run i)))
          (q57 : Rep q55.stage u q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q51 (q55.run i)) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q52 q55) :);
          have q59 := (@Transfer.Prog.models_push q55.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 u (fun i => ⟨PUnit.unit, q51 (q55.run i)⟩) q56 q58 q57 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q32) _ q58 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q51 (q55.run i))) (@Transfer.Prog.models_empty q55.stage) q60 :);
          have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ q58 :); have q63 := (@Transfer.Prog.models_push q55.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40 q39 (host p) (fun i => ⟨PUnit.unit, Stage.e
          (q51 (q55.run i))⟩) (fun i => Stage.stock (q51 (q55.run i))) q61 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q63 :); have q66 := (@Transfer.Prog.fits q55.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => ρ.2) q19 q65 (fun i => ⟨⟨PUnit.unit, q51 (q55.run i)⟩, q56 i⟩) q59 q64 :); (Transfer.doneBase q55.stage _ q66 :) :);
          (Transfer.discharge _ _ _ _ _ q54 q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 Type Stage) q68 :)
        have q72 := Transfer.doneClose _ _ q70
        have q87 := fun (q1 : ShelfModel.Stage) => have q85 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q82 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run i)))
          (q6 : Rep q4.stage u q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
          have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q9 :); have q81 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage v q12) =>
          have q78 := (fun (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run (q11.run (q14.run i))))) (q16 : Rep q14.stage w q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _
          (fun i => q2 (q4.run (q11.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) :); have q18 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Stage) (fun ρ =>
          ChipScalar ρ.2) q8 q7 u (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run i)))⟩) (fun i => q5 (q11.run (q14.run i))) q17 (Rep.reidx (Rep.reidx q6 q11) q14) :); have q20 := (@Transfer.Prog.models_push q14.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q8 q19 v (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run i)))⟩, q5 (q11.run (q14.run i))⟩) (fun i => q12 (q14.run i)) q18 (Rep.reidx q13 q14) :);
          have q21 := (@Transfer.Prog.models_push q14.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2)
          (fun ρ => ChipScalar ρ.1.2) q8 q19 v) w (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run i)))⟩, q5 (q11.run (q14.run i))⟩, q12 (q14.run i)⟩) q15 q20 q16 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => Scalar
          (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.2 ∧ ρ.2 = ρ.1.1.2 + ρ.1.2) _ _ q21 :); have q77 := (fun (q23 : Reidx q14.stage) (q24 : ∀ (i : ShelfModel.Sample), Scalar
          (Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i)))))) (q5 (q11.run (q14.run (q23.run i)))) ∧ Scalar (Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i)))))) (q12 (q14.run (q23.run i))) ∧ Scalar (Stage.stock (q2 (q4.run
          (q11.run (q14.run (q23.run i)))))) (q15 (q23.run i)) ∧ q15 (q23.run i) = q5 (q11.run (q14.run (q23.run i))) + q12 (q14.run (q23.run i))) => have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q23)) :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
          Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q2 (q4.run (q11.run (q14.run (q23.run i)))))) (@Transfer.Prog.models_empty q23.stage) q33 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q23)) :); have q49 := (@Transfer.Prog.models_push q23.stage
          ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40 q39 (host p) (fun i => ⟨PUnit.unit, Stage.e (q2 (q4.run (q11.run (q14.run (q23.run i)))))⟩) (fun i => Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i)))))) q34 q48 :);
          have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q70) _ (@Transfer.Prog.models_push _ _ _ q8 q7 u _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q23.stage)
          (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q23)) (@Rep.reidx _ q8 _ u _ (Rep.reidx (Rep.reidx q6 q11) q14) q23)) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.2) q65 _
          (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => ρ.2) q19 q65 q72) _ (fun i => q5 (q11.run (q14.run (q23.run i)))) q49 q71 :); have q74 := (Transfer.Prog.tr_readProp _
          (fun ρ => Scalar ρ.1.2 ρ.2) _ _ q73 :); have q76 := (Transfer.finish _ _ q74 (fun (q75 : ShelfModel.Sample) => q0 (q24 q75)) :); (Transfer.doneBase q23.stage _ q76 :) :); (Transfer.dischargeProof _ _ _ e _ q22 q77 :) :);
          have q79 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :);
          have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q79 :); (Transfer.discharge _ _ _ _ _ q80 q78 :) :); (Transfer.discharge _ _ _ _ _ q10 q81 :) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Stage)
          (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q83 :); (Transfer.discharge _ _ _ _ _ q84 q82 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q85 :)
        exact Transfer.doneClose _ _ q87); clear p a u v w chip_add e; intro p u v w e); exact e.1
  · (suffices q0 : ∀ {p : Stage} {u v w : ChipScalar p}, Scalar (Stage.stock p) u ∧ Scalar (Stage.stock p) v ∧ Scalar (Stage.stock p) w ∧ w = u + v → Scalar (Stage.stock p) v from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
        let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7
        let q19 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 u
        have q32 := fun (q25 : ShelfModel.Stage) => have q30 := (fun (q26 : ShelfModel.Sample → Stage) (q27 : Rep q25 p q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q26
          (@Transfer.Prog.models_empty q25) q27 :); have q29 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ (fixed Env) _ q28 (@Transfer.tr_std q25 Type Env) :); (Transfer.doneBase q25 _ q29 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type Stage) q30 :)
        let q39 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p)
        let q40 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q39
        have q47 := fun (q35 : ShelfModel.Stage) => have q45 := (fun (q36 : ShelfModel.Sample → Stage) (q37 : Rep q35 p q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q36
          (@Transfer.Prog.models_empty q35) q37 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q38 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e
          (q36 i)) (@Transfer.Prog.models_empty q35) q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q42 :); have q44 := (@Transfer.Prog.fits q35 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock (Stage.e ρ.2).d)
          (fun ρ => Stage.stock ρ.2) q7 q40 (fun i => ⟨PUnit.unit, q36 i⟩) q38 q43 :); (Transfer.doneBase q35 _ q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type Stage) q45 :)
        let q65 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Scalar ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40 q39 (host p))
        let q66 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 v
        have q71 := fun (q50 : ShelfModel.Stage) => have q69 := (fun (q51 : ShelfModel.Sample → Stage) (q52 : Rep q50 p q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q51
          (@Transfer.Prog.models_empty q50) q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q53 :); have q68 := (fun (q55 : Reidx q50) (q56 : (i : ShelfModel.Sample) → ChipScalar (q51 (q55.run i)))
          (q57 : Rep q55.stage v q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q51 (q55.run i)) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q52 q55) :);
          have q59 := (@Transfer.Prog.models_push q55.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 v (fun i => ⟨PUnit.unit, q51 (q55.run i)⟩) q56 q58 q57 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q32) _ q58 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q51 (q55.run i))) (@Transfer.Prog.models_empty q55.stage) q60 :);
          have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ q58 :); have q63 := (@Transfer.Prog.models_push q55.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40 q39 (host p) (fun i => ⟨PUnit.unit, Stage.e
          (q51 (q55.run i))⟩) (fun i => Stage.stock (q51 (q55.run i))) q61 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q63 :); have q67 := (@Transfer.Prog.fits q55.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => ρ.2) q66 q65 (fun i => ⟨⟨PUnit.unit, q51 (q55.run i)⟩, q56 i⟩) q59 q64 :); (Transfer.doneBase q55.stage _ q67 :) :);
          (Transfer.discharge _ _ _ _ _ q54 q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 Type Stage) q69 :)
        have q73 := Transfer.doneClose _ _ q71
        have q88 := fun (q1 : ShelfModel.Stage) => have q86 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q83 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run i)))
          (q6 : Rep q4.stage u q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
          have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q9 :); have q82 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage v q12) =>
          have q79 := (fun (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run (q11.run (q14.run i))))) (q16 : Rep q14.stage w q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _
          (fun i => q2 (q4.run (q11.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) :); have q18 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Stage) (fun ρ =>
          ChipScalar ρ.2) q8 q7 u (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run i)))⟩) (fun i => q5 (q11.run (q14.run i))) q17 (Rep.reidx (Rep.reidx q6 q11) q14) :); have q20 := (@Transfer.Prog.models_push q14.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q8 q19 v (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run i)))⟩, q5 (q11.run (q14.run i))⟩) (fun i => q12 (q14.run i)) q18 (Rep.reidx q13 q14) :);
          have q21 := (@Transfer.Prog.models_push q14.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2)
          (fun ρ => ChipScalar ρ.1.2) q8 q19 v) w (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run i)))⟩, q5 (q11.run (q14.run i))⟩, q12 (q14.run i)⟩) q15 q20 q16 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => Scalar
          (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.2 ∧ ρ.2 = ρ.1.1.2 + ρ.1.2) _ _ q21 :); have q78 := (fun (q23 : Reidx q14.stage) (q24 : ∀ (i : ShelfModel.Sample), Scalar
          (Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i)))))) (q5 (q11.run (q14.run (q23.run i)))) ∧ Scalar (Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i)))))) (q12 (q14.run (q23.run i))) ∧ Scalar (Stage.stock (q2 (q4.run
          (q11.run (q14.run (q23.run i)))))) (q15 (q23.run i)) ∧ q15 (q23.run i) = q5 (q11.run (q14.run (q23.run i))) + q12 (q14.run (q23.run i))) => have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q23)) :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
          Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q2 (q4.run (q11.run (q14.run (q23.run i)))))) (@Transfer.Prog.models_empty q23.stage) q33 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q23)) :); have q49 := (@Transfer.Prog.models_push q23.stage
          ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40 q39 (host p) (fun i => ⟨PUnit.unit, Stage.e (q2 (q4.run (q11.run (q14.run (q23.run i)))))⟩) (fun i => Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i)))))) q34 q48 :);
          have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q71) _ (@Transfer.Prog.models_push _ _ _ q8 q7 v _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q23.stage)
          (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q23)) (@Rep.reidx _ q8 _ v _ (Rep.reidx q13 q14) q23)) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.2) q65 _ (Transfer.Prog.read
          ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => ρ.2) q66 q65 q73) _ (fun i => q12 (q14.run (q23.run i))) q49 q72 :); have q75 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          Scalar ρ.1.2 ρ.2) _ _ q74 :); have q77 := (Transfer.finish _ _ q75 (fun (q76 : ShelfModel.Sample) => q0 (q24 q76)) :); (Transfer.doneBase q23.stage _ q77 :) :); (Transfer.dischargeProof _ _ _ e _ q22 q78 :) :);
          have q80 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :);
          have q81 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q80 :); (Transfer.discharge _ _ _ _ _ q81 q79 :) :); (Transfer.discharge _ _ _ _ _ q10 q82 :) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Stage)
          (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q84 :); (Transfer.discharge _ _ _ _ _ q85 q83 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q86 :)
        exact Transfer.doneClose _ _ q88); clear p a u v w chip_add e; intro p u v w e); exact e.2.1
  · (suffices q0 : ∀ {x11 : Stage}, ∀ {x12 : ChipScalar x11}, ∀ {x13 : ChipScalar x11}, ∀ {x14 : ChipScalar x11}, (Scalar (Stage.stock x11) x12 ∧ Scalar (Stage.stock x11) x13 ∧ Scalar (Stage.stock x11) x14 ∧ x14 = x12 + x13) → @Scalar
       ((Stage.e x11).d) (Stage.stock x11) (@HAdd.hAdd (Stock.Scalar (Stage.stock x11)) (Stock.Scalar (Stage.stock x11)) (Stock.Scalar (Stage.stock x11)) _ x12 x13) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
        let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7
        let q19 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 u
        have q32 := fun (q25 : ShelfModel.Stage) => have q30 := (fun (q26 : ShelfModel.Sample → Stage) (q27 : Rep q25 p q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q26
          (@Transfer.Prog.models_empty q25) q27 :); have q29 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ (fixed Env) _ q28 (@Transfer.tr_std q25 Type Env) :); (Transfer.doneBase q25 _ q29 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type Stage) q30 :)
        let q39 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p)
        let q40 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q39
        have q47 := fun (q35 : ShelfModel.Stage) => have q45 := (fun (q36 : ShelfModel.Sample → Stage) (q37 : Rep q35 p q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q36
          (@Transfer.Prog.models_empty q35) q37 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q38 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e
          (q36 i)) (@Transfer.Prog.models_empty q35) q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q42 :); have q44 := (@Transfer.Prog.fits q35 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock (Stage.e ρ.2).d)
          (fun ρ => Stage.stock ρ.2) q7 q40 (fun i => ⟨PUnit.unit, q36 i⟩) q38 q43 :); (Transfer.doneBase q35 _ q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type Stage) q45 :)
        let q65 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Scalar ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40 q39 (host p))
        have q70 := fun (q50 : ShelfModel.Stage) => have q68 := (fun (q51 : ShelfModel.Sample → Stage) (q52 : Rep q50 p q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q51
          (@Transfer.Prog.models_empty q50) q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q53 :); have q67 := (fun (q55 : Reidx q50) (q56 : (i : ShelfModel.Sample) → ChipScalar (q51 (q55.run i)))
          (q57 : Rep q55.stage u q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q51 (q55.run i)) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q52 q55) :);
          have q59 := (@Transfer.Prog.models_push q55.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 u (fun i => ⟨PUnit.unit, q51 (q55.run i)⟩) q56 q58 q57 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q32) _ q58 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q51 (q55.run i))) (@Transfer.Prog.models_empty q55.stage) q60 :);
          have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ q58 :); have q63 := (@Transfer.Prog.models_push q55.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40 q39 (host p) (fun i => ⟨PUnit.unit, Stage.e
          (q51 (q55.run i))⟩) (fun i => Stage.stock (q51 (q55.run i))) q61 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q63 :); have q66 := (@Transfer.Prog.fits q55.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => ρ.2) q19 q65 (fun i => ⟨⟨PUnit.unit, q51 (q55.run i)⟩, q56 i⟩) q59 q64 :); (Transfer.doneBase q55.stage _ q66 :) :);
          (Transfer.discharge _ _ _ _ _ q54 q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 Type Stage) q68 :)
        have q72 := Transfer.doneClose _ _ q70
        let q89 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 v
        have q94 := fun (q74 : ShelfModel.Stage) => have q92 := (fun (q75 : ShelfModel.Sample → Stage) (q76 : Rep q74 p q75) => have q77 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q75
          (@Transfer.Prog.models_empty q74) q76 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q77 :); have q91 := (fun (q79 : Reidx q74) (q80 : (i : ShelfModel.Sample) → ChipScalar (q75 (q79.run i)))
          (q81 : Rep q79.stage v q80) => have q82 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q75 (q79.run i)) (@Transfer.Prog.models_empty q79.stage) (Rep.reidx q76 q79) :);
          have q83 := (@Transfer.Prog.models_push q79.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 v (fun i => ⟨PUnit.unit, q75 (q79.run i)⟩) q80 q82 q81 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q32) _ q82 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q75 (q79.run i))) (@Transfer.Prog.models_empty q79.stage) q84 :);
          have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ q82 :); have q87 := (@Transfer.Prog.models_push q79.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40 q39 (host p) (fun i => ⟨PUnit.unit, Stage.e
          (q75 (q79.run i))⟩) (fun i => Stage.stock (q75 (q79.run i))) q85 q86 :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q87 :); have q90 := (@Transfer.Prog.fits q79.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => ρ.2) q89 q65 (fun i => ⟨⟨PUnit.unit, q75 (q79.run i)⟩, q80 i⟩) q83 q88 :); (Transfer.doneBase q79.stage _ q90 :) :);
          (Transfer.discharge _ _ _ _ _ q78 q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74 Type Stage) q92 :)
        have q96 := Transfer.doneClose _ _ q94
        have q111 := fun (q1 : ShelfModel.Stage) => have q109 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q106 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run i)))
          (q6 : Rep q4.stage u q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
          have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q9 :); have q105 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage v q12) =>
          have q102 := (fun (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run (q11.run (q14.run i))))) (q16 : Rep q14.stage w q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage)
          (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) :); have q18 := (@Transfer.Prog.models_push q14.stage
          ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 u (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run i)))⟩) (fun i => q5 (q11.run (q14.run i))) q17 (Rep.reidx (Rep.reidx q6 q11) q14) :);
          have q20 := (@Transfer.Prog.models_push q14.stage ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q8 q19 v (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run i)))⟩, q5 (q11.run (q14.run i))⟩)
          (fun i => q12 (q14.run i)) q18 (Rep.reidx q13 q14) :); have q21 := (@Transfer.Prog.models_push q14.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q8
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q8 q19 v) w (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run i)))⟩, q5 (q11.run (q14.run i))⟩, q12 (q14.run i)⟩) q15 q20 q16 :);
          have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => Scalar (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.2 ∧ ρ.2 = ρ.1.1.2 + ρ.1.2) _ _ q21 :); have q101 := (fun
          (q23 : Reidx q14.stage) (q24 : ∀ (i : ShelfModel.Sample), Scalar (Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i)))))) (q5 (q11.run (q14.run (q23.run i)))) ∧ Scalar (Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i))))))
          (q12 (q14.run (q23.run i))) ∧ Scalar (Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i)))))) (q15 (q23.run i)) ∧ q15 (q23.run i) = q5 (q11.run (q14.run (q23.run i))) + q12 (q14.run (q23.run i))) =>
          have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q11) q14) q23)) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q2 (q4.run (q11.run (q14.run (q23.run i))))))
          (@Transfer.Prog.models_empty q23.stage) q33 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q23.stage)
          (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q23)) :); have q49 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40 q39 (host p) (fun i => ⟨PUnit.unit, Stage.e (q2
          (q4.run (q11.run (q14.run (q23.run i)))))⟩) (fun i => Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i)))))) q34 q48 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q70) _
          (@Transfer.Prog.models_push _ _ _ q8 q7 u _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q23))
          (@Rep.reidx _ q8 _ u _ (Rep.reidx (Rep.reidx q6 q11) q14) q23)) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.2) q65 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ =>
          ChipScalar ρ.1.2) (fun ρ => ρ.2) q19 q65 q72) _ (fun i => q5 (q11.run (q14.run (q23.run i)))) q49 q71 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q94) _ (@Transfer.Prog.models_push _ _ _ q8 q7 v _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q23)) (@Rep.reidx _ q8 _ v _ (Rep.reidx q13 q14) q23)) :);
          have q97 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.1.2) q65 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => ρ.2) q89 q65 q96) _ (fun i => q12 (q14.run
          (q23.run i))) q73 q95 :); have q98 := (Transfer.Prog.tr_readProp _ (fun ρ => Scalar ρ.1.1.2 (ρ.1.2 + ρ.2)) _ _ q97 :); have q100 := (Transfer.finish _ _ q98 (fun (q99 : ShelfModel.Sample) => q0 (q24 q99)) :);
          (Transfer.doneBase q23.stage _ q100 :) :); (Transfer.dischargeProof _ _ _ e _ q22 q101 :) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i)))
          (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q104 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q103 :); (Transfer.discharge _ _ _ _ _ q104 q102 :) :);
          (Transfer.discharge _ _ _ _ _ q10 q105 :) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ChipScalar ρ.2) _ _ q107 :); (Transfer.discharge _ _ _ _ _ q108 q106 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q109 :)
        exact Transfer.doneClose _ _ q111); clear p a u v w chip_add e; intro p u v w e); exact e.2.2.2 ▸ e.2.2.1

theorem chip_zero (e : (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar (delta% ρ.2)) (fun ρ => (delta% ρ.2) = 0) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.readType
  ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p) u))) : a.chip u = 0 := by
  apply (add_eq_left (a := a.chip u)).mp
  symm
  apply a.chip_add
  (suffices q0 : ∀ {p : Stage} {u : ChipScalar p}, u = 0 → Scalar (Stage.stock p) u ∧ Scalar (Stage.stock p) u ∧ Scalar (Stage.stock p) u ∧ u = u + u from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
      let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7
      let q14 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 u
      have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q21 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run i)))
        (q6 : Rep q4.stage u q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q10 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 u (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) q5 q9 q6 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 = 0) _ _ q10 :);
        have q20 := (fun (q12 : Reidx q4.stage) (q13 : ∀ (i : ShelfModel.Sample), q5 (q12.run i) = 0) => have q15 := (@Transfer.Prog.models_push q12.stage ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q8 q14 u
        (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q12.run i))⟩, q5 (q12.run i)⟩) (fun i => q5 (q12.run i)) (@Transfer.Prog.models_push _ _ _ q8 q7 u _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ _ _ p _ (Rep.reidx q3 q4) q12)) (@Rep.reidx _ q8 _ u q5 q6 q12)) (Rep.reidx q6 q12) :); have q16 := (@Transfer.Prog.models_push q12.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2)
        (fun ρ => ChipScalar ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q8 q14 u) u (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q12.run i))⟩, q5 (q12.run i)⟩, q5 (q12.run i)⟩)
        (fun i => q5 (q12.run i)) q15 (Rep.reidx q6 q12) :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => Scalar (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ Scalar
        (Stage.stock ρ.1.1.1.2) ρ.2 ∧ ρ.2 = ρ.1.1.2 + ρ.1.2) _ _ q16 :); have q19 := (Transfer.finish _ _ q17 (fun (q18 : ShelfModel.Sample) => q0 (q13 q18)) :); (Transfer.doneBase q12.stage _ q19 :) :);
        (Transfer.dischargeProof _ _ _ e _ q11 q20 :) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ChipScalar ρ.2) _ _ q22 :); (Transfer.discharge _ _ _ _ _ q23 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q24 :)
      exact Transfer.doneClose _ _ q26); clear p a u chip_zero e; intro p u e)
  rw [e]
  simp [Scalar.zero]

theorem play_add (e : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) × Gates (delta% (delta% ρ.1).2)) × Gates (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Gate (Stage.stock
  (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2) ∧ Gate (Stage.stock (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% ρ.1).2) ∧ Gate (Stage.stock
  (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% ρ.2) ∧ (delta% ρ.2) = (delta% (delta% (delta% ρ.1).1).2) + (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) × Gates
  (delta% (delta% ρ.1).2)) (fun ρ => Gates (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) (fun ρ => Gates (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates
  (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) g) h))) :
    a.play h = a.play f + a.play g := by
  unfold play
  rw [←a.hostAction.add_gate]
  · congr 1
    (suffices q0 : ∀ {x11 : Stage}, ∀ {x12 : Gates x11}, ∀ {x13 : Gates x11}, ∀ {x14 : Gates x11}, (Gate (Stage.stock x11) x12 ∧ Gate (Stage.stock x11) x13 ∧ Gate (Stage.stock x11) x14 ∧ x14 = x12 + x13) → @Eq (Stock.Table
       (Stage.stock x11)) x14 (@HAdd.hAdd (Stock.Table (Stage.stock x11)) (Stock.Table (Stage.stock x11)) (Stock.Table (Stage.stock x11)) _ x12 x13) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Stage
        let q8 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p
        let q9 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8
        let q20 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q9 q8 f
        let q40 := fixed Env
        have q44 := fun (q36 : ShelfModel.Stage) => have q42 := (fun (q37 : ShelfModel.Sample → Stage) (q38 : Rep q36 p q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q37 (@Transfer.Prog.models_empty q36) q38 :);
          have q41 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ q40 _ q39 (@Transfer.tr_std q36 Type Env) :); (Transfer.doneBase q36 _ q41 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 Type Stage) q42 :)
        let q51 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) q40 Transfer.Prog.empty (model p)
        let q52 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q51
        have q59 := fun (q47 : ShelfModel.Stage) => have q57 := (fun (q48 : ShelfModel.Sample → Stage) (q49 : Rep q47 p q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q48 (@Transfer.Prog.models_empty q47) q49 :);
          have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q44) _ q50 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Env) q40 _ (model p) _ (fun i => Stage.e (q48 i)) (@Transfer.Prog.models_empty q47) q53 :);
          have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q54 :); have q56 := (@Transfer.Prog.fits q47 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock (Stage.e ρ.2).d) (fun ρ => Stage.stock ρ.2) q8 q52 (fun i =>
          ⟨PUnit.unit, q48 i⟩) q50 q55 :); (Transfer.doneBase q47 _ q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 Type Stage) q57 :)
        let q63 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Table ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q52 q51 (host p))
        have q68 := fun (q26 : ShelfModel.Stage) => have q66 := (fun (q27 : ShelfModel.Sample → Stage) (q28 : Rep q26 p q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q27 (@Transfer.Prog.models_empty q26) q28 :);
          have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q29 :); have q65 := (fun (q31 : Reidx q26) (q32 : (i : ShelfModel.Sample) → Gates (q27 (q31.run i))) (q33 : Rep q31.stage h q32) =>
          have q34 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q27 (q31.run i)) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx q28 q31) :); have q35 := (@Transfer.Prog.models_push q31.stage
          ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q9 q8 h (fun i => ⟨PUnit.unit, q27 (q31.run i)⟩) q32 q34 q33 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q44) _ q34 :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => Env) q40 _ (model p) _ (fun i => Stage.e (q27 (q31.run i))) (@Transfer.Prog.models_empty q31.stage) q45 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q59) _ q34 :); have q61 := (@Transfer.Prog.models_push q31.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q52 q51 (host p) (fun i => ⟨PUnit.unit, Stage.e (q27 (q31.run i))⟩) (fun i => Stage.stock (q27
          (q31.run i))) q46 q60 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q61 :); have q64 := (@Transfer.Prog.fits q31.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ =>
          ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q9 q8 h) q63 (fun i => ⟨⟨PUnit.unit, q27 (q31.run i)⟩, q32 i⟩) q35 q62 :); (Transfer.doneBase q31.stage _ q64 :) :);
          (Transfer.discharge _ _ _ _ _ q30 q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type Stage) q66 :)
        have q103 := fun (q84 : ShelfModel.Stage) => have q101 := (fun (q85 : ShelfModel.Sample → Stage) (q86 : Rep q84 p q85) => have q87 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q85
          (@Transfer.Prog.models_empty q84) q86 :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q87 :); have q100 := (fun (q89 : Reidx q84) (q90 : (i : ShelfModel.Sample) → Gates (q85 (q89.run i)))
          (q91 : Rep q89.stage f q90) => have q92 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q85 (q89.run i)) (@Transfer.Prog.models_empty q89.stage) (Rep.reidx q86 q89) :);
          have q93 := (@Transfer.Prog.models_push q89.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q9 q8 f (fun i => ⟨PUnit.unit, q85 (q89.run i)⟩) q90 q92 q91 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q44) _ q92 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Env) q40 _ (model p) _ (fun i => Stage.e (q85 (q89.run i))) (@Transfer.Prog.models_empty q89.stage) q94 :);
          have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ q92 :); have q97 := (@Transfer.Prog.models_push q89.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q52 q51 (host p) (fun i => ⟨PUnit.unit, Stage.e
          (q85 (q89.run i))⟩) (fun i => Stage.stock (q85 (q89.run i))) q95 q96 :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q97 :); have q99 := (@Transfer.Prog.fits q89.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q20 q63 (fun i => ⟨⟨PUnit.unit, q85 (q89.run i)⟩, q90 i⟩) q93 q98 :); (Transfer.doneBase q89.stage _ q99 :) :);
          (Transfer.discharge _ _ _ _ _ q88 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q84 Type Stage) q101 :)
        have q104 := Transfer.doneClose _ _ q103
        let q105 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q20 q63 q104
        let q112 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q9 q8 g
        have q132 := fun (q113 : ShelfModel.Stage) => have q130 := (fun (q114 : ShelfModel.Sample → Stage) (q115 : Rep q113 p q114) => have q116 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q114
          (@Transfer.Prog.models_empty q113) q115 :); have q117 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q116 :); have q129 := (fun (q118 : Reidx q113) (q119 : (i : ShelfModel.Sample) → Gates (q114 (q118.run i)))
          (q120 : Rep q118.stage g q119) => have q121 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q114 (q118.run i)) (@Transfer.Prog.models_empty q118.stage) (Rep.reidx q115 q118) :);
          have q122 := (@Transfer.Prog.models_push q118.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q9 q8 g (fun i => ⟨PUnit.unit, q114 (q118.run i)⟩) q119 q121 q120 :); have q123 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q44) _ q121 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Env) q40 _ (model p) _ (fun i => Stage.e (q114 (q118.run i))) (@Transfer.Prog.models_empty q118.stage) q123 :);
          have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ q121 :); have q126 := (@Transfer.Prog.models_push q118.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q52 q51 (host p) (fun i =>
          ⟨PUnit.unit, Stage.e (q114 (q118.run i))⟩) (fun i => Stage.stock (q114 (q118.run i))) q124 q125 :); have q127 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q126 :); have q128 := (@Transfer.Prog.fits q118.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q112 q63 (fun i => ⟨⟨PUnit.unit, q114 (q118.run i)⟩, q119 i⟩) q122 q127 :); (Transfer.doneBase q118.stage _ q128 :) :);
          (Transfer.discharge _ _ _ _ _ q117 q129 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q113 Type Stage) q130 :)
        have q133 := Transfer.doneClose _ _ q132
        let q134 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q112 q63 q133
        have q146 := fun (q70 : ShelfModel.Stage) => have q144 := (fun (q71 : ShelfModel.Sample → Env) (q72 : Rep q70 (model p) q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Env) q40 _ (model p) _ q71
          (@Transfer.Prog.models_empty q70) q72 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q73 :); have q143 := (fun (q75 : Reidx q70) (q76 : (i : ShelfModel.Sample) → Stock (q71 (q75.run i)).d)
          (q77 : Rep q75.stage (host p) q76) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Env) q40 _ (model p) _ (fun i => q71 (q75.run i)) (@Transfer.Prog.models_empty q75.stage) (Rep.reidx q72 q75) :);
          have q79 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q52 _ (host p) _ q76 q78 q77 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q79 :); have q142 := (fun (q81 : Reidx q75.stage)
          (q82 : (i : ShelfModel.Sample) → Stock.Table (q76 (q81.run i))) (q83 : Rep q81.stage q105 q82) => have q106 := (Transfer.Prog.models_push _ (fun ρ => Env) q40 _ (model p) _ (fun i => q71 (q75.run (q81.run i)))
          (@Transfer.Prog.models_empty q81.stage) (Rep.reidx (Rep.reidx q72 q75) q81) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q52 _ (host p) _ (fun i => q76 (q81.run i)) q106 (Rep.reidx q77 q81) :);
          have q108 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q107 :); have q141 := (fun (q109 : Reidx q81.stage) (q110 : (i : ShelfModel.Sample) → Stock.Table (q76 (q81.run (q109.run i))))
          (q111 : Rep q109.stage q134 q110) => have q135 := (Rep.reidx (Rep.reidx (Rep.reidx q72 q75) q81) q109 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Env) q40 _ (model p) _ (fun i => q71 (q75.run (q81.run (q109.run i))))
          (@Transfer.Prog.models_empty q109.stage) q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q52 _ (host p) _ (fun i => q76 (q81.run (q109.run i))) q136 (@Rep.reidx _ q52 _ _ _ (Rep.reidx q77 q81) q109) :);
          have q138 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.2) q63 _ q105 _ (fun i => q82 (q109.run i)) q137 (Rep.reidx q83 q109) :); have q139 := (Transfer.Prog.models_push _ (fun ρ =>
          Stock.Table ρ.1.2) q63 _ q134 _ q110 q138 q111 :); have q140 := (Transfer.Prog.fits _ (fun ρ => Stock.Table ρ.1.1.2) (fun ρ => ρ.1.2 + ρ.2) _ q63 _ q139 (@Transfer.Prog.rep_readType _ _ _ _ _ q137) :);
          (Transfer.doneBase q109.stage _ q140 :) :); (Transfer.discharge _ _ _ _ _ q108 q141 :) :); (Transfer.discharge _ _ _ _ _ q80 q142 :) :); (Transfer.discharge _ _ _ _ _ q74 q143 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 Type Env) q144 :)
        have q168 := fun (q1 : ShelfModel.Stage) => have q166 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q163 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Gates (q2 (q5.run i)))
          (q7 : Rep q5.stage f q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.rep_readType _
          (fun ρ => Gates ρ.2) _ _ q10 :); have q162 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → Gates (q2 (q5.run (q12.run i)))) (q14 : Rep q12.stage g q13) => have q159 := (fun (q15 : Reidx q12.stage)
          (q16 : (i : ShelfModel.Sample) → Gates (q2 (q5.run (q12.run (q15.run i))))) (q17 : Rep q15.stage h q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run (q15.run i))))
          (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q15) :); have q19 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q9 q8 f (fun i => ⟨PUnit.unit, q2
          (q5.run (q12.run (q15.run i)))⟩) (fun i => q6 (q12.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q7 q12) q15) :); have q21 := (@Transfer.Prog.models_push q15.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ =>
          Gates ρ.1.2) q9 q20 g (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run (q15.run i)))⟩, q6 (q12.run (q15.run i))⟩) (fun i => q13 (q15.run i)) q19 (Rep.reidx q14 q15) :); have q22 := (@Transfer.Prog.models_push q15.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => Gates ρ.1.1.2) q9 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) q9 q20 g) h (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run
          (q12.run (q15.run i)))⟩, q6 (q12.run (q15.run i))⟩, q13 (q15.run i)⟩) q16 q21 q17 :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => Gate (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Gate (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ Gate
          (Stage.stock ρ.1.1.1.2) ρ.2 ∧ ρ.2 = ρ.1.1.2 + ρ.1.2) _ _ q22 :); have q158 := (fun (q24 : Reidx q15.stage) (q25 : ∀ (i : ShelfModel.Sample), Gate (Stage.stock (q2 (q5.run (q12.run (q15.run (q24.run i)))))) (q6 (q12.run (q15.run
          (q24.run i)))) ∧ Gate (Stage.stock (q2 (q5.run (q12.run (q15.run (q24.run i)))))) (q13 (q15.run (q24.run i))) ∧ Gate (Stage.stock (q2 (q5.run (q12.run (q15.run (q24.run i)))))) (q16 (q24.run i)) ∧ q16 (q24.run i) = q6 (q12.run
          (q15.run (q24.run i))) + q13 (q15.run (q24.run i))) => have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q68) _ (@Transfer.Prog.models_push _ _ _ q9 q8 h _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q15) q24)) (@Rep.reidx _ q9 _ h q16 q17 q24)) :); have q147 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q44) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q15) q24)) :);
          have q148 := (Transfer.Prog.models_push _ (fun ρ => Env) q40 _ (model p) _ (fun i => Stage.e (q2 (q5.run (q12.run (q15.run (q24.run i)))))) (@Transfer.Prog.models_empty q24.stage) q147 :);
          have q149 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q5) q12) q15) q24)) :); have q150 := (@Transfer.Prog.models_push q24.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q52 q51 (host p) (fun i => ⟨PUnit.unit, Stage.e (q2 (q5.run (q12.run (q15.run
          (q24.run i)))))⟩) (fun i => Stage.stock (q2 (q5.run (q12.run (q15.run (q24.run i)))))) q148 q149 :); have q151 := (Transfer.Prog.rep_read _ _ _ _ _ q104 _ (@Transfer.Prog.models_push _ _ _ q9 q8 f _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q15) q24)) (@Rep.reidx _ q9 _ f _ (Rep.reidx (Rep.reidx q7 q12) q15) q24)) :);
          have q152 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.2) q63 _ q105 _ (fun i => q6 (q12.run (q15.run (q24.run i)))) q150 q151 :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _ q133 _
          (@Transfer.Prog.models_push _ _ _ q9 q8 g _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q15) q24))
          (@Rep.reidx _ q9 _ g _ (Rep.reidx q14 q15) q24)) :); have q154 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.1.2) q63 _ q134 _ (fun i => q13 (q15.run (q24.run i))) q152 q153 :);
          have q155 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q146) _ q154 :); have q157 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q69 q155) (fun (q156 : ShelfModel.Sample) => q0 (q25 q156)) :);
          (Transfer.doneBase q24.stage _ q157 :) :); (Transfer.dischargeProof _ _ _ e _ q23 q158 :) :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run i)))
          (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :); have q161 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q160 :); (Transfer.discharge _ _ _ _ _ q161 q159 :) :);
          (Transfer.discharge _ _ _ _ _ q11 q162 :) :); have q164 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q165 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Gates ρ.2) _ _ q164 :); (Transfer.discharge _ _ _ _ _ q165 q163 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q166 :)
        exact Transfer.doneClose _ _ q168); clear p a f g h play_add e; intro p f g h e); exact e.2.2.2
  · (suffices q0 : ∀ {p : Stage} {f g h : Gates p}, Gate (Stage.stock p) f ∧ Gate (Stage.stock p) g ∧ Gate (Stage.stock p) h ∧ h = f + g → Gate (Stage.stock p) f from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
        let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
        let q19 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f
        have q32 := fun (q25 : ShelfModel.Stage) => have q30 := (fun (q26 : ShelfModel.Sample → Stage) (q27 : Rep q25 p q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q26
          (@Transfer.Prog.models_empty q25) q27 :); have q29 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ (fixed Env) _ q28 (@Transfer.tr_std q25 Type Env) :); (Transfer.doneBase q25 _ q29 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type Stage) q30 :)
        let q39 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p)
        let q40 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q39
        have q47 := fun (q35 : ShelfModel.Stage) => have q45 := (fun (q36 : ShelfModel.Sample → Stage) (q37 : Rep q35 p q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q36
          (@Transfer.Prog.models_empty q35) q37 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q38 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e
          (q36 i)) (@Transfer.Prog.models_empty q35) q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q42 :); have q44 := (@Transfer.Prog.fits q35 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock (Stage.e ρ.2).d)
          (fun ρ => Stage.stock ρ.2) q7 q40 (fun i => ⟨PUnit.unit, q36 i⟩) q38 q43 :); (Transfer.doneBase q35 _ q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type Stage) q45 :)
        let q65 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Table ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40 q39 (host p))
        have q70 := fun (q50 : ShelfModel.Stage) => have q68 := (fun (q51 : ShelfModel.Sample → Stage) (q52 : Rep q50 p q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q51
          (@Transfer.Prog.models_empty q50) q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q53 :); have q67 := (fun (q55 : Reidx q50) (q56 : (i : ShelfModel.Sample) → Gates (q51 (q55.run i)))
          (q57 : Rep q55.stage f q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q51 (q55.run i)) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q52 q55) :);
          have q59 := (@Transfer.Prog.models_push q55.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f (fun i => ⟨PUnit.unit, q51 (q55.run i)⟩) q56 q58 q57 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q32) _ q58 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q51 (q55.run i))) (@Transfer.Prog.models_empty q55.stage) q60 :);
          have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ q58 :); have q63 := (@Transfer.Prog.models_push q55.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40 q39 (host p) (fun i => ⟨PUnit.unit, Stage.e
          (q51 (q55.run i))⟩) (fun i => Stage.stock (q51 (q55.run i))) q61 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q63 :); have q66 := (@Transfer.Prog.fits q55.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q19 q65 (fun i => ⟨⟨PUnit.unit, q51 (q55.run i)⟩, q56 i⟩) q59 q64 :); (Transfer.doneBase q55.stage _ q66 :) :);
          (Transfer.discharge _ _ _ _ _ q54 q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 Type Stage) q68 :)
        have q72 := Transfer.doneClose _ _ q70
        have q87 := fun (q1 : ShelfModel.Stage) => have q85 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q82 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i))) (q6 : Rep q4.stage f q5) =>
          have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Gates ρ.2) _ _ q9 :); have q81 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage g q12) => have q78 := (fun (q14 : Reidx q11.stage)
          (q15 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run (q14.run i))))) (q16 : Rep q14.stage h q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q14.run i))))
          (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) :); have q18 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f (fun i => ⟨PUnit.unit, q2
          (q4.run (q11.run (q14.run i)))⟩) (fun i => q5 (q11.run (q14.run i))) q17 (Rep.reidx (Rep.reidx q6 q11) q14) :); have q20 := (@Transfer.Prog.models_push q14.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ =>
          Gates ρ.1.2) q8 q19 g (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run i)))⟩, q5 (q11.run (q14.run i))⟩) (fun i => q12 (q14.run i)) q18 (Rep.reidx q13 q14) :); have q21 := (@Transfer.Prog.models_push q14.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) q8 q19 g) h (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run
          (q11.run (q14.run i)))⟩, q5 (q11.run (q14.run i))⟩, q12 (q14.run i)⟩) q15 q20 q16 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => Gate (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Gate (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ Gate
          (Stage.stock ρ.1.1.1.2) ρ.2 ∧ ρ.2 = ρ.1.1.2 + ρ.1.2) _ _ q21 :); have q77 := (fun (q23 : Reidx q14.stage) (q24 : ∀ (i : ShelfModel.Sample), Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i)))))) (q5 (q11.run (q14.run
          (q23.run i)))) ∧ Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i)))))) (q12 (q14.run (q23.run i))) ∧ Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i)))))) (q15 (q23.run i)) ∧ q15 (q23.run i) = q5 (q11.run
          (q14.run (q23.run i))) + q12 (q14.run (q23.run i))) => have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q23.stage)
          (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q23)) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q2 (q4.run (q11.run (q14.run (q23.run i))))))
          (@Transfer.Prog.models_empty q23.stage) q33 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q23.stage)
          (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q23)) :); have q49 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40 q39 (host p) (fun i => ⟨PUnit.unit, Stage.e (q2
          (q4.run (q11.run (q14.run (q23.run i)))))⟩) (fun i => Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i)))))) q34 q48 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q70) _
          (@Transfer.Prog.models_push _ _ _ q8 q7 f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q23))
          (@Rep.reidx _ q8 _ f _ (Rep.reidx (Rep.reidx q6 q11) q14) q23)) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.2) q65 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2)
          (fun ρ => ρ.2) q19 q65 q72) _ (fun i => q5 (q11.run (q14.run (q23.run i)))) q49 q71 :); have q74 := (Transfer.Prog.tr_readProp _ (fun ρ => Gate ρ.1.2 ρ.2) _ _ q73 :); have q76 := (Transfer.finish _ _ q74 (fun
          (q75 : ShelfModel.Sample) => q0 (q24 q75)) :); (Transfer.doneBase q23.stage _ q76 :) :); (Transfer.dischargeProof _ _ _ e _ q22 q77 :) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2
          (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q79 :); (Transfer.discharge _ _ _ _ _ q80 q78 :) :);
          (Transfer.discharge _ _ _ _ _ q10 q81 :) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Gates ρ.2) _ _ q83 :); (Transfer.discharge _ _ _ _ _ q84 q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q85 :)
        exact Transfer.doneClose _ _ q87); clear p a f g h play_add e; intro p f g h e); exact e.1
  · (suffices q0 : ∀ {p : Stage} {f g h : Gates p}, Gate (Stage.stock p) f ∧ Gate (Stage.stock p) g ∧ Gate (Stage.stock p) h ∧ h = f + g → Gate (Stage.stock p) g from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
        let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
        let q19 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f
        have q32 := fun (q25 : ShelfModel.Stage) => have q30 := (fun (q26 : ShelfModel.Sample → Stage) (q27 : Rep q25 p q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q26
          (@Transfer.Prog.models_empty q25) q27 :); have q29 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ (fixed Env) _ q28 (@Transfer.tr_std q25 Type Env) :); (Transfer.doneBase q25 _ q29 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type Stage) q30 :)
        let q39 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p)
        let q40 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q39
        have q47 := fun (q35 : ShelfModel.Stage) => have q45 := (fun (q36 : ShelfModel.Sample → Stage) (q37 : Rep q35 p q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q36
          (@Transfer.Prog.models_empty q35) q37 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q38 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e
          (q36 i)) (@Transfer.Prog.models_empty q35) q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q42 :); have q44 := (@Transfer.Prog.fits q35 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock (Stage.e ρ.2).d)
          (fun ρ => Stage.stock ρ.2) q7 q40 (fun i => ⟨PUnit.unit, q36 i⟩) q38 q43 :); (Transfer.doneBase q35 _ q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type Stage) q45 :)
        let q65 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Table ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40 q39 (host p))
        let q66 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g
        have q71 := fun (q50 : ShelfModel.Stage) => have q69 := (fun (q51 : ShelfModel.Sample → Stage) (q52 : Rep q50 p q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q51
          (@Transfer.Prog.models_empty q50) q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q53 :); have q68 := (fun (q55 : Reidx q50) (q56 : (i : ShelfModel.Sample) → Gates (q51 (q55.run i)))
          (q57 : Rep q55.stage g q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q51 (q55.run i)) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q52 q55) :);
          have q59 := (@Transfer.Prog.models_push q55.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g (fun i => ⟨PUnit.unit, q51 (q55.run i)⟩) q56 q58 q57 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q32) _ q58 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q51 (q55.run i))) (@Transfer.Prog.models_empty q55.stage) q60 :);
          have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ q58 :); have q63 := (@Transfer.Prog.models_push q55.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40 q39 (host p) (fun i => ⟨PUnit.unit, Stage.e
          (q51 (q55.run i))⟩) (fun i => Stage.stock (q51 (q55.run i))) q61 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q63 :); have q67 := (@Transfer.Prog.fits q55.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q66 q65 (fun i => ⟨⟨PUnit.unit, q51 (q55.run i)⟩, q56 i⟩) q59 q64 :); (Transfer.doneBase q55.stage _ q67 :) :);
          (Transfer.discharge _ _ _ _ _ q54 q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 Type Stage) q69 :)
        have q73 := Transfer.doneClose _ _ q71
        have q88 := fun (q1 : ShelfModel.Stage) => have q86 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q83 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i))) (q6 : Rep q4.stage f q5) =>
          have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Gates ρ.2) _ _ q9 :); have q82 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage g q12) => have q79 := (fun (q14 : Reidx q11.stage)
          (q15 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run (q14.run i))))) (q16 : Rep q14.stage h q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q14.run i))))
          (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) :); have q18 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f (fun i => ⟨PUnit.unit, q2
          (q4.run (q11.run (q14.run i)))⟩) (fun i => q5 (q11.run (q14.run i))) q17 (Rep.reidx (Rep.reidx q6 q11) q14) :); have q20 := (@Transfer.Prog.models_push q14.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ =>
          Gates ρ.1.2) q8 q19 g (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run i)))⟩, q5 (q11.run (q14.run i))⟩) (fun i => q12 (q14.run i)) q18 (Rep.reidx q13 q14) :); have q21 := (@Transfer.Prog.models_push q14.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) q8 q19 g) h (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run
          (q11.run (q14.run i)))⟩, q5 (q11.run (q14.run i))⟩, q12 (q14.run i)⟩) q15 q20 q16 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => Gate (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Gate (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ Gate
          (Stage.stock ρ.1.1.1.2) ρ.2 ∧ ρ.2 = ρ.1.1.2 + ρ.1.2) _ _ q21 :); have q78 := (fun (q23 : Reidx q14.stage) (q24 : ∀ (i : ShelfModel.Sample), Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i)))))) (q5 (q11.run (q14.run
          (q23.run i)))) ∧ Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i)))))) (q12 (q14.run (q23.run i))) ∧ Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i)))))) (q15 (q23.run i)) ∧ q15 (q23.run i) = q5 (q11.run
          (q14.run (q23.run i))) + q12 (q14.run (q23.run i))) => have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q23.stage)
          (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q23)) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q2 (q4.run (q11.run (q14.run (q23.run i))))))
          (@Transfer.Prog.models_empty q23.stage) q33 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q23.stage)
          (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q23)) :); have q49 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40 q39 (host p) (fun i => ⟨PUnit.unit, Stage.e (q2
          (q4.run (q11.run (q14.run (q23.run i)))))⟩) (fun i => Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i)))))) q34 q48 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q71) _
          (@Transfer.Prog.models_push _ _ _ q8 q7 g _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q23))
          (@Rep.reidx _ q8 _ g _ (Rep.reidx q13 q14) q23)) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.2) q65 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ =>
          ρ.2) q66 q65 q73) _ (fun i => q12 (q14.run (q23.run i))) q49 q72 :); have q75 := (Transfer.Prog.tr_readProp _ (fun ρ => Gate ρ.1.2 ρ.2) _ _ q74 :); have q77 := (Transfer.finish _ _ q75 (fun (q76 : ShelfModel.Sample) => q0
          (q24 q76)) :); (Transfer.doneBase q23.stage _ q77 :) :); (Transfer.dischargeProof _ _ _ e _ q22 q78 :) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i)))
          (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q80 :); (Transfer.discharge _ _ _ _ _ q81 q79 :) :);
          (Transfer.discharge _ _ _ _ _ q10 q82 :) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Gates ρ.2) _ _ q84 :); (Transfer.discharge _ _ _ _ _ q85 q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q86 :)
        exact Transfer.doneClose _ _ q88); clear p a f g h play_add e; intro p f g h e); exact e.2.1
  · (suffices q0 : ∀ {x11 : Stage}, ∀ {x12 : Gates x11}, ∀ {x13 : Gates x11}, ∀ {x14 : Gates x11}, (Gate (Stage.stock x11) x12 ∧ Gate (Stage.stock x11) x13 ∧ Gate (Stage.stock x11) x14 ∧ x14 = x12 + x13) → @Gate ((Stage.e x11).d)
       (Stage.stock x11) (@HAdd.hAdd (Stock.Table (Stage.stock x11)) (Stock.Table (Stage.stock x11)) (Stock.Table (Stage.stock x11)) _ x12 x13) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
        let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
        let q19 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f
        have q32 := fun (q25 : ShelfModel.Stage) => have q30 := (fun (q26 : ShelfModel.Sample → Stage) (q27 : Rep q25 p q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q26
          (@Transfer.Prog.models_empty q25) q27 :); have q29 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ (fixed Env) _ q28 (@Transfer.tr_std q25 Type Env) :); (Transfer.doneBase q25 _ q29 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type Stage) q30 :)
        let q39 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p)
        let q40 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q39
        have q47 := fun (q35 : ShelfModel.Stage) => have q45 := (fun (q36 : ShelfModel.Sample → Stage) (q37 : Rep q35 p q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q36
          (@Transfer.Prog.models_empty q35) q37 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q38 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e
          (q36 i)) (@Transfer.Prog.models_empty q35) q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q42 :); have q44 := (@Transfer.Prog.fits q35 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock (Stage.e ρ.2).d)
          (fun ρ => Stage.stock ρ.2) q7 q40 (fun i => ⟨PUnit.unit, q36 i⟩) q38 q43 :); (Transfer.doneBase q35 _ q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type Stage) q45 :)
        let q65 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Table ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40 q39 (host p))
        have q70 := fun (q50 : ShelfModel.Stage) => have q68 := (fun (q51 : ShelfModel.Sample → Stage) (q52 : Rep q50 p q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q51
          (@Transfer.Prog.models_empty q50) q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q53 :); have q67 := (fun (q55 : Reidx q50) (q56 : (i : ShelfModel.Sample) → Gates (q51 (q55.run i)))
          (q57 : Rep q55.stage f q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q51 (q55.run i)) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q52 q55) :);
          have q59 := (@Transfer.Prog.models_push q55.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f (fun i => ⟨PUnit.unit, q51 (q55.run i)⟩) q56 q58 q57 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q32) _ q58 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q51 (q55.run i))) (@Transfer.Prog.models_empty q55.stage) q60 :);
          have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ q58 :); have q63 := (@Transfer.Prog.models_push q55.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40 q39 (host p) (fun i => ⟨PUnit.unit, Stage.e
          (q51 (q55.run i))⟩) (fun i => Stage.stock (q51 (q55.run i))) q61 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q63 :); have q66 := (@Transfer.Prog.fits q55.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q19 q65 (fun i => ⟨⟨PUnit.unit, q51 (q55.run i)⟩, q56 i⟩) q59 q64 :); (Transfer.doneBase q55.stage _ q66 :) :);
          (Transfer.discharge _ _ _ _ _ q54 q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 Type Stage) q68 :)
        have q72 := Transfer.doneClose _ _ q70
        let q89 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g
        have q94 := fun (q74 : ShelfModel.Stage) => have q92 := (fun (q75 : ShelfModel.Sample → Stage) (q76 : Rep q74 p q75) => have q77 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q75
          (@Transfer.Prog.models_empty q74) q76 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q77 :); have q91 := (fun (q79 : Reidx q74) (q80 : (i : ShelfModel.Sample) → Gates (q75 (q79.run i)))
          (q81 : Rep q79.stage g q80) => have q82 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q75 (q79.run i)) (@Transfer.Prog.models_empty q79.stage) (Rep.reidx q76 q79) :);
          have q83 := (@Transfer.Prog.models_push q79.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g (fun i => ⟨PUnit.unit, q75 (q79.run i)⟩) q80 q82 q81 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q32) _ q82 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q75 (q79.run i))) (@Transfer.Prog.models_empty q79.stage) q84 :);
          have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ q82 :); have q87 := (@Transfer.Prog.models_push q79.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40 q39 (host p) (fun i => ⟨PUnit.unit, Stage.e
          (q75 (q79.run i))⟩) (fun i => Stage.stock (q75 (q79.run i))) q85 q86 :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q87 :); have q90 := (@Transfer.Prog.fits q79.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q89 q65 (fun i => ⟨⟨PUnit.unit, q75 (q79.run i)⟩, q80 i⟩) q83 q88 :); (Transfer.doneBase q79.stage _ q90 :) :);
          (Transfer.discharge _ _ _ _ _ q78 q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74 Type Stage) q92 :)
        have q96 := Transfer.doneClose _ _ q94
        have q111 := fun (q1 : ShelfModel.Stage) => have q109 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q106 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i)))
          (q6 : Rep q4.stage f q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
          have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q9 :); have q105 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage g q12) => have q102 := (fun
          (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run (q14.run i))))) (q16 : Rep q14.stage h q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run
          (q11.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) :); have q18 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f
          (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run i)))⟩) (fun i => q5 (q11.run (q14.run i))) q17 (Rep.reidx (Rep.reidx q6 q11) q14) :); have q20 := (@Transfer.Prog.models_push q14.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) q8 q19 g (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run i)))⟩, q5 (q11.run (q14.run i))⟩) (fun i => q12 (q14.run i)) q18 (Rep.reidx q13 q14) :);
          have q21 := (@Transfer.Prog.models_push q14.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ =>
          Gates ρ.1.2) q8 q19 g) h (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run i)))⟩, q5 (q11.run (q14.run i))⟩, q12 (q14.run i)⟩) q15 q20 q16 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => Gate
          (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Gate (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ Gate (Stage.stock ρ.1.1.1.2) ρ.2 ∧ ρ.2 = ρ.1.1.2 + ρ.1.2) _ _ q21 :); have q101 := (fun (q23 : Reidx q14.stage) (q24 : ∀ (i : ShelfModel.Sample), Gate
          (Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i)))))) (q5 (q11.run (q14.run (q23.run i)))) ∧ Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i)))))) (q12 (q14.run (q23.run i))) ∧ Gate (Stage.stock (q2 (q4.run
          (q11.run (q14.run (q23.run i)))))) (q15 (q23.run i)) ∧ q15 (q23.run i) = q5 (q11.run (q14.run (q23.run i))) + q12 (q14.run (q23.run i))) => have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q23)) :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
          Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q2 (q4.run (q11.run (q14.run (q23.run i)))))) (@Transfer.Prog.models_empty q23.stage) q33 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q23)) :); have q49 := (@Transfer.Prog.models_push q23.stage
          ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40 q39 (host p) (fun i => ⟨PUnit.unit, Stage.e (q2 (q4.run (q11.run (q14.run (q23.run i)))))⟩) (fun i => Stage.stock (q2 (q4.run (q11.run (q14.run (q23.run i)))))) q34 q48 :);
          have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q70) _ (@Transfer.Prog.models_push _ _ _ q8 q7 f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q23.stage)
          (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q23)) (@Rep.reidx _ q8 _ f _ (Rep.reidx (Rep.reidx q6 q11) q14) q23)) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.2) q65 _
          (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q19 q65 q72) _ (fun i => q5 (q11.run (q14.run (q23.run i)))) q49 q71 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q94) _ (@Transfer.Prog.models_push _ _ _ q8 q7 g _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q11) q14) q23)) (@Rep.reidx _ q8 _ g _ (Rep.reidx q13 q14) q23)) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.1.2) q65 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2)
          (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q89 q65 q96) _ (fun i => q12 (q14.run (q23.run i))) q73 q95 :); have q98 := (Transfer.Prog.tr_readProp _ (fun ρ => Gate ρ.1.1.2 (ρ.1.2 + ρ.2)) _ _ q97 :); have q100 := (Transfer.finish _ _ q98
          (fun (q99 : ShelfModel.Sample) => q0 (q24 q99)) :); (Transfer.doneBase q23.stage _ q100 :) :); (Transfer.dischargeProof _ _ _ e _ q22 q101 :) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _
          (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q104 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q103 :);
          (Transfer.discharge _ _ _ _ _ q104 q102 :) :); (Transfer.discharge _ _ _ _ _ q10 q105 :) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q108 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q107 :); (Transfer.discharge _ _ _ _ _ q108 q106 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q109 :)
        exact Transfer.doneClose _ _ q111); clear p a f g h play_add e; intro p f g h e); exact e.2.2.2 ▸ e.2.2.1

theorem play_zero (e : (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) (fun ρ => (delta% ρ.2) = 0) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.readType
  ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p) f))) : a.play f = 0 := by
  apply (add_eq_left (a := a.play f)).mp
  symm
  apply a.play_add
  (suffices q0 : ∀ {p : Stage} {f : Gates p}, f = 0 → Gate (Stage.stock p) f ∧ Gate (Stage.stock p) f ∧ Gate (Stage.stock p) f ∧ f = f + f from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
      let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
      let q14 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f
      have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q21 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i))) (q6 : Rep q4.stage f q5) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (@Transfer.Prog.models_push q4.stage
        ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) q5 q9 q6 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 = 0) _ _ q10 :); have q20 := (fun (q12 : Reidx q4.stage)
        (q13 : ∀ (i : ShelfModel.Sample), q5 (q12.run i) = 0) => have q15 := (@Transfer.Prog.models_push q12.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) q8 q14 f (fun i => ⟨⟨PUnit.unit, q2 (q4.run
        (q12.run i))⟩, q5 (q12.run i)⟩) (fun i => q5 (q12.run i)) (@Transfer.Prog.models_push _ _ _ q8 q7 f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _
        (Rep.reidx q3 q4) q12)) (@Rep.reidx _ q8 _ f q5 q6 q12)) (Rep.reidx q6 q12) :); have q16 := (@Transfer.Prog.models_push q12.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) q8 q14 f) f (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q12.run i))⟩, q5 (q12.run i)⟩, q5 (q12.run i)⟩) (fun i => q5 (q12.run i)) q15
        (Rep.reidx q6 q12) :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => Gate (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Gate (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ Gate (Stage.stock ρ.1.1.1.2) ρ.2 ∧ ρ.2 = ρ.1.1.2 + ρ.1.2) _ _ q16 :);
        have q19 := (Transfer.finish _ _ q17 (fun (q18 : ShelfModel.Sample) => q0 (q13 q18)) :); (Transfer.doneBase q12.stage _ q19 :) :); (Transfer.dischargeProof _ _ _ e _ q11 q20 :) :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
        Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q22 :); (Transfer.discharge _ _ _ _ _ q23 q21 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q24 :)
      exact Transfer.doneClose _ _ q26); clear p a f play_zero e; intro p f e)
  rw [e]
  simp [Gate.zero]

theorem post (e : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) × ChipScalar (delta% (delta% ρ.1).2)) × Gates (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Gate (Stage.stock
  (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2) ∧ Scalar (Stage.stock (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% ρ.1).2) ∧ (delta% ρ.2) = Stock.post (Stage.stock
  (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% ρ.1).2) (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) × ChipScalar (delta% (delta% ρ.1).2)) (fun ρ => Gates
  (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) (fun ρ => ChipScalar (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) u) g))) :
    a.play g = (a.chip u).comp (a.play f) := by
  unfold play chip
  rw [←a.hostAction.post]
  · congr 1
    (suffices q0 : ∀ {x11 : Stage}, ∀ {x12 : Gates x11}, ∀ {x13 : ChipScalar x11}, ∀ {x14 : Gates x11}, (Gate (Stage.stock x11) x12 ∧ Scalar (Stage.stock x11) x13 ∧ x14 = Stock.post (Stage.stock x11) x13 x12) → @Eq (Stock.Table
       (Stage.stock x11)) x14 (Stock.post (Stage.stock x11) x13 x12) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Stage
        let q8 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p
        let q9 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8
        let q15 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8
        let q21 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q9 q8 f
        let q41 := fixed Env
        have q45 := fun (q37 : ShelfModel.Stage) => have q43 := (fun (q38 : ShelfModel.Sample → Stage) (q39 : Rep q37 p q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q38 (@Transfer.Prog.models_empty q37) q39 :);
          have q42 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ q41 _ q40 (@Transfer.tr_std q37 Type Env) :); (Transfer.doneBase q37 _ q42 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37 Type Stage) q43 :)
        let q52 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) q41 Transfer.Prog.empty (model p)
        let q53 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q52
        have q60 := fun (q48 : ShelfModel.Stage) => have q58 := (fun (q49 : ShelfModel.Sample → Stage) (q50 : Rep q48 p q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q49 (@Transfer.Prog.models_empty q48) q50 :);
          have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ q51 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Env) q41 _ (model p) _ (fun i => Stage.e (q49 i)) (@Transfer.Prog.models_empty q48) q54 :);
          have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q55 :); have q57 := (@Transfer.Prog.fits q48 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock (Stage.e ρ.2).d) (fun ρ => Stage.stock ρ.2) q8 q53 (fun i =>
          ⟨PUnit.unit, q49 i⟩) q51 q56 :); (Transfer.doneBase q48 _ q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 Type Stage) q58 :)
        let q64 := Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q53 q52 (host p)
        let q65 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Table ρ.2) q64
        have q70 := fun (q27 : ShelfModel.Stage) => have q68 := (fun (q28 : ShelfModel.Sample → Stage) (q29 : Rep q27 p q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q28 (@Transfer.Prog.models_empty q27) q29 :);
          have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q30 :); have q67 := (fun (q32 : Reidx q27) (q33 : (i : ShelfModel.Sample) → Gates (q28 (q32.run i))) (q34 : Rep q32.stage g q33) =>
          have q35 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q28 (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q29 q32) :); have q36 := (@Transfer.Prog.models_push q32.stage
          ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q9 q8 g (fun i => ⟨PUnit.unit, q28 (q32.run i)⟩) q33 q35 q34 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ q35 :);
          have q47 := (Transfer.Prog.models_push _ (fun ρ => Env) q41 _ (model p) _ (fun i => Stage.e (q28 (q32.run i))) (@Transfer.Prog.models_empty q32.stage) q46 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q60) _ q35 :); have q62 := (@Transfer.Prog.models_push q32.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q53 q52 (host p) (fun i => ⟨PUnit.unit, Stage.e (q28 (q32.run i))⟩) (fun i => Stage.stock (q28
          (q32.run i))) q47 q61 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q62 :); have q66 := (@Transfer.Prog.fits q32.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ =>
          ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q9 q8 g) q65 (fun i => ⟨⟨PUnit.unit, q28 (q32.run i)⟩, q33 i⟩) q36 q63 :); (Transfer.doneBase q32.stage _ q66 :) :);
          (Transfer.discharge _ _ _ _ _ q31 q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 Type Stage) q68 :)
        let q86 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Scalar ρ.2) q64
        let q87 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q15 q8 u
        have q107 := fun (q88 : ShelfModel.Stage) => have q105 := (fun (q89 : ShelfModel.Sample → Stage) (q90 : Rep q88 p q89) => have q91 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q89
          (@Transfer.Prog.models_empty q88) q90 :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q91 :); have q104 := (fun (q93 : Reidx q88) (q94 : (i : ShelfModel.Sample) → ChipScalar (q89 (q93.run i)))
          (q95 : Rep q93.stage u q94) => have q96 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q89 (q93.run i)) (@Transfer.Prog.models_empty q93.stage) (Rep.reidx q90 q93) :);
          have q97 := (@Transfer.Prog.models_push q93.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q15 q8 u (fun i => ⟨PUnit.unit, q89 (q93.run i)⟩) q94 q96 q95 :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q45) _ q96 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Env) q41 _ (model p) _ (fun i => Stage.e (q89 (q93.run i))) (@Transfer.Prog.models_empty q93.stage) q98 :);
          have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q60) _ q96 :); have q101 := (@Transfer.Prog.models_push q93.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q53 q52 (host p) (fun i =>
          ⟨PUnit.unit, Stage.e (q89 (q93.run i))⟩) (fun i => Stage.stock (q89 (q93.run i))) q99 q100 :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q101 :); have q103 := (@Transfer.Prog.fits q93.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => ρ.2) q87 q86 (fun i => ⟨⟨PUnit.unit, q89 (q93.run i)⟩, q94 i⟩) q97 q102 :); (Transfer.doneBase q93.stage _ q103 :) :);
          (Transfer.discharge _ _ _ _ _ q92 q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q88 Type Stage) q105 :)
        have q108 := Transfer.doneClose _ _ q107
        let q109 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => ρ.2) q87 q86 q108
        have q135 := fun (q116 : ShelfModel.Stage) => have q133 := (fun (q117 : ShelfModel.Sample → Stage) (q118 : Rep q116 p q117) => have q119 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q117
          (@Transfer.Prog.models_empty q116) q118 :); have q120 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q119 :); have q132 := (fun (q121 : Reidx q116) (q122 : (i : ShelfModel.Sample) → Gates (q117 (q121.run i)))
          (q123 : Rep q121.stage f q122) => have q124 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q117 (q121.run i)) (@Transfer.Prog.models_empty q121.stage) (Rep.reidx q118 q121) :);
          have q125 := (@Transfer.Prog.models_push q121.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q9 q8 f (fun i => ⟨PUnit.unit, q117 (q121.run i)⟩) q122 q124 q123 :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q45) _ q124 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Env) q41 _ (model p) _ (fun i => Stage.e (q117 (q121.run i))) (@Transfer.Prog.models_empty q121.stage) q126 :);
          have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q60) _ q124 :); have q129 := (@Transfer.Prog.models_push q121.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q53 q52 (host p) (fun i =>
          ⟨PUnit.unit, Stage.e (q117 (q121.run i))⟩) (fun i => Stage.stock (q117 (q121.run i))) q127 q128 :); have q130 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q129 :); have q131 := (@Transfer.Prog.fits q121.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q21 q65 (fun i => ⟨⟨PUnit.unit, q117 (q121.run i)⟩, q122 i⟩) q125 q130 :); (Transfer.doneBase q121.stage _ q131 :) :);
          (Transfer.discharge _ _ _ _ _ q120 q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q116 Type Stage) q133 :)
        have q136 := Transfer.doneClose _ _ q135
        let q137 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q21 q65 q136
        have q149 := fun (q72 : ShelfModel.Stage) => have q147 := (fun (q73 : ShelfModel.Sample → Env) (q74 : Rep q72 (model p) q73) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Env) q41 _ (model p) _ q73
          (@Transfer.Prog.models_empty q72) q74 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q75 :); have q146 := (fun (q77 : Reidx q72) (q78 : (i : ShelfModel.Sample) → Stock (q73 (q77.run i)).d)
          (q79 : Rep q77.stage (host p) q78) => have q80 := (Transfer.Prog.models_push _ (fun ρ => Env) q41 _ (model p) _ (fun i => q73 (q77.run i)) (@Transfer.Prog.models_empty q77.stage) (Rep.reidx q74 q77) :);
          have q81 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q53 _ (host p) _ q78 q80 q79 :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q81 :); have q145 := (fun (q83 : Reidx q77.stage)
          (q84 : (i : ShelfModel.Sample) → Stock.Scalar (q78 (q83.run i))) (q85 : Rep q83.stage q109 q84) => have q110 := (Transfer.Prog.models_push _ (fun ρ => Env) q41 _ (model p) _ (fun i => q73 (q77.run (q83.run i)))
          (@Transfer.Prog.models_empty q83.stage) (Rep.reidx (Rep.reidx q74 q77) q83) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q53 _ (host p) _ (fun i => q78 (q83.run i)) q110 (Rep.reidx q79 q83) :);
          have q112 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q111 :); have q144 := (fun (q113 : Reidx q83.stage) (q114 : (i : ShelfModel.Sample) → Stock.Table (q78 (q83.run (q113.run i))))
          (q115 : Rep q113.stage q137 q114) => have q138 := (Rep.reidx (Rep.reidx (Rep.reidx q74 q77) q83) q113 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Env) q41 _ (model p) _ (fun i => q73 (q77.run (q83.run (q113.run i))))
          (@Transfer.Prog.models_empty q113.stage) q138 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q53 _ (host p) _ (fun i => q78 (q83.run (q113.run i))) q139 (@Rep.reidx _ q53 _ _ _ (Rep.reidx q79 q83) q113) :);
          have q141 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.2) q86 _ q109 _ (fun i => q84 (q113.run i)) q140 (Rep.reidx q85 q113) :); have q142 := (Transfer.Prog.models_push _ (fun ρ =>
          Stock.Table ρ.1.2) q65 _ q137 _ q114 q141 q115 :); have q143 := (Transfer.Prog.fits _ (fun ρ => Stock.Table ρ.1.1.2) (fun ρ => Stock.post ρ.1.1.2 ρ.1.2 ρ.2) _ q65 _ q142 (@Transfer.Prog.rep_readType _ _ _ q64 _ q140) :);
          (Transfer.doneBase q113.stage _ q143 :) :); (Transfer.discharge _ _ _ _ _ q112 q144 :) :); (Transfer.discharge _ _ _ _ _ q82 q145 :) :); (Transfer.discharge _ _ _ _ _ q76 q146 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q72 Type Env) q147 :)
        have q171 := fun (q1 : ShelfModel.Stage) => have q169 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q166 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Gates (q2 (q5.run i)))
          (q7 : Rep q5.stage f q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.rep_readType _
          (fun ρ => ChipScalar ρ.2) _ _ q10 :); have q165 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → ChipScalar (q2 (q5.run (q12.run i)))) (q14 : Rep q12.stage u q13) => have q162 := (fun (q16 : Reidx q12.stage)
          (q17 : (i : ShelfModel.Sample) → Gates (q2 (q5.run (q12.run (q16.run i))))) (q18 : Rep q16.stage g q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run (q16.run i))))
          (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q16) :); have q20 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q9 q8 f (fun i => ⟨PUnit.unit, q2
          (q5.run (q12.run (q16.run i)))⟩) (fun i => q6 (q12.run (q16.run i))) q19 (Rep.reidx (Rep.reidx q7 q12) q16) :); have q22 := (@Transfer.Prog.models_push q16.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ =>
          ChipScalar ρ.1.2) q15 q21 u (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run (q16.run i)))⟩, q6 (q12.run (q16.run i))⟩) (fun i => q13 (q16.run i)) q20 (Rep.reidx q14 q16) :); have q23 := (@Transfer.Prog.models_push q16.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Gates ρ.1.1.2) q9 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q15 q21 u) g (fun i => ⟨⟨⟨PUnit.unit, q2
          (q5.run (q12.run (q16.run i)))⟩, q6 (q12.run (q16.run i))⟩, q13 (q16.run i)⟩) q17 q22 q18 :); have q24 := (@Transfer.Prog.tr_readProp q16.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) × Gates ρ.1.1.2) (fun ρ => Gate (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ ρ.2 = Stock.post
          (Stage.stock ρ.1.1.1.2) ρ.1.2 ρ.1.1.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Gates ρ.1.1.2) q9 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ =>
          ChipScalar ρ.1.2) q15 q21 u) g) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q16.run i)))⟩, q6 (q12.run (q16.run i))⟩, q13 (q16.run i)⟩, q17 i⟩) q23 :); have q161 := (fun (q25 : Reidx q16.stage)
          (q26 : ∀ (i : ShelfModel.Sample), Gate (Stage.stock (q2 (q5.run (q12.run (q16.run (q25.run i)))))) (q6 (q12.run (q16.run (q25.run i)))) ∧ Scalar (Stage.stock (q2 (q5.run (q12.run (q16.run (q25.run i)))))) (q13 (q16.run
          (q25.run i))) ∧ q17 (q25.run i) = Stock.post (Stage.stock (q2 (q5.run (q12.run (q16.run (q25.run i)))))) (q13 (q16.run (q25.run i))) (q6 (q12.run (q16.run (q25.run i))))) => have q71 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q70) _ (@Transfer.Prog.models_push _ _ _ q9 q8 g _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q5) q12) q16) q25)) (@Rep.reidx _ q9 _ g q17 q18 q25)) :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _
          (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q16) q25)) :); have q151 := (Transfer.Prog.models_push _ (fun ρ => Env) q41 _ (model p) _ (fun i => Stage.e (q2 (q5.run
          (q12.run (q16.run (q25.run i)))))) (@Transfer.Prog.models_empty q25.stage) q150 :); have q152 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q60) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _
          (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q16) q25)) :); have q153 := (@Transfer.Prog.models_push q25.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q53 q52
          (host p) (fun i => ⟨PUnit.unit, Stage.e (q2 (q5.run (q12.run (q16.run (q25.run i)))))⟩) (fun i => Stage.stock (q2 (q5.run (q12.run (q16.run (q25.run i)))))) q151 q152 :); have q154 := (Transfer.Prog.rep_read _ _ _ _ _ q108 _
          (@Transfer.Prog.models_push _ _ _ q15 q8 u _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q16) q25))
          (@Rep.reidx _ q15 _ u _ (Rep.reidx q14 q16) q25)) :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.2) q86 _ q109 _ (fun i => q13 (q16.run (q25.run i))) q153 q154 :);
          have q156 := (Transfer.Prog.rep_read _ _ _ _ _ q136 _ (@Transfer.Prog.models_push _ _ _ q9 q8 f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q5) q12) q16) q25)) (@Rep.reidx _ q9 _ f _ (Rep.reidx (Rep.reidx q7 q12) q16) q25)) :); have q157 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.1.2) q65 _ q137 _ (fun i => q6 (q12.run (q16.run
          (q25.run i)))) q155 q156 :); have q158 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q149) _ q157 :); have q160 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q71 q158) (fun (q159 : ShelfModel.Sample) => q0
          (q26 q159)) :); (Transfer.doneBase q25.stage _ q160 :) :); (Transfer.dischargeProof _ _ _ e _ q24 q161 :) :); have q163 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run i)))
          (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :); have q164 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q163 :); (Transfer.discharge _ _ _ _ _ q164 q162 :) :);
          (Transfer.discharge _ _ _ _ _ q11 q165 :) :); have q167 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q168 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Gates ρ.2) _ _ q167 :); (Transfer.discharge _ _ _ _ _ q168 q166 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q169 :)
        exact Transfer.doneClose _ _ q171); clear p a u f g post e; intro p f u g e); exact e.2.2
  all_goals (first
             | (suffices q0 : ∀ {p : Stage} {f : Gates p} {u : ChipScalar p} {g : Gates p}, Gate (Stage.stock p) f ∧ Scalar (Stage.stock p) u ∧ g = Stock.post (Stage.stock p) u f → Scalar (Stage.stock p) u from (by
                   set_option backward.isDefEq.respectTransparency false in
                   let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                   let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
                   let q14 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7
                   let q20 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f
                   have q33 := fun (q26 : ShelfModel.Stage) => have q31 := (fun (q27 : ShelfModel.Sample → Stage) (q28 : Rep q26 p q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q27
                     (@Transfer.Prog.models_empty q26) q28 :); have q30 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ (fixed Env) _ q29 (@Transfer.tr_std q26 Type Env) :); (Transfer.doneBase q26 _ q30 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type Stage) q31 :)
                   let q40 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p)
                   let q41 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40
                   have q48 := fun (q36 : ShelfModel.Stage) => have q46 := (fun (q37 : ShelfModel.Sample → Stage) (q38 : Rep q36 p q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q37
                     (@Transfer.Prog.models_empty q36) q38 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q39 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i =>
                     Stage.e (q37 i)) (@Transfer.Prog.models_empty q36) q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q43 :); have q45 := (@Transfer.Prog.fits q36 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock
                     (Stage.e ρ.2).d) (fun ρ => Stage.stock ρ.2) q7 q41 (fun i => ⟨PUnit.unit, q37 i⟩) q39 q44 :); (Transfer.doneBase q36 _ q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 Type Stage) q46 :)
                   let q66 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Scalar ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q41 q40 (host p))
                   let q67 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q14 q7 u
                   have q72 := fun (q51 : ShelfModel.Stage) => have q70 := (fun (q52 : ShelfModel.Sample → Stage) (q53 : Rep q51 p q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q52
                     (@Transfer.Prog.models_empty q51) q53 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q54 :); have q69 := (fun (q56 : Reidx q51) (q57 : (i : ShelfModel.Sample) → ChipScalar (q52 (q56.run i)))
                     (q58 : Rep q56.stage u q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q52 (q56.run i)) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx q53 q56) :);
                     have q60 := (@Transfer.Prog.models_push q56.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q14 q7 u (fun i => ⟨PUnit.unit, q52 (q56.run i)⟩) q57 q59 q58 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _
                     (Transfer.doneClose _ _ q33) _ q59 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q52 (q56.run i))) (@Transfer.Prog.models_empty q56.stage) q61 :);
                     have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q48) _ q59 :); have q64 := (@Transfer.Prog.models_push q56.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q41 q40 (host p) (fun i =>
                     ⟨PUnit.unit, Stage.e (q52 (q56.run i))⟩) (fun i => Stage.stock (q52 (q56.run i))) q62 q63 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q64 :); have q68 := (@Transfer.Prog.fits q56.stage
                     ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => ρ.2) q67 q66 (fun i => ⟨⟨PUnit.unit, q52 (q56.run i)⟩, q57 i⟩) q60 q65 :); (Transfer.doneBase q56.stage _ q68 :) :);
                     (Transfer.discharge _ _ _ _ _ q55 q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 Type Stage) q70 :)
                   have q74 := Transfer.doneClose _ _ q72
                   have q89 := fun (q1 : ShelfModel.Stage) => have q87 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q84 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i)))
                     (q6 : Rep q4.stage f q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                     have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q9 :); have q83 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run (q11.run i))))
                     (q13 : Rep q11.stage u q12) => have q80 := (fun (q15 : Reidx q11.stage) (q16 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run (q15.run i))))) (q17 : Rep q15.stage g q16) => have q18 := (Transfer.Prog.models_push _
                     (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) :);
                     have q19 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q15.run i)))⟩) (fun i => q5 (q11.run (q15.run i))) q18 (Rep.reidx
                     (Rep.reidx q6 q11) q15) :); have q21 := (@Transfer.Prog.models_push q15.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q14 q20 u (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run
                     (q15.run i)))⟩, q5 (q11.run (q15.run i))⟩) (fun i => q12 (q15.run i)) q19 (Rep.reidx q13 q15) :); have q22 := (@Transfer.Prog.models_push q15.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2)
                     (fun ρ => Gates ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q14 q20 u) g (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run i)))⟩, q5 (q11.run
                     (q15.run i))⟩, q12 (q15.run i)⟩) q16 q21 q17 :); have q23 := (@Transfer.Prog.tr_readProp q15.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) × Gates ρ.1.1.2) (fun ρ => Gate
                     (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ ρ.2 = Stock.post (Stage.stock ρ.1.1.1.2) ρ.1.2 ρ.1.1.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2)
                     (fun ρ => Gates ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q14 q20 u) g) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run i)))⟩, q5 (q11.run
                     (q15.run i))⟩, q12 (q15.run i)⟩, q16 i⟩) q22 :); have q79 := (fun (q24 : Reidx q15.stage) (q25 : ∀ (i : ShelfModel.Sample), Gate (Stage.stock (q2 (q4.run (q11.run (q15.run (q24.run i)))))) (q5 (q11.run (q15.run
                     (q24.run i)))) ∧ Scalar (Stage.stock (q2 (q4.run (q11.run (q15.run (q24.run i)))))) (q12 (q15.run (q24.run i))) ∧ q16 (q24.run i) = Stock.post (Stage.stock (q2 (q4.run (q11.run (q15.run (q24.run i)))))) (q12 (q15.run
                     (q24.run i))) (q5 (q11.run (q15.run (q24.run i))))) => have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _
                     (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q24)) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i =>
                     Stage.e (q2 (q4.run (q11.run (q15.run (q24.run i)))))) (@Transfer.Prog.models_empty q24.stage) q34 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q48) _ (@Transfer.Prog.models_push _
                     (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q24)) :); have q50 := (@Transfer.Prog.models_push q24.stage ((_ : PUnit.{1}) × Env)
                     (fun ρ => Stock ρ.2.d) q41 q40 (host p) (fun i => ⟨PUnit.unit, Stage.e (q2 (q4.run (q11.run (q15.run (q24.run i)))))⟩) (fun i => Stage.stock (q2 (q4.run (q11.run (q15.run (q24.run i)))))) q35 q49 :);
                     have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q72) _ (@Transfer.Prog.models_push _ _ _ q14 q7 u _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q24.stage)
                     (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q24)) (@Rep.reidx _ q14 _ u _ (Rep.reidx q13 q15) q24)) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.2) q66 _
                     (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => ρ.2) q67 q66 q74) _ (fun i => q12 (q15.run (q24.run i))) q50 q73 :); have q76 := (Transfer.Prog.tr_readProp _
                     (fun ρ => Scalar ρ.1.2 ρ.2) _ _ q75 :); have q78 := (Transfer.finish _ _ q76 (fun (q77 : ShelfModel.Sample) => q0 (q25 q77)) :); (Transfer.doneBase q24.stage _ q78 :) :);
                     (Transfer.dischargeProof _ _ _ e _ q23 q79 :) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx
                     (Rep.reidx q3 q4) q11) :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q81 :); (Transfer.discharge _ _ _ _ _ q82 q80 :) :); (Transfer.discharge _ _ _ _ _ q10 q83 :) :);
                     have q85 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q85 :);
                     (Transfer.discharge _ _ _ _ _ q86 q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q87 :)
                   exact Transfer.doneClose _ _ q89); clear p a u f g post e; intro p f u g e)
             | (suffices q0 : ∀ {p : Stage} {f : Gates p} {u : ChipScalar p} {g : Gates p}, Gate (Stage.stock p) f ∧ Scalar (Stage.stock p) u ∧ g = Stock.post (Stage.stock p) u f → Gate (Stage.stock p) f from (by
                   set_option backward.isDefEq.respectTransparency false in
                   let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                   let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
                   let q14 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7
                   let q20 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f
                   have q33 := fun (q26 : ShelfModel.Stage) => have q31 := (fun (q27 : ShelfModel.Sample → Stage) (q28 : Rep q26 p q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q27
                     (@Transfer.Prog.models_empty q26) q28 :); have q30 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ (fixed Env) _ q29 (@Transfer.tr_std q26 Type Env) :); (Transfer.doneBase q26 _ q30 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type Stage) q31 :)
                   let q40 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p)
                   let q41 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40
                   have q48 := fun (q36 : ShelfModel.Stage) => have q46 := (fun (q37 : ShelfModel.Sample → Stage) (q38 : Rep q36 p q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q37
                     (@Transfer.Prog.models_empty q36) q38 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q39 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i =>
                     Stage.e (q37 i)) (@Transfer.Prog.models_empty q36) q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q43 :); have q45 := (@Transfer.Prog.fits q36 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock
                     (Stage.e ρ.2).d) (fun ρ => Stage.stock ρ.2) q7 q41 (fun i => ⟨PUnit.unit, q37 i⟩) q39 q44 :); (Transfer.doneBase q36 _ q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 Type Stage) q46 :)
                   let q66 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Table ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q41 q40 (host p))
                   have q71 := fun (q51 : ShelfModel.Stage) => have q69 := (fun (q52 : ShelfModel.Sample → Stage) (q53 : Rep q51 p q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q52
                     (@Transfer.Prog.models_empty q51) q53 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q54 :); have q68 := (fun (q56 : Reidx q51) (q57 : (i : ShelfModel.Sample) → Gates (q52 (q56.run i)))
                     (q58 : Rep q56.stage f q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q52 (q56.run i)) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx q53 q56) :);
                     have q60 := (@Transfer.Prog.models_push q56.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f (fun i => ⟨PUnit.unit, q52 (q56.run i)⟩) q57 q59 q58 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _
                     (Transfer.doneClose _ _ q33) _ q59 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q52 (q56.run i))) (@Transfer.Prog.models_empty q56.stage) q61 :);
                     have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q48) _ q59 :); have q64 := (@Transfer.Prog.models_push q56.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q41 q40 (host p) (fun i =>
                     ⟨PUnit.unit, Stage.e (q52 (q56.run i))⟩) (fun i => Stage.stock (q52 (q56.run i))) q62 q63 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q64 :); have q67 := (@Transfer.Prog.fits q56.stage
                     ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q20 q66 (fun i => ⟨⟨PUnit.unit, q52 (q56.run i)⟩, q57 i⟩) q60 q65 :); (Transfer.doneBase q56.stage _ q67 :) :);
                     (Transfer.discharge _ _ _ _ _ q55 q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 Type Stage) q69 :)
                   have q73 := Transfer.doneClose _ _ q71
                   have q88 := fun (q1 : ShelfModel.Stage) => have q86 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q83 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i)))
                     (q6 : Rep q4.stage f q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                     have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q9 :); have q82 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run (q11.run i))))
                     (q13 : Rep q11.stage u q12) => have q79 := (fun (q15 : Reidx q11.stage) (q16 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run (q15.run i))))) (q17 : Rep q15.stage g q16) => have q18 := (Transfer.Prog.models_push _
                     (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) :);
                     have q19 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q15.run i)))⟩) (fun i => q5 (q11.run (q15.run i))) q18 (Rep.reidx
                     (Rep.reidx q6 q11) q15) :); have q21 := (@Transfer.Prog.models_push q15.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q14 q20 u (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run
                     (q15.run i)))⟩, q5 (q11.run (q15.run i))⟩) (fun i => q12 (q15.run i)) q19 (Rep.reidx q13 q15) :); have q22 := (@Transfer.Prog.models_push q15.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2)
                     (fun ρ => Gates ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q14 q20 u) g (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run i)))⟩, q5 (q11.run
                     (q15.run i))⟩, q12 (q15.run i)⟩) q16 q21 q17 :); have q23 := (@Transfer.Prog.tr_readProp q15.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) × Gates ρ.1.1.2) (fun ρ => Gate
                     (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ ρ.2 = Stock.post (Stage.stock ρ.1.1.1.2) ρ.1.2 ρ.1.1.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2)
                     (fun ρ => Gates ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q14 q20 u) g) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run i)))⟩, q5 (q11.run
                     (q15.run i))⟩, q12 (q15.run i)⟩, q16 i⟩) q22 :); have q78 := (fun (q24 : Reidx q15.stage) (q25 : ∀ (i : ShelfModel.Sample), Gate (Stage.stock (q2 (q4.run (q11.run (q15.run (q24.run i)))))) (q5 (q11.run (q15.run
                     (q24.run i)))) ∧ Scalar (Stage.stock (q2 (q4.run (q11.run (q15.run (q24.run i)))))) (q12 (q15.run (q24.run i))) ∧ q16 (q24.run i) = Stock.post (Stage.stock (q2 (q4.run (q11.run (q15.run (q24.run i)))))) (q12 (q15.run
                     (q24.run i))) (q5 (q11.run (q15.run (q24.run i))))) => have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _
                     (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q24)) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i =>
                     Stage.e (q2 (q4.run (q11.run (q15.run (q24.run i)))))) (@Transfer.Prog.models_empty q24.stage) q34 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q48) _ (@Transfer.Prog.models_push _
                     (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q24)) :); have q50 := (@Transfer.Prog.models_push q24.stage ((_ : PUnit.{1}) × Env)
                     (fun ρ => Stock ρ.2.d) q41 q40 (host p) (fun i => ⟨PUnit.unit, Stage.e (q2 (q4.run (q11.run (q15.run (q24.run i)))))⟩) (fun i => Stage.stock (q2 (q4.run (q11.run (q15.run (q24.run i)))))) q35 q49 :);
                     have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q71) _ (@Transfer.Prog.models_push _ _ _ q8 q7 f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q24.stage)
                     (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q24)) (@Rep.reidx _ q8 _ f _ (Rep.reidx (Rep.reidx q6 q11) q15) q24)) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.2) q66 _
                     (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q20 q66 q73) _ (fun i => q5 (q11.run (q15.run (q24.run i)))) q50 q72 :); have q75 := (Transfer.Prog.tr_readProp _
                     (fun ρ => Gate ρ.1.2 ρ.2) _ _ q74 :); have q77 := (Transfer.finish _ _ q75 (fun (q76 : ShelfModel.Sample) => q0 (q25 q76)) :); (Transfer.doneBase q24.stage _ q77 :) :); (Transfer.dischargeProof _ _ _ e _ q23 q78 :) :);
                     have q80 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :);
                     have q81 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q80 :); (Transfer.discharge _ _ _ _ _ q81 q79 :) :); (Transfer.discharge _ _ _ _ _ q10 q82 :) :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
                     Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q84 :); (Transfer.discharge _ _ _ _ _ q85 q83 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q86 :)
                   exact Transfer.doneClose _ _ q88); clear p a u f g post e; intro p f u g e)); first | exact e.1 | exact e.2.1

theorem pre (e : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) × ChipScalar (delta% (delta% ρ.1).2)) × Gates (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Gate (Stage.stock
  (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2) ∧ Scalar (Stage.stock (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% ρ.1).2) ∧ (delta% ρ.2) = Stock.pre (Stage.stock
  (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) × ChipScalar (delta% (delta% ρ.1).2)) (fun ρ => Gates
  (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) (fun ρ => ChipScalar (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) u) g))) :
    a.play g = (a.play f).comp (a.chip u) := by
  unfold play chip
  rw [←a.hostAction.pre]
  · congr 1
    (suffices q0 : ∀ {x11 : Stage}, ∀ {x12 : Gates x11}, ∀ {x13 : ChipScalar x11}, ∀ {x14 : Gates x11}, (Gate (Stage.stock x11) x12 ∧ Scalar (Stage.stock x11) x13 ∧ x14 = Stock.pre (Stage.stock x11) x12 x13) → @Eq (Stock.Table
       (Stage.stock x11)) x14 (Stock.pre (Stage.stock x11) x12 x13) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Stage
        let q8 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p
        let q9 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8
        let q15 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8
        let q21 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q9 q8 f
        let q41 := fixed Env
        have q45 := fun (q37 : ShelfModel.Stage) => have q43 := (fun (q38 : ShelfModel.Sample → Stage) (q39 : Rep q37 p q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q38 (@Transfer.Prog.models_empty q37) q39 :);
          have q42 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ q41 _ q40 (@Transfer.tr_std q37 Type Env) :); (Transfer.doneBase q37 _ q42 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37 Type Stage) q43 :)
        let q52 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) q41 Transfer.Prog.empty (model p)
        let q53 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q52
        have q60 := fun (q48 : ShelfModel.Stage) => have q58 := (fun (q49 : ShelfModel.Sample → Stage) (q50 : Rep q48 p q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q49 (@Transfer.Prog.models_empty q48) q50 :);
          have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ q51 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Env) q41 _ (model p) _ (fun i => Stage.e (q49 i)) (@Transfer.Prog.models_empty q48) q54 :);
          have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q55 :); have q57 := (@Transfer.Prog.fits q48 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock (Stage.e ρ.2).d) (fun ρ => Stage.stock ρ.2) q8 q53 (fun i =>
          ⟨PUnit.unit, q49 i⟩) q51 q56 :); (Transfer.doneBase q48 _ q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 Type Stage) q58 :)
        let q64 := Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q53 q52 (host p)
        let q65 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Table ρ.2) q64
        have q70 := fun (q27 : ShelfModel.Stage) => have q68 := (fun (q28 : ShelfModel.Sample → Stage) (q29 : Rep q27 p q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q28 (@Transfer.Prog.models_empty q27) q29 :);
          have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q30 :); have q67 := (fun (q32 : Reidx q27) (q33 : (i : ShelfModel.Sample) → Gates (q28 (q32.run i))) (q34 : Rep q32.stage g q33) =>
          have q35 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q28 (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q29 q32) :); have q36 := (@Transfer.Prog.models_push q32.stage
          ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q9 q8 g (fun i => ⟨PUnit.unit, q28 (q32.run i)⟩) q33 q35 q34 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ q35 :);
          have q47 := (Transfer.Prog.models_push _ (fun ρ => Env) q41 _ (model p) _ (fun i => Stage.e (q28 (q32.run i))) (@Transfer.Prog.models_empty q32.stage) q46 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q60) _ q35 :); have q62 := (@Transfer.Prog.models_push q32.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q53 q52 (host p) (fun i => ⟨PUnit.unit, Stage.e (q28 (q32.run i))⟩) (fun i => Stage.stock (q28
          (q32.run i))) q47 q61 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q62 :); have q66 := (@Transfer.Prog.fits q32.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ =>
          ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q9 q8 g) q65 (fun i => ⟨⟨PUnit.unit, q28 (q32.run i)⟩, q33 i⟩) q36 q63 :); (Transfer.doneBase q32.stage _ q66 :) :);
          (Transfer.discharge _ _ _ _ _ q31 q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 Type Stage) q68 :)
        have q105 := fun (q86 : ShelfModel.Stage) => have q103 := (fun (q87 : ShelfModel.Sample → Stage) (q88 : Rep q86 p q87) => have q89 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q87
          (@Transfer.Prog.models_empty q86) q88 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q89 :); have q102 := (fun (q91 : Reidx q86) (q92 : (i : ShelfModel.Sample) → Gates (q87 (q91.run i)))
          (q93 : Rep q91.stage f q92) => have q94 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q87 (q91.run i)) (@Transfer.Prog.models_empty q91.stage) (Rep.reidx q88 q91) :);
          have q95 := (@Transfer.Prog.models_push q91.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q9 q8 f (fun i => ⟨PUnit.unit, q87 (q91.run i)⟩) q92 q94 q93 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q45) _ q94 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Env) q41 _ (model p) _ (fun i => Stage.e (q87 (q91.run i))) (@Transfer.Prog.models_empty q91.stage) q96 :);
          have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q60) _ q94 :); have q99 := (@Transfer.Prog.models_push q91.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q53 q52 (host p) (fun i => ⟨PUnit.unit, Stage.e
          (q87 (q91.run i))⟩) (fun i => Stage.stock (q87 (q91.run i))) q97 q98 :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q99 :); have q101 := (@Transfer.Prog.fits q91.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q21 q65 (fun i => ⟨⟨PUnit.unit, q87 (q91.run i)⟩, q92 i⟩) q95 q100 :); (Transfer.doneBase q91.stage _ q101 :) :);
          (Transfer.discharge _ _ _ _ _ q90 q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q86 Type Stage) q103 :)
        have q106 := Transfer.doneClose _ _ q105
        let q107 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q21 q65 q106
        let q114 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Scalar ρ.2) q64
        let q115 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q15 q8 u
        have q135 := fun (q116 : ShelfModel.Stage) => have q133 := (fun (q117 : ShelfModel.Sample → Stage) (q118 : Rep q116 p q117) => have q119 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q117
          (@Transfer.Prog.models_empty q116) q118 :); have q120 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q119 :); have q132 := (fun (q121 : Reidx q116) (q122 : (i : ShelfModel.Sample) → ChipScalar (q117 (q121.run i)))
          (q123 : Rep q121.stage u q122) => have q124 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q117 (q121.run i)) (@Transfer.Prog.models_empty q121.stage) (Rep.reidx q118 q121) :);
          have q125 := (@Transfer.Prog.models_push q121.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q15 q8 u (fun i => ⟨PUnit.unit, q117 (q121.run i)⟩) q122 q124 q123 :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q45) _ q124 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Env) q41 _ (model p) _ (fun i => Stage.e (q117 (q121.run i))) (@Transfer.Prog.models_empty q121.stage) q126 :);
          have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q60) _ q124 :); have q129 := (@Transfer.Prog.models_push q121.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q53 q52 (host p) (fun i =>
          ⟨PUnit.unit, Stage.e (q117 (q121.run i))⟩) (fun i => Stage.stock (q117 (q121.run i))) q127 q128 :); have q130 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q129 :); have q131 := (@Transfer.Prog.fits q121.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => ρ.2) q115 q114 (fun i => ⟨⟨PUnit.unit, q117 (q121.run i)⟩, q122 i⟩) q125 q130 :); (Transfer.doneBase q121.stage _ q131 :) :);
          (Transfer.discharge _ _ _ _ _ q120 q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q116 Type Stage) q133 :)
        have q136 := Transfer.doneClose _ _ q135
        let q137 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => ρ.2) q115 q114 q136
        have q149 := fun (q72 : ShelfModel.Stage) => have q147 := (fun (q73 : ShelfModel.Sample → Env) (q74 : Rep q72 (model p) q73) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Env) q41 _ (model p) _ q73
          (@Transfer.Prog.models_empty q72) q74 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q75 :); have q146 := (fun (q77 : Reidx q72) (q78 : (i : ShelfModel.Sample) → Stock (q73 (q77.run i)).d)
          (q79 : Rep q77.stage (host p) q78) => have q80 := (Transfer.Prog.models_push _ (fun ρ => Env) q41 _ (model p) _ (fun i => q73 (q77.run i)) (@Transfer.Prog.models_empty q77.stage) (Rep.reidx q74 q77) :);
          have q81 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q53 _ (host p) _ q78 q80 q79 :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q81 :); have q145 := (fun (q83 : Reidx q77.stage)
          (q84 : (i : ShelfModel.Sample) → Stock.Table (q78 (q83.run i))) (q85 : Rep q83.stage q107 q84) => have q108 := (Transfer.Prog.models_push _ (fun ρ => Env) q41 _ (model p) _ (fun i => q73 (q77.run (q83.run i)))
          (@Transfer.Prog.models_empty q83.stage) (Rep.reidx (Rep.reidx q74 q77) q83) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q53 _ (host p) _ (fun i => q78 (q83.run i)) q108 (Rep.reidx q79 q83) :);
          have q110 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q109 :); have q144 := (fun (q111 : Reidx q83.stage) (q112 : (i : ShelfModel.Sample) → Stock.Scalar (q78 (q83.run (q111.run i))))
          (q113 : Rep q111.stage q137 q112) => have q138 := (Rep.reidx (Rep.reidx (Rep.reidx q74 q77) q83) q111 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Env) q41 _ (model p) _ (fun i => q73 (q77.run (q83.run (q111.run i))))
          (@Transfer.Prog.models_empty q111.stage) q138 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q53 _ (host p) _ (fun i => q78 (q83.run (q111.run i))) q139 (@Rep.reidx _ q53 _ _ _ (Rep.reidx q79 q83) q111) :);
          have q141 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.2) q65 _ q107 _ (fun i => q84 (q111.run i)) q140 (Rep.reidx q85 q111) :); have q142 := (Transfer.Prog.models_push _ (fun ρ =>
          Stock.Scalar ρ.1.2) q114 _ q137 _ q112 q141 q113 :); have q143 := (Transfer.Prog.fits _ (fun ρ => Stock.Table ρ.1.1.2) (fun ρ => Stock.pre ρ.1.1.2 ρ.1.2 ρ.2) _ q65 _ q142 (@Transfer.Prog.rep_readType _ _ _ q64 _ q140) :);
          (Transfer.doneBase q111.stage _ q143 :) :); (Transfer.discharge _ _ _ _ _ q110 q144 :) :); (Transfer.discharge _ _ _ _ _ q82 q145 :) :); (Transfer.discharge _ _ _ _ _ q76 q146 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q72 Type Env) q147 :)
        have q171 := fun (q1 : ShelfModel.Stage) => have q169 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q166 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Gates (q2 (q5.run i)))
          (q7 : Rep q5.stage f q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.rep_readType _
          (fun ρ => ChipScalar ρ.2) _ _ q10 :); have q165 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → ChipScalar (q2 (q5.run (q12.run i)))) (q14 : Rep q12.stage u q13) => have q162 := (fun (q16 : Reidx q12.stage)
          (q17 : (i : ShelfModel.Sample) → Gates (q2 (q5.run (q12.run (q16.run i))))) (q18 : Rep q16.stage g q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run (q16.run i))))
          (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q16) :); have q20 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q9 q8 f (fun i => ⟨PUnit.unit, q2
          (q5.run (q12.run (q16.run i)))⟩) (fun i => q6 (q12.run (q16.run i))) q19 (Rep.reidx (Rep.reidx q7 q12) q16) :); have q22 := (@Transfer.Prog.models_push q16.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ =>
          ChipScalar ρ.1.2) q15 q21 u (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run (q16.run i)))⟩, q6 (q12.run (q16.run i))⟩) (fun i => q13 (q16.run i)) q20 (Rep.reidx q14 q16) :); have q23 := (@Transfer.Prog.models_push q16.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Gates ρ.1.1.2) q9 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q15 q21 u) g (fun i => ⟨⟨⟨PUnit.unit, q2
          (q5.run (q12.run (q16.run i)))⟩, q6 (q12.run (q16.run i))⟩, q13 (q16.run i)⟩) q17 q22 q18 :); have q24 := (@Transfer.Prog.tr_readProp q16.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) × Gates ρ.1.1.2) (fun ρ => Gate (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ ρ.2 = Stock.pre
          (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ρ.1.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Gates ρ.1.1.2) q9 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ =>
          ChipScalar ρ.1.2) q15 q21 u) g) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q16.run i)))⟩, q6 (q12.run (q16.run i))⟩, q13 (q16.run i)⟩, q17 i⟩) q23 :); have q161 := (fun (q25 : Reidx q16.stage)
          (q26 : ∀ (i : ShelfModel.Sample), Gate (Stage.stock (q2 (q5.run (q12.run (q16.run (q25.run i)))))) (q6 (q12.run (q16.run (q25.run i)))) ∧ Scalar (Stage.stock (q2 (q5.run (q12.run (q16.run (q25.run i)))))) (q13 (q16.run
          (q25.run i))) ∧ q17 (q25.run i) = Stock.pre (Stage.stock (q2 (q5.run (q12.run (q16.run (q25.run i)))))) (q6 (q12.run (q16.run (q25.run i)))) (q13 (q16.run (q25.run i)))) => have q71 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q70) _ (@Transfer.Prog.models_push _ _ _ q9 q8 g _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q5) q12) q16) q25)) (@Rep.reidx _ q9 _ g q17 q18 q25)) :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _
          (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q16) q25)) :); have q151 := (Transfer.Prog.models_push _ (fun ρ => Env) q41 _ (model p) _ (fun i => Stage.e (q2 (q5.run
          (q12.run (q16.run (q25.run i)))))) (@Transfer.Prog.models_empty q25.stage) q150 :); have q152 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q60) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _
          (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q16) q25)) :); have q153 := (@Transfer.Prog.models_push q25.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q53 q52
          (host p) (fun i => ⟨PUnit.unit, Stage.e (q2 (q5.run (q12.run (q16.run (q25.run i)))))⟩) (fun i => Stage.stock (q2 (q5.run (q12.run (q16.run (q25.run i)))))) q151 q152 :); have q154 := (Transfer.Prog.rep_read _ _ _ _ _ q106 _
          (@Transfer.Prog.models_push _ _ _ q9 q8 f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q16) q25))
          (@Rep.reidx _ q9 _ f _ (Rep.reidx (Rep.reidx q7 q12) q16) q25)) :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.2) q65 _ q107 _ (fun i => q6 (q12.run (q16.run (q25.run i)))) q153 q154 :);
          have q156 := (Transfer.Prog.rep_read _ _ _ _ _ q136 _ (@Transfer.Prog.models_push _ _ _ q15 q8 u _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q5) q12) q16) q25)) (@Rep.reidx _ q15 _ u _ (Rep.reidx q14 q16) q25)) :); have q157 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.1.2) q114 _ q137 _ (fun i => q13 (q16.run
          (q25.run i))) q155 q156 :); have q158 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q149) _ q157 :); have q160 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q71 q158) (fun (q159 : ShelfModel.Sample) => q0
          (q26 q159)) :); (Transfer.doneBase q25.stage _ q160 :) :); (Transfer.dischargeProof _ _ _ e _ q24 q161 :) :); have q163 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run i)))
          (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :); have q164 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q163 :); (Transfer.discharge _ _ _ _ _ q164 q162 :) :);
          (Transfer.discharge _ _ _ _ _ q11 q165 :) :); have q167 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q168 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Gates ρ.2) _ _ q167 :); (Transfer.discharge _ _ _ _ _ q168 q166 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q169 :)
        exact Transfer.doneClose _ _ q171); clear p a u f g pre e; intro p f u g e); exact e.2.2
  all_goals (first
             | (suffices q0 : ∀ {p : Stage} {f : Gates p} {u : ChipScalar p} {g : Gates p}, Gate (Stage.stock p) f ∧ Scalar (Stage.stock p) u ∧ g = Stock.pre (Stage.stock p) f u → Gate (Stage.stock p) f from (by
                   set_option backward.isDefEq.respectTransparency false in
                   let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                   let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
                   let q14 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7
                   let q20 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f
                   have q33 := fun (q26 : ShelfModel.Stage) => have q31 := (fun (q27 : ShelfModel.Sample → Stage) (q28 : Rep q26 p q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q27
                     (@Transfer.Prog.models_empty q26) q28 :); have q30 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ (fixed Env) _ q29 (@Transfer.tr_std q26 Type Env) :); (Transfer.doneBase q26 _ q30 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type Stage) q31 :)
                   let q40 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p)
                   let q41 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40
                   have q48 := fun (q36 : ShelfModel.Stage) => have q46 := (fun (q37 : ShelfModel.Sample → Stage) (q38 : Rep q36 p q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q37
                     (@Transfer.Prog.models_empty q36) q38 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q39 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i =>
                     Stage.e (q37 i)) (@Transfer.Prog.models_empty q36) q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q43 :); have q45 := (@Transfer.Prog.fits q36 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock
                     (Stage.e ρ.2).d) (fun ρ => Stage.stock ρ.2) q7 q41 (fun i => ⟨PUnit.unit, q37 i⟩) q39 q44 :); (Transfer.doneBase q36 _ q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 Type Stage) q46 :)
                   let q66 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Table ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q41 q40 (host p))
                   have q71 := fun (q51 : ShelfModel.Stage) => have q69 := (fun (q52 : ShelfModel.Sample → Stage) (q53 : Rep q51 p q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q52
                     (@Transfer.Prog.models_empty q51) q53 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q54 :); have q68 := (fun (q56 : Reidx q51) (q57 : (i : ShelfModel.Sample) → Gates (q52 (q56.run i)))
                     (q58 : Rep q56.stage f q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q52 (q56.run i)) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx q53 q56) :);
                     have q60 := (@Transfer.Prog.models_push q56.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f (fun i => ⟨PUnit.unit, q52 (q56.run i)⟩) q57 q59 q58 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _
                     (Transfer.doneClose _ _ q33) _ q59 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q52 (q56.run i))) (@Transfer.Prog.models_empty q56.stage) q61 :);
                     have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q48) _ q59 :); have q64 := (@Transfer.Prog.models_push q56.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q41 q40 (host p) (fun i =>
                     ⟨PUnit.unit, Stage.e (q52 (q56.run i))⟩) (fun i => Stage.stock (q52 (q56.run i))) q62 q63 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q64 :); have q67 := (@Transfer.Prog.fits q56.stage
                     ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q20 q66 (fun i => ⟨⟨PUnit.unit, q52 (q56.run i)⟩, q57 i⟩) q60 q65 :); (Transfer.doneBase q56.stage _ q67 :) :);
                     (Transfer.discharge _ _ _ _ _ q55 q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 Type Stage) q69 :)
                   have q73 := Transfer.doneClose _ _ q71
                   have q88 := fun (q1 : ShelfModel.Stage) => have q86 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q83 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i)))
                     (q6 : Rep q4.stage f q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                     have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q9 :); have q82 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run (q11.run i))))
                     (q13 : Rep q11.stage u q12) => have q79 := (fun (q15 : Reidx q11.stage) (q16 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run (q15.run i))))) (q17 : Rep q15.stage g q16) => have q18 := (Transfer.Prog.models_push _
                     (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) :);
                     have q19 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q15.run i)))⟩) (fun i => q5 (q11.run (q15.run i))) q18 (Rep.reidx
                     (Rep.reidx q6 q11) q15) :); have q21 := (@Transfer.Prog.models_push q15.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q14 q20 u (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run
                     (q15.run i)))⟩, q5 (q11.run (q15.run i))⟩) (fun i => q12 (q15.run i)) q19 (Rep.reidx q13 q15) :); have q22 := (@Transfer.Prog.models_push q15.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2)
                     (fun ρ => Gates ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q14 q20 u) g (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run i)))⟩, q5 (q11.run
                     (q15.run i))⟩, q12 (q15.run i)⟩) q16 q21 q17 :); have q23 := (@Transfer.Prog.tr_readProp q15.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) × Gates ρ.1.1.2) (fun ρ => Gate
                     (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ ρ.2 = Stock.pre (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ρ.1.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2)
                     (fun ρ => Gates ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q14 q20 u) g) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run i)))⟩, q5 (q11.run
                     (q15.run i))⟩, q12 (q15.run i)⟩, q16 i⟩) q22 :); have q78 := (fun (q24 : Reidx q15.stage) (q25 : ∀ (i : ShelfModel.Sample), Gate (Stage.stock (q2 (q4.run (q11.run (q15.run (q24.run i)))))) (q5 (q11.run (q15.run
                     (q24.run i)))) ∧ Scalar (Stage.stock (q2 (q4.run (q11.run (q15.run (q24.run i)))))) (q12 (q15.run (q24.run i))) ∧ q16 (q24.run i) = Stock.pre (Stage.stock (q2 (q4.run (q11.run (q15.run (q24.run i)))))) (q5 (q11.run
                     (q15.run (q24.run i)))) (q12 (q15.run (q24.run i)))) => have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _
                     (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q24)) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i =>
                     Stage.e (q2 (q4.run (q11.run (q15.run (q24.run i)))))) (@Transfer.Prog.models_empty q24.stage) q34 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q48) _ (@Transfer.Prog.models_push _
                     (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q24)) :); have q50 := (@Transfer.Prog.models_push q24.stage ((_ : PUnit.{1}) × Env)
                     (fun ρ => Stock ρ.2.d) q41 q40 (host p) (fun i => ⟨PUnit.unit, Stage.e (q2 (q4.run (q11.run (q15.run (q24.run i)))))⟩) (fun i => Stage.stock (q2 (q4.run (q11.run (q15.run (q24.run i)))))) q35 q49 :);
                     have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q71) _ (@Transfer.Prog.models_push _ _ _ q8 q7 f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q24.stage)
                     (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q24)) (@Rep.reidx _ q8 _ f _ (Rep.reidx (Rep.reidx q6 q11) q15) q24)) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.2) q66 _
                     (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q20 q66 q73) _ (fun i => q5 (q11.run (q15.run (q24.run i)))) q50 q72 :); have q75 := (Transfer.Prog.tr_readProp _
                     (fun ρ => Gate ρ.1.2 ρ.2) _ _ q74 :); have q77 := (Transfer.finish _ _ q75 (fun (q76 : ShelfModel.Sample) => q0 (q25 q76)) :); (Transfer.doneBase q24.stage _ q77 :) :); (Transfer.dischargeProof _ _ _ e _ q23 q78 :) :);
                     have q80 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :);
                     have q81 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q80 :); (Transfer.discharge _ _ _ _ _ q81 q79 :) :); (Transfer.discharge _ _ _ _ _ q10 q82 :) :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
                     Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q84 :); (Transfer.discharge _ _ _ _ _ q85 q83 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q86 :)
                   exact Transfer.doneClose _ _ q88); clear p a u f g pre e; intro p f u g e)
             | (suffices q0 : ∀ {p : Stage} {f : Gates p} {u : ChipScalar p} {g : Gates p}, Gate (Stage.stock p) f ∧ Scalar (Stage.stock p) u ∧ g = Stock.pre (Stage.stock p) f u → Scalar (Stage.stock p) u from (by
                   set_option backward.isDefEq.respectTransparency false in
                   let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                   let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
                   let q14 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7
                   let q20 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f
                   have q33 := fun (q26 : ShelfModel.Stage) => have q31 := (fun (q27 : ShelfModel.Sample → Stage) (q28 : Rep q26 p q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q27
                     (@Transfer.Prog.models_empty q26) q28 :); have q30 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ (fixed Env) _ q29 (@Transfer.tr_std q26 Type Env) :); (Transfer.doneBase q26 _ q30 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type Stage) q31 :)
                   let q40 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p)
                   let q41 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q40
                   have q48 := fun (q36 : ShelfModel.Stage) => have q46 := (fun (q37 : ShelfModel.Sample → Stage) (q38 : Rep q36 p q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q37
                     (@Transfer.Prog.models_empty q36) q38 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q39 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i =>
                     Stage.e (q37 i)) (@Transfer.Prog.models_empty q36) q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q43 :); have q45 := (@Transfer.Prog.fits q36 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock
                     (Stage.e ρ.2).d) (fun ρ => Stage.stock ρ.2) q7 q41 (fun i => ⟨PUnit.unit, q37 i⟩) q39 q44 :); (Transfer.doneBase q36 _ q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 Type Stage) q46 :)
                   let q66 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Scalar ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q41 q40 (host p))
                   let q67 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q14 q7 u
                   have q72 := fun (q51 : ShelfModel.Stage) => have q70 := (fun (q52 : ShelfModel.Sample → Stage) (q53 : Rep q51 p q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q52
                     (@Transfer.Prog.models_empty q51) q53 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q54 :); have q69 := (fun (q56 : Reidx q51) (q57 : (i : ShelfModel.Sample) → ChipScalar (q52 (q56.run i)))
                     (q58 : Rep q56.stage u q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q52 (q56.run i)) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx q53 q56) :);
                     have q60 := (@Transfer.Prog.models_push q56.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q14 q7 u (fun i => ⟨PUnit.unit, q52 (q56.run i)⟩) q57 q59 q58 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _
                     (Transfer.doneClose _ _ q33) _ q59 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q52 (q56.run i))) (@Transfer.Prog.models_empty q56.stage) q61 :);
                     have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q48) _ q59 :); have q64 := (@Transfer.Prog.models_push q56.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q41 q40 (host p) (fun i =>
                     ⟨PUnit.unit, Stage.e (q52 (q56.run i))⟩) (fun i => Stage.stock (q52 (q56.run i))) q62 q63 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q64 :); have q68 := (@Transfer.Prog.fits q56.stage
                     ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => ρ.2) q67 q66 (fun i => ⟨⟨PUnit.unit, q52 (q56.run i)⟩, q57 i⟩) q60 q65 :); (Transfer.doneBase q56.stage _ q68 :) :);
                     (Transfer.discharge _ _ _ _ _ q55 q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 Type Stage) q70 :)
                   have q74 := Transfer.doneClose _ _ q72
                   have q89 := fun (q1 : ShelfModel.Stage) => have q87 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q84 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i)))
                     (q6 : Rep q4.stage f q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                     have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q9 :); have q83 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run (q11.run i))))
                     (q13 : Rep q11.stage u q12) => have q80 := (fun (q15 : Reidx q11.stage) (q16 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run (q15.run i))))) (q17 : Rep q15.stage g q16) => have q18 := (Transfer.Prog.models_push _
                     (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) :);
                     have q19 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q15.run i)))⟩) (fun i => q5 (q11.run (q15.run i))) q18 (Rep.reidx
                     (Rep.reidx q6 q11) q15) :); have q21 := (@Transfer.Prog.models_push q15.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q14 q20 u (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run
                     (q15.run i)))⟩, q5 (q11.run (q15.run i))⟩) (fun i => q12 (q15.run i)) q19 (Rep.reidx q13 q15) :); have q22 := (@Transfer.Prog.models_push q15.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2)
                     (fun ρ => Gates ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q14 q20 u) g (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run i)))⟩, q5 (q11.run
                     (q15.run i))⟩, q12 (q15.run i)⟩) q16 q21 q17 :); have q23 := (@Transfer.Prog.tr_readProp q15.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) × Gates ρ.1.1.2) (fun ρ => Gate
                     (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ ρ.2 = Stock.pre (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ρ.1.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2)
                     (fun ρ => Gates ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q14 q20 u) g) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run i)))⟩, q5 (q11.run
                     (q15.run i))⟩, q12 (q15.run i)⟩, q16 i⟩) q22 :); have q79 := (fun (q24 : Reidx q15.stage) (q25 : ∀ (i : ShelfModel.Sample), Gate (Stage.stock (q2 (q4.run (q11.run (q15.run (q24.run i)))))) (q5 (q11.run (q15.run
                     (q24.run i)))) ∧ Scalar (Stage.stock (q2 (q4.run (q11.run (q15.run (q24.run i)))))) (q12 (q15.run (q24.run i))) ∧ q16 (q24.run i) = Stock.pre (Stage.stock (q2 (q4.run (q11.run (q15.run (q24.run i)))))) (q5 (q11.run
                     (q15.run (q24.run i)))) (q12 (q15.run (q24.run i)))) => have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _
                     (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q24)) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i =>
                     Stage.e (q2 (q4.run (q11.run (q15.run (q24.run i)))))) (@Transfer.Prog.models_empty q24.stage) q34 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q48) _ (@Transfer.Prog.models_push _
                     (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q24)) :); have q50 := (@Transfer.Prog.models_push q24.stage ((_ : PUnit.{1}) × Env)
                     (fun ρ => Stock ρ.2.d) q41 q40 (host p) (fun i => ⟨PUnit.unit, Stage.e (q2 (q4.run (q11.run (q15.run (q24.run i)))))⟩) (fun i => Stage.stock (q2 (q4.run (q11.run (q15.run (q24.run i)))))) q35 q49 :);
                     have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q72) _ (@Transfer.Prog.models_push _ _ _ q14 q7 u _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q24.stage)
                     (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q24)) (@Rep.reidx _ q14 _ u _ (Rep.reidx q13 q15) q24)) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.2) q66 _
                     (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => ρ.2) q67 q66 q74) _ (fun i => q12 (q15.run (q24.run i))) q50 q73 :); have q76 := (Transfer.Prog.tr_readProp _
                     (fun ρ => Scalar ρ.1.2 ρ.2) _ _ q75 :); have q78 := (Transfer.finish _ _ q76 (fun (q77 : ShelfModel.Sample) => q0 (q25 q77)) :); (Transfer.doneBase q24.stage _ q78 :) :);
                     (Transfer.dischargeProof _ _ _ e _ q23 q79 :) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx
                     (Rep.reidx q3 q4) q11) :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q81 :); (Transfer.discharge _ _ _ _ _ q82 q80 :) :); (Transfer.discharge _ _ _ _ _ q10 q83 :) :);
                     have q85 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q85 :);
                     (Transfer.discharge _ _ _ _ _ q86 q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q87 :)
                   exact Transfer.doneClose _ _ q89); clear p a u f g pre e; intro p f u g e)); first | exact e.1 | exact e.2.1

theorem silent (e : (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) (fun ρ => Gate (Stage.stock (delta% (delta% ρ.1).2)) (delta% ρ.2) ∧ Missing (Stage.e (delta% (delta% ρ.1).2)) (Stage.stock
  (delta% (delta% ρ.1).2)) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) g))) : a.play g = 0 := by
  unfold play
  apply a.hostAction.missing
  · (suffices q0 : ∀ {p : Stage} {g : Gates p}, Gate (Stage.stock p) g ∧ Missing (Stage.e p) (Stage.stock p) g → Gate (Stage.stock p) g from (by
        set_option backward.isDefEq.respectTransparency false in
        let q9 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p))
          (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) g
        have q20 := fun (q13 : ShelfModel.Stage) => have q18 := (fun (q14 : ShelfModel.Sample → Stage) (q15 : Rep q13 p q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q14
          (@Transfer.Prog.models_empty q13) q15 :); have q17 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ (fixed Env) _ q16 (@Transfer.tr_std q13 Type Env) :); (Transfer.doneBase q13 _ q17 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type Stage) q18 :)
        let q28 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p)
        let q29 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q28
        have q36 := fun (q24 : ShelfModel.Stage) => have q34 := (fun (q25 : ShelfModel.Sample → Stage) (q26 : Rep q24 p q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q25
          (@Transfer.Prog.models_empty q24) q26 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q20) _ q27 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e
          (q25 i)) (@Transfer.Prog.models_empty q24) q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q31 :); have q33 := (@Transfer.Prog.fits q24 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock (Stage.e ρ.2).d)
          (fun ρ => Stage.stock ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) q29 (fun i => ⟨PUnit.unit, q25 i⟩) q27 q32 :); (Transfer.doneBase q24 _ q33 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 Type Stage) q34 :)
        let q51 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Table ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q29 q28 (host p))
        have q59 := fun (q39 : ShelfModel.Stage) => have q57 := (fun (q40 : ShelfModel.Sample → Stage) (q41 : Rep q39 p q40) => have q54 := (fun (q42 : Reidx q39) (q43 : (i : ShelfModel.Sample) → Gates (q40 (q42.run i)))
          (q44 : Rep q42.stage g q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q40 (q42.run i)) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx q41 q42) :);
          have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q20) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q40 (q42.run i)))
          (@Transfer.Prog.models_empty q42.stage) q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q45 :); have q49 := (@Transfer.Prog.models_push q42.stage ((_ : PUnit.{1}) × Env) (fun ρ =>
          Stock ρ.2.d) q29 q28 (host p) (fun i => ⟨PUnit.unit, Stage.e (q40 (q42.run i))⟩) (fun i => Stage.stock (q40 (q42.run i))) q47 q48 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q49 :);
          have q52 := (@Transfer.Prog.models_push q42.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
          (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) g (fun i => ⟨PUnit.unit, q40 (q42.run i)⟩) q43 q45 q44 :); have q53 := (@Transfer.Prog.fits q42.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q9 q51 (fun i => ⟨⟨PUnit.unit, q40 (q42.run i)⟩, q43 i⟩) q52 q50 :); (Transfer.doneBase q42.stage _ q53 :) :);
          have q55 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q40 (@Transfer.Prog.models_empty q39) q41 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q55 :);
          (Transfer.discharge _ _ _ _ _ q56 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 Type Stage) q57 :)
        have q61 := Transfer.doneClose _ _ q59
        have q72 := fun (q1 : ShelfModel.Stage) => have q70 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q67 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i))) (q6 : Rep q4.stage g q5) =>
          have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (@Transfer.Prog.models_push q4.stage
          ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p))
          (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) g (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) q5 q7 q6 :); have q10 := (@Transfer.Prog.tr_readProp q4.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2)
          (fun ρ => Gate (Stage.stock ρ.1.2) ρ.2 ∧ Missing (Stage.e ρ.1.2) (Stage.stock ρ.1.2) ρ.2) q9 (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 :); have q66 := (fun (q11 : Reidx q4.stage) (q12 : ∀ (i : ShelfModel.Sample), Gate
          (Stage.stock (q2 (q4.run (q11.run i)))) (q5 (q11.run i)) ∧ Missing (Stage.e (q2 (q4.run (q11.run i)))) (Stage.stock (q2 (q4.run (q11.run i)))) (q5 (q11.run i))) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Stage)
          (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q20) _ q21 :);
          have q23 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q2 (q4.run (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) q22 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q36) _ q21 :); have q38 := (@Transfer.Prog.models_push q11.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q29 q28 (host p) (fun i => ⟨PUnit.unit, Stage.e (q2 (q4.run (q11.run i)))⟩) (fun i =>
          Stage.stock (q2 (q4.run (q11.run i)))) q23 q37 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ (@Transfer.Prog.models_push _ _ _ _ _ g _ _ q21 (@Rep.reidx _ _ _ g q5 q6 q11)) :);
          have q62 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.2) q51 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q9 q51 q61) _ (fun i => q5 (q11.run i)) q38 q60 :);
          have q63 := (Transfer.Prog.tr_readProp _ (fun ρ => Gate ρ.1.2 ρ.2) _ _ q62 :); have q65 := (Transfer.finish _ _ q63 (fun (q64 : ShelfModel.Sample) => q0 (q12 q64)) :); (Transfer.doneBase q11.stage _ q65 :) :);
          (Transfer.dischargeProof _ _ _ e _ q10 q66 :) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Gates ρ.2) _ _ q68 :); (Transfer.discharge _ _ _ _ _ q69 q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q70 :)
        exact Transfer.doneClose _ _ q72); clear p a g silent e; intro p g e); exact e.1
  · (suffices q0 : ∀ {p : Stage} {g : Gates p}, Gate (Stage.stock p) g ∧ Missing (Stage.e p) (Stage.stock p) g → Missing (Stage.e p) (Stage.stock p) g from (by
        set_option backward.isDefEq.respectTransparency false in
        let q9 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p))
          (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) g
        have q20 := fun (q13 : ShelfModel.Stage) => have q18 := (fun (q14 : ShelfModel.Sample → Stage) (q15 : Rep q13 p q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q14
          (@Transfer.Prog.models_empty q13) q15 :); have q17 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ (fixed Env) _ q16 (@Transfer.tr_std q13 Type Env) :); (Transfer.doneBase q13 _ q17 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type Stage) q18 :)
        let q28 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p)
        let q29 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q28
        have q36 := fun (q24 : ShelfModel.Stage) => have q34 := (fun (q25 : ShelfModel.Sample → Stage) (q26 : Rep q24 p q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q25
          (@Transfer.Prog.models_empty q24) q26 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q20) _ q27 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e
          (q25 i)) (@Transfer.Prog.models_empty q24) q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q31 :); have q33 := (@Transfer.Prog.fits q24 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock (Stage.e ρ.2).d)
          (fun ρ => Stage.stock ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) q29 (fun i => ⟨PUnit.unit, q25 i⟩) q27 q32 :); (Transfer.doneBase q24 _ q33 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 Type Stage) q34 :)
        let q51 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Table ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q29 q28 (host p))
        have q59 := fun (q39 : ShelfModel.Stage) => have q57 := (fun (q40 : ShelfModel.Sample → Stage) (q41 : Rep q39 p q40) => have q54 := (fun (q42 : Reidx q39) (q43 : (i : ShelfModel.Sample) → Gates (q40 (q42.run i)))
          (q44 : Rep q42.stage g q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q40 (q42.run i)) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx q41 q42) :);
          have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q20) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q40 (q42.run i)))
          (@Transfer.Prog.models_empty q42.stage) q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q45 :); have q49 := (@Transfer.Prog.models_push q42.stage ((_ : PUnit.{1}) × Env) (fun ρ =>
          Stock ρ.2.d) q29 q28 (host p) (fun i => ⟨PUnit.unit, Stage.e (q40 (q42.run i))⟩) (fun i => Stage.stock (q40 (q42.run i))) q47 q48 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q49 :);
          have q52 := (@Transfer.Prog.models_push q42.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
          (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) g (fun i => ⟨PUnit.unit, q40 (q42.run i)⟩) q43 q45 q44 :); have q53 := (@Transfer.Prog.fits q42.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q9 q51 (fun i => ⟨⟨PUnit.unit, q40 (q42.run i)⟩, q43 i⟩) q52 q50 :); (Transfer.doneBase q42.stage _ q53 :) :);
          have q55 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q40 (@Transfer.Prog.models_empty q39) q41 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q55 :);
          (Transfer.discharge _ _ _ _ _ q56 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 Type Stage) q57 :)
        have q61 := Transfer.doneClose _ _ q59
        have q72 := fun (q1 : ShelfModel.Stage) => have q70 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q67 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i))) (q6 : Rep q4.stage g q5) =>
          have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (@Transfer.Prog.models_push q4.stage
          ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p))
          (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) g (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) q5 q7 q6 :); have q10 := (@Transfer.Prog.tr_readProp q4.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2)
          (fun ρ => Gate (Stage.stock ρ.1.2) ρ.2 ∧ Missing (Stage.e ρ.1.2) (Stage.stock ρ.1.2) ρ.2) q9 (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 :); have q66 := (fun (q11 : Reidx q4.stage) (q12 : ∀ (i : ShelfModel.Sample), Gate
          (Stage.stock (q2 (q4.run (q11.run i)))) (q5 (q11.run i)) ∧ Missing (Stage.e (q2 (q4.run (q11.run i)))) (Stage.stock (q2 (q4.run (q11.run i)))) (q5 (q11.run i))) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Stage)
          (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q20) _ q21 :);
          have q23 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q2 (q4.run (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) q22 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q36) _ q21 :); have q38 := (@Transfer.Prog.models_push q11.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q29 q28 (host p) (fun i => ⟨PUnit.unit, Stage.e (q2 (q4.run (q11.run i)))⟩) (fun i =>
          Stage.stock (q2 (q4.run (q11.run i)))) q23 q37 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ (@Transfer.Prog.models_push _ _ _ _ _ g _ _ q21 (@Rep.reidx _ _ _ g q5 q6 q11)) :);
          have q62 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.2) q51 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q9 q51 q61) _ (fun i => q5 (q11.run i)) q38 q60 :);
          have q63 := (Transfer.Prog.tr_readProp _ (fun ρ => Missing ρ.1.1.2 ρ.1.2 ρ.2) _ _ q62 :); have q65 := (Transfer.finish _ _ q63 (fun (q64 : ShelfModel.Sample) => q0 (q12 q64)) :); (Transfer.doneBase q11.stage _ q65 :) :);
          (Transfer.dischargeProof _ _ _ e _ q10 q66 :) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Gates ρ.2) _ _ q68 :); (Transfer.discharge _ _ _ _ _ q69 q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q70 :)
        exact Transfer.doneClose _ _ q72); clear p a g silent e; intro p g e); exact e.2

set_option maxHeartbeats 4000000 in
theorem square {k : GatesH p}
    (e : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) × Gates (delta% (delta% ρ.1).2)) × Gates (delta% (delta% (delta% ρ.1).1).2)) × Gates (delta% (delta% (delta% (delta% ρ.1).1).1).2))
      (fun ρ => Gate (Stage.stock (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% (delta% (delta% (delta% ρ.1).1).1).2) ∧ Gate (Stage.stock (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))
      (delta% (delta% (delta% ρ.1).1).2) ∧ Gate (Stage.stock (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% (delta% ρ.1).2) ∧ Gate (Stage.stock (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))
      (delta% ρ.2) ∧ Square (Stage.e (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (Stage.stock (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% (delta% (delta% (delta% ρ.1).1).1).2)
      (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) × Gates (delta% (delta% ρ.1).2)) × Gates (delta% (delta% (delta% ρ.1).1).2))
      (fun ρ => Gates (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p))
      (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) × Gates (delta% (delta% ρ.1).2)) (fun ρ => Gates (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates
      (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) (fun ρ => Gates (delta% (delta% ρ.1).2))
      (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates
      (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
      (fixed Stage) Transfer.Prog.empty p) f) g) h) k))) :
    (a.play f).comp (a.play g) = (a.play h).comp (a.play k) := by
  unfold play
  apply a.hostAction.square
  · (suffices q0 : ∀ {p : Stage} {f g h k : Gates p}, Gate (Stage.stock p) f ∧ Gate (Stage.stock p) g ∧ Gate (Stage.stock p) h ∧ Gate (Stage.stock p) k ∧ Square (Stage.e p) (Stage.stock p) f g h k → Gate (Stage.stock p) f from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
        let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
        let q23 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f
        let q25 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) q8 q23 g
        have q38 := fun (q31 : ShelfModel.Stage) => have q36 := (fun (q32 : ShelfModel.Sample → Stage) (q33 : Rep q31 p q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q32
          (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ (fixed Env) _ q34 (@Transfer.tr_std q31 Type Env) :); (Transfer.doneBase q31 _ q35 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type Stage) q36 :)
        let q45 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p)
        let q46 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q45
        have q53 := fun (q41 : ShelfModel.Stage) => have q51 := (fun (q42 : ShelfModel.Sample → Stage) (q43 : Rep q41 p q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q42
          (@Transfer.Prog.models_empty q41) q43 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q44 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e
          (q42 i)) (@Transfer.Prog.models_empty q41) q47 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q48 :); have q50 := (@Transfer.Prog.fits q41 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock (Stage.e ρ.2).d)
          (fun ρ => Stage.stock ρ.2) q7 q46 (fun i => ⟨PUnit.unit, q42 i⟩) q44 q49 :); (Transfer.doneBase q41 _ q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 Type Stage) q51 :)
        let q71 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Table ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q46 q45 (host p))
        have q76 := fun (q56 : ShelfModel.Stage) => have q74 := (fun (q57 : ShelfModel.Sample → Stage) (q58 : Rep q56 p q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q57
          (@Transfer.Prog.models_empty q56) q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q59 :); have q73 := (fun (q61 : Reidx q56) (q62 : (i : ShelfModel.Sample) → Gates (q57 (q61.run i)))
          (q63 : Rep q61.stage f q62) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q57 (q61.run i)) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx q58 q61) :);
          have q65 := (@Transfer.Prog.models_push q61.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f (fun i => ⟨PUnit.unit, q57 (q61.run i)⟩) q62 q64 q63 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q38) _ q64 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q57 (q61.run i))) (@Transfer.Prog.models_empty q61.stage) q66 :);
          have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q53) _ q64 :); have q69 := (@Transfer.Prog.models_push q61.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q46 q45 (host p) (fun i => ⟨PUnit.unit, Stage.e
          (q57 (q61.run i))⟩) (fun i => Stage.stock (q57 (q61.run i))) q67 q68 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q69 :); have q72 := (@Transfer.Prog.fits q61.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q23 q71 (fun i => ⟨⟨PUnit.unit, q57 (q61.run i)⟩, q62 i⟩) q65 q70 :); (Transfer.doneBase q61.stage _ q72 :) :);
          (Transfer.discharge _ _ _ _ _ q60 q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 Type Stage) q74 :)
        have q80 := Transfer.doneClose _ _ q76
        have q96 := fun (q1 : ShelfModel.Stage) => have q94 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q91 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i))) (q6 : Rep q4.stage f q5) =>
          have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Gates ρ.2) _ _ q9 :); have q90 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage g q12) => have q87 := (fun (q14 : Reidx q11.stage)
          (q15 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run (q14.run i))))) (q16 : Rep q14.stage h q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q14.run i))))
          (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q17 :); have q86 := (fun (q19 : Reidx q14.stage)
          (q20 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run (q14.run (q19.run i)))))) (q21 : Rep q19.stage k q20) => have q22 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f
          (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run i))))⟩) (fun i => q5 (q11.run (q14.run (q19.run i)))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _
          (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q19)) (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f q5 q6 q11) q14) q19) :); have q24 := (@Transfer.Prog.models_push q19.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) q8 q23 g (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run i))))⟩, q5 (q11.run (q14.run (q19.run i)))⟩) (fun i => q12 (q14.run (q19.run i))) q22
          (@Rep.reidx _ q8 _ g _ (@Rep.reidx _ q8 _ g q12 q13 q14) q19) :); have q26 := (@Transfer.Prog.models_push q19.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 q25 h (fun i =>
          ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run i))))⟩, q5 (q11.run (q14.run (q19.run i)))⟩, q12 (q14.run (q19.run i))⟩) (fun i => q15 (q19.run i)) q24 (@Rep.reidx _ q8 _ h q15 q16 q19) :);
          have q27 := (@Transfer.Prog.models_push q19.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × Gates ρ.1.1.2) (fun ρ => Gates ρ.1.1.1.2) q8 (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 q25 h) k (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run i))))⟩, q5 (q11.run (q14.run (q19.run i)))⟩, q12 (q14.run
          (q19.run i))⟩, q15 (q19.run i)⟩) q20 q26 q21 :); have q28 := (@Transfer.Prog.tr_readProp q19.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × Gates ρ.1.1.2) × Gates ρ.1.1.1.2) (fun ρ => Gate
          (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ∧ Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.1.2 ∧ Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.2 ∧ Gate (Stage.stock ρ.1.1.1.1.2) ρ.2 ∧ Square (Stage.e ρ.1.1.1.1.2)
          (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × Gates ρ.1.1.2) (fun ρ => Gates ρ.1.1.1.2) q8 (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 q25 h) k) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run i))))⟩, q5 (q11.run (q14.run (q19.run i)))⟩, q12 (q14.run
          (q19.run i))⟩, q15 (q19.run i)⟩, q20 i⟩) q27 :); have q85 := (fun (q29 : Reidx q19.stage) (q30 : ∀ (i : ShelfModel.Sample), Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) (q5 (q11.run (q14.run (q19.run
          (q29.run i))))) ∧ Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) (q12 (q14.run (q19.run (q29.run i)))) ∧ Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) (q15 (q19.run
          (q29.run i))) ∧ Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) (q20 (q29.run i)) ∧ Square (Stage.e (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) (Stage.stock (q2 (q4.run (q11.run (q14.run
          (q19.run (q29.run i))))))) (q5 (q11.run (q14.run (q19.run (q29.run i))))) (q12 (q14.run (q19.run (q29.run i)))) (q15 (q19.run (q29.run i))) (q20 (q29.run i))) => have q39 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q38) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q11) q14) q19) q29)) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i)))))))
          (@Transfer.Prog.models_empty q29.stage) q39 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q53) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q29.stage)
          (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q19) q29)) :); have q55 := (@Transfer.Prog.models_push q29.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q46 q45 (host p)
          (fun i => ⟨PUnit.unit, Stage.e (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))⟩) (fun i => Stage.stock (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) q40 q54 :); have q77 := (Rep.reidx (@Rep.reidx _ q8 _ f _
          (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f q5 q6 q11) q14) q19) q29 :); have q78 := (@Transfer.Prog.models_push q29.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run
          (q19.run (q29.run i)))))⟩) (fun i => q5 (q11.run (q14.run (q19.run (q29.run i))))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _
          (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q19) q29)) q77 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q76) _ q78 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.2) q71 _
          (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q23 q71 q80) _ (fun i => q5 (q11.run (q14.run (q19.run (q29.run i))))) q55 q79 :); have q82 := (Transfer.Prog.tr_readProp _
          (fun ρ => Gate ρ.1.2 ρ.2) _ _ q81 :); have q84 := (Transfer.finish _ _ q82 (fun (q83 : ShelfModel.Sample) => q0 (q30 q83)) :); (Transfer.doneBase q29.stage _ q84 :) :); (Transfer.dischargeProof _ _ _ e _ q28 q85 :) :);
          (Transfer.discharge _ _ _ _ _ q18 q86 :) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx
          (Rep.reidx q3 q4) q11) :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q88 :); (Transfer.discharge _ _ _ _ _ q89 q87 :) :); (Transfer.discharge _ _ _ _ _ q10 q90 :) :);
          have q92 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q92 :);
          (Transfer.discharge _ _ _ _ _ q93 q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q94 :)
        exact Transfer.doneClose _ _ q96); clear p a f g h square k e; intro p f g h k e); exact e.1
  · (suffices q0 : ∀ {p : Stage} {f g h k : Gates p}, Gate (Stage.stock p) f ∧ Gate (Stage.stock p) g ∧ Gate (Stage.stock p) h ∧ Gate (Stage.stock p) k ∧ Square (Stage.e p) (Stage.stock p) f g h k → Gate (Stage.stock p) g from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
        let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
        let q23 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f
        let q25 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) q8 q23 g
        have q38 := fun (q31 : ShelfModel.Stage) => have q36 := (fun (q32 : ShelfModel.Sample → Stage) (q33 : Rep q31 p q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q32
          (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ (fixed Env) _ q34 (@Transfer.tr_std q31 Type Env) :); (Transfer.doneBase q31 _ q35 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type Stage) q36 :)
        let q45 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p)
        let q46 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q45
        have q53 := fun (q41 : ShelfModel.Stage) => have q51 := (fun (q42 : ShelfModel.Sample → Stage) (q43 : Rep q41 p q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q42
          (@Transfer.Prog.models_empty q41) q43 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q44 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e
          (q42 i)) (@Transfer.Prog.models_empty q41) q47 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q48 :); have q50 := (@Transfer.Prog.fits q41 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock (Stage.e ρ.2).d)
          (fun ρ => Stage.stock ρ.2) q7 q46 (fun i => ⟨PUnit.unit, q42 i⟩) q44 q49 :); (Transfer.doneBase q41 _ q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 Type Stage) q51 :)
        let q71 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Table ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q46 q45 (host p))
        let q72 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g
        have q77 := fun (q56 : ShelfModel.Stage) => have q75 := (fun (q57 : ShelfModel.Sample → Stage) (q58 : Rep q56 p q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q57
          (@Transfer.Prog.models_empty q56) q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q59 :); have q74 := (fun (q61 : Reidx q56) (q62 : (i : ShelfModel.Sample) → Gates (q57 (q61.run i)))
          (q63 : Rep q61.stage g q62) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q57 (q61.run i)) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx q58 q61) :);
          have q65 := (@Transfer.Prog.models_push q61.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g (fun i => ⟨PUnit.unit, q57 (q61.run i)⟩) q62 q64 q63 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q38) _ q64 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q57 (q61.run i))) (@Transfer.Prog.models_empty q61.stage) q66 :);
          have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q53) _ q64 :); have q69 := (@Transfer.Prog.models_push q61.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q46 q45 (host p) (fun i => ⟨PUnit.unit, Stage.e
          (q57 (q61.run i))⟩) (fun i => Stage.stock (q57 (q61.run i))) q67 q68 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q69 :); have q73 := (@Transfer.Prog.fits q61.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q72 q71 (fun i => ⟨⟨PUnit.unit, q57 (q61.run i)⟩, q62 i⟩) q65 q70 :); (Transfer.doneBase q61.stage _ q73 :) :);
          (Transfer.discharge _ _ _ _ _ q60 q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 Type Stage) q75 :)
        have q80 := Transfer.doneClose _ _ q77
        have q96 := fun (q1 : ShelfModel.Stage) => have q94 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q91 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i))) (q6 : Rep q4.stage f q5) =>
          have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Gates ρ.2) _ _ q9 :); have q90 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage g q12) => have q87 := (fun (q14 : Reidx q11.stage)
          (q15 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run (q14.run i))))) (q16 : Rep q14.stage h q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q14.run i))))
          (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q17 :); have q86 := (fun (q19 : Reidx q14.stage)
          (q20 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run (q14.run (q19.run i)))))) (q21 : Rep q19.stage k q20) => have q22 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f
          (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run i))))⟩) (fun i => q5 (q11.run (q14.run (q19.run i)))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _
          (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q19)) (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f q5 q6 q11) q14) q19) :); have q24 := (@Transfer.Prog.models_push q19.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) q8 q23 g (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run i))))⟩, q5 (q11.run (q14.run (q19.run i)))⟩) (fun i => q12 (q14.run (q19.run i))) q22
          (@Rep.reidx _ q8 _ g _ (@Rep.reidx _ q8 _ g q12 q13 q14) q19) :); have q26 := (@Transfer.Prog.models_push q19.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 q25 h (fun i =>
          ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run i))))⟩, q5 (q11.run (q14.run (q19.run i)))⟩, q12 (q14.run (q19.run i))⟩) (fun i => q15 (q19.run i)) q24 (@Rep.reidx _ q8 _ h q15 q16 q19) :);
          have q27 := (@Transfer.Prog.models_push q19.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × Gates ρ.1.1.2) (fun ρ => Gates ρ.1.1.1.2) q8 (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 q25 h) k (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run i))))⟩, q5 (q11.run (q14.run (q19.run i)))⟩, q12 (q14.run
          (q19.run i))⟩, q15 (q19.run i)⟩) q20 q26 q21 :); have q28 := (@Transfer.Prog.tr_readProp q19.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × Gates ρ.1.1.2) × Gates ρ.1.1.1.2) (fun ρ => Gate
          (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ∧ Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.1.2 ∧ Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.2 ∧ Gate (Stage.stock ρ.1.1.1.1.2) ρ.2 ∧ Square (Stage.e ρ.1.1.1.1.2)
          (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × Gates ρ.1.1.2) (fun ρ => Gates ρ.1.1.1.2) q8 (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 q25 h) k) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run i))))⟩, q5 (q11.run (q14.run (q19.run i)))⟩, q12 (q14.run
          (q19.run i))⟩, q15 (q19.run i)⟩, q20 i⟩) q27 :); have q85 := (fun (q29 : Reidx q19.stage) (q30 : ∀ (i : ShelfModel.Sample), Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) (q5 (q11.run (q14.run (q19.run
          (q29.run i))))) ∧ Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) (q12 (q14.run (q19.run (q29.run i)))) ∧ Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) (q15 (q19.run
          (q29.run i))) ∧ Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) (q20 (q29.run i)) ∧ Square (Stage.e (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) (Stage.stock (q2 (q4.run (q11.run (q14.run
          (q19.run (q29.run i))))))) (q5 (q11.run (q14.run (q19.run (q29.run i))))) (q12 (q14.run (q19.run (q29.run i)))) (q15 (q19.run (q29.run i))) (q20 (q29.run i))) => have q39 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q38) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q11) q14) q19) q29)) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i)))))))
          (@Transfer.Prog.models_empty q29.stage) q39 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q53) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q29.stage)
          (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q19) q29)) :); have q55 := (@Transfer.Prog.models_push q29.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q46 q45 (host p)
          (fun i => ⟨PUnit.unit, Stage.e (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))⟩) (fun i => Stage.stock (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) q40 q54 :); have q78 := (@Transfer.Prog.models_push q29.stage
          ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run (q29.run i)))))⟩) (fun i => q12 (q14.run (q19.run (q29.run i)))) (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q19) q29)) (@Rep.reidx _ q8 _ g _ (@Rep.reidx _ q8 _ g _
          (@Rep.reidx _ q8 _ g q12 q13 q14) q19) q29) :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q77) _ q78 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.2) q71 _ (Transfer.Prog.read
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q72 q71 q80) _ (fun i => q12 (q14.run (q19.run (q29.run i)))) q55 q79 :); have q82 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          Gate ρ.1.2 ρ.2) _ _ q81 :); have q84 := (Transfer.finish _ _ q82 (fun (q83 : ShelfModel.Sample) => q0 (q30 q83)) :); (Transfer.doneBase q29.stage _ q84 :) :); (Transfer.dischargeProof _ _ _ e _ q28 q85 :) :);
          (Transfer.discharge _ _ _ _ _ q18 q86 :) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx
          (Rep.reidx q3 q4) q11) :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q88 :); (Transfer.discharge _ _ _ _ _ q89 q87 :) :); (Transfer.discharge _ _ _ _ _ q10 q90 :) :);
          have q92 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q92 :);
          (Transfer.discharge _ _ _ _ _ q93 q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q94 :)
        exact Transfer.doneClose _ _ q96); clear p a f g h square k e; intro p f g h k e); exact e.2.1
  · (suffices q0 : ∀ {p : Stage} {f g h k : Gates p}, Gate (Stage.stock p) f ∧ Gate (Stage.stock p) g ∧ Gate (Stage.stock p) h ∧ Gate (Stage.stock p) k ∧ Square (Stage.e p) (Stage.stock p) f g h k → Gate (Stage.stock p) h from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
        let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
        let q23 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f
        let q25 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) q8 q23 g
        have q38 := fun (q31 : ShelfModel.Stage) => have q36 := (fun (q32 : ShelfModel.Sample → Stage) (q33 : Rep q31 p q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q32
          (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ (fixed Env) _ q34 (@Transfer.tr_std q31 Type Env) :); (Transfer.doneBase q31 _ q35 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type Stage) q36 :)
        let q45 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p)
        let q46 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q45
        have q53 := fun (q41 : ShelfModel.Stage) => have q51 := (fun (q42 : ShelfModel.Sample → Stage) (q43 : Rep q41 p q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q42
          (@Transfer.Prog.models_empty q41) q43 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q44 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e
          (q42 i)) (@Transfer.Prog.models_empty q41) q47 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q48 :); have q50 := (@Transfer.Prog.fits q41 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock (Stage.e ρ.2).d)
          (fun ρ => Stage.stock ρ.2) q7 q46 (fun i => ⟨PUnit.unit, q42 i⟩) q44 q49 :); (Transfer.doneBase q41 _ q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 Type Stage) q51 :)
        let q71 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Table ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q46 q45 (host p))
        let q72 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 h
        have q77 := fun (q56 : ShelfModel.Stage) => have q75 := (fun (q57 : ShelfModel.Sample → Stage) (q58 : Rep q56 p q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q57
          (@Transfer.Prog.models_empty q56) q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q59 :); have q74 := (fun (q61 : Reidx q56) (q62 : (i : ShelfModel.Sample) → Gates (q57 (q61.run i)))
          (q63 : Rep q61.stage h q62) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q57 (q61.run i)) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx q58 q61) :);
          have q65 := (@Transfer.Prog.models_push q61.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 h (fun i => ⟨PUnit.unit, q57 (q61.run i)⟩) q62 q64 q63 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q38) _ q64 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q57 (q61.run i))) (@Transfer.Prog.models_empty q61.stage) q66 :);
          have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q53) _ q64 :); have q69 := (@Transfer.Prog.models_push q61.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q46 q45 (host p) (fun i => ⟨PUnit.unit, Stage.e
          (q57 (q61.run i))⟩) (fun i => Stage.stock (q57 (q61.run i))) q67 q68 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q69 :); have q73 := (@Transfer.Prog.fits q61.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q72 q71 (fun i => ⟨⟨PUnit.unit, q57 (q61.run i)⟩, q62 i⟩) q65 q70 :); (Transfer.doneBase q61.stage _ q73 :) :);
          (Transfer.discharge _ _ _ _ _ q60 q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 Type Stage) q75 :)
        have q80 := Transfer.doneClose _ _ q77
        have q96 := fun (q1 : ShelfModel.Stage) => have q94 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q91 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i))) (q6 : Rep q4.stage f q5) =>
          have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Gates ρ.2) _ _ q9 :); have q90 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage g q12) => have q87 := (fun (q14 : Reidx q11.stage)
          (q15 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run (q14.run i))))) (q16 : Rep q14.stage h q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q14.run i))))
          (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q17 :); have q86 := (fun (q19 : Reidx q14.stage)
          (q20 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run (q14.run (q19.run i)))))) (q21 : Rep q19.stage k q20) => have q22 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f
          (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run i))))⟩) (fun i => q5 (q11.run (q14.run (q19.run i)))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _
          (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q19)) (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f q5 q6 q11) q14) q19) :); have q24 := (@Transfer.Prog.models_push q19.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) q8 q23 g (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run i))))⟩, q5 (q11.run (q14.run (q19.run i)))⟩) (fun i => q12 (q14.run (q19.run i))) q22
          (@Rep.reidx _ q8 _ g _ (@Rep.reidx _ q8 _ g q12 q13 q14) q19) :); have q26 := (@Transfer.Prog.models_push q19.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 q25 h (fun i =>
          ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run i))))⟩, q5 (q11.run (q14.run (q19.run i)))⟩, q12 (q14.run (q19.run i))⟩) (fun i => q15 (q19.run i)) q24 (@Rep.reidx _ q8 _ h q15 q16 q19) :);
          have q27 := (@Transfer.Prog.models_push q19.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × Gates ρ.1.1.2) (fun ρ => Gates ρ.1.1.1.2) q8 (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 q25 h) k (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run i))))⟩, q5 (q11.run (q14.run (q19.run i)))⟩, q12 (q14.run
          (q19.run i))⟩, q15 (q19.run i)⟩) q20 q26 q21 :); have q28 := (@Transfer.Prog.tr_readProp q19.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × Gates ρ.1.1.2) × Gates ρ.1.1.1.2) (fun ρ => Gate
          (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ∧ Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.1.2 ∧ Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.2 ∧ Gate (Stage.stock ρ.1.1.1.1.2) ρ.2 ∧ Square (Stage.e ρ.1.1.1.1.2)
          (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × Gates ρ.1.1.2) (fun ρ => Gates ρ.1.1.1.2) q8 (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 q25 h) k) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run i))))⟩, q5 (q11.run (q14.run (q19.run i)))⟩, q12 (q14.run
          (q19.run i))⟩, q15 (q19.run i)⟩, q20 i⟩) q27 :); have q85 := (fun (q29 : Reidx q19.stage) (q30 : ∀ (i : ShelfModel.Sample), Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) (q5 (q11.run (q14.run (q19.run
          (q29.run i))))) ∧ Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) (q12 (q14.run (q19.run (q29.run i)))) ∧ Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) (q15 (q19.run
          (q29.run i))) ∧ Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) (q20 (q29.run i)) ∧ Square (Stage.e (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) (Stage.stock (q2 (q4.run (q11.run (q14.run
          (q19.run (q29.run i))))))) (q5 (q11.run (q14.run (q19.run (q29.run i))))) (q12 (q14.run (q19.run (q29.run i)))) (q15 (q19.run (q29.run i))) (q20 (q29.run i))) => have q39 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q38) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q11) q14) q19) q29)) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i)))))))
          (@Transfer.Prog.models_empty q29.stage) q39 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q53) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q29.stage)
          (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q19) q29)) :); have q55 := (@Transfer.Prog.models_push q29.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q46 q45 (host p)
          (fun i => ⟨PUnit.unit, Stage.e (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))⟩) (fun i => Stage.stock (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) q40 q54 :); have q78 := (@Transfer.Prog.models_push q29.stage
          ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 h (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run (q29.run i)))))⟩) (fun i => q15 (q19.run (q29.run i))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _
          (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q19) q29)) (@Rep.reidx _ q8 _ h _ (@Rep.reidx _ q8 _ h q15 q16 q19) q29) :);
          have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q77) _ q78 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.2) q71 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2)
          (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q72 q71 q80) _ (fun i => q15 (q19.run (q29.run i))) q55 q79 :); have q82 := (Transfer.Prog.tr_readProp _ (fun ρ => Gate ρ.1.2 ρ.2) _ _ q81 :); have q84 := (Transfer.finish _ _ q82 (fun
          (q83 : ShelfModel.Sample) => q0 (q30 q83)) :); (Transfer.doneBase q29.stage _ q84 :) :); (Transfer.dischargeProof _ _ _ e _ q28 q85 :) :); (Transfer.discharge _ _ _ _ _ q18 q86 :) :); have q88 := (Transfer.Prog.models_push _
          (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q88 :);
          (Transfer.discharge _ _ _ _ _ q89 q87 :) :); (Transfer.discharge _ _ _ _ _ q10 q90 :) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q93 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q92 :); (Transfer.discharge _ _ _ _ _ q93 q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q94 :)
        exact Transfer.doneClose _ _ q96); clear p a f g h square k e; intro p f g h k e); exact e.2.2.1
  · (suffices q0 : ∀ {p : Stage} {f g h k : Gates p}, Gate (Stage.stock p) f ∧ Gate (Stage.stock p) g ∧ Gate (Stage.stock p) h ∧ Gate (Stage.stock p) k ∧ Square (Stage.e p) (Stage.stock p) f g h k → Gate (Stage.stock p) k from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
        let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
        let q23 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f
        let q25 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) q8 q23 g
        have q38 := fun (q31 : ShelfModel.Stage) => have q36 := (fun (q32 : ShelfModel.Sample → Stage) (q33 : Rep q31 p q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q32
          (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ (fixed Env) _ q34 (@Transfer.tr_std q31 Type Env) :); (Transfer.doneBase q31 _ q35 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type Stage) q36 :)
        let q45 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p)
        let q46 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q45
        have q53 := fun (q41 : ShelfModel.Stage) => have q51 := (fun (q42 : ShelfModel.Sample → Stage) (q43 : Rep q41 p q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q42
          (@Transfer.Prog.models_empty q41) q43 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q44 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e
          (q42 i)) (@Transfer.Prog.models_empty q41) q47 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q48 :); have q50 := (@Transfer.Prog.fits q41 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock (Stage.e ρ.2).d)
          (fun ρ => Stage.stock ρ.2) q7 q46 (fun i => ⟨PUnit.unit, q42 i⟩) q44 q49 :); (Transfer.doneBase q41 _ q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 Type Stage) q51 :)
        let q71 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Table ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q46 q45 (host p))
        let q72 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 k
        have q77 := fun (q56 : ShelfModel.Stage) => have q75 := (fun (q57 : ShelfModel.Sample → Stage) (q58 : Rep q56 p q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q57
          (@Transfer.Prog.models_empty q56) q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q59 :); have q74 := (fun (q61 : Reidx q56) (q62 : (i : ShelfModel.Sample) → Gates (q57 (q61.run i)))
          (q63 : Rep q61.stage k q62) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q57 (q61.run i)) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx q58 q61) :);
          have q65 := (@Transfer.Prog.models_push q61.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 k (fun i => ⟨PUnit.unit, q57 (q61.run i)⟩) q62 q64 q63 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q38) _ q64 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q57 (q61.run i))) (@Transfer.Prog.models_empty q61.stage) q66 :);
          have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q53) _ q64 :); have q69 := (@Transfer.Prog.models_push q61.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q46 q45 (host p) (fun i => ⟨PUnit.unit, Stage.e
          (q57 (q61.run i))⟩) (fun i => Stage.stock (q57 (q61.run i))) q67 q68 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q69 :); have q73 := (@Transfer.Prog.fits q61.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q72 q71 (fun i => ⟨⟨PUnit.unit, q57 (q61.run i)⟩, q62 i⟩) q65 q70 :); (Transfer.doneBase q61.stage _ q73 :) :);
          (Transfer.discharge _ _ _ _ _ q60 q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 Type Stage) q75 :)
        have q80 := Transfer.doneClose _ _ q77
        have q96 := fun (q1 : ShelfModel.Stage) => have q94 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q91 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i))) (q6 : Rep q4.stage f q5) =>
          have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Gates ρ.2) _ _ q9 :); have q90 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage g q12) => have q87 := (fun (q14 : Reidx q11.stage)
          (q15 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run (q14.run i))))) (q16 : Rep q14.stage h q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q14.run i))))
          (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q17 :); have q86 := (fun (q19 : Reidx q14.stage)
          (q20 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run (q14.run (q19.run i)))))) (q21 : Rep q19.stage k q20) => have q22 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f
          (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run i))))⟩) (fun i => q5 (q11.run (q14.run (q19.run i)))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _
          (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q19)) (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f q5 q6 q11) q14) q19) :); have q24 := (@Transfer.Prog.models_push q19.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) q8 q23 g (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run i))))⟩, q5 (q11.run (q14.run (q19.run i)))⟩) (fun i => q12 (q14.run (q19.run i))) q22
          (@Rep.reidx _ q8 _ g _ (@Rep.reidx _ q8 _ g q12 q13 q14) q19) :); have q26 := (@Transfer.Prog.models_push q19.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 q25 h (fun i =>
          ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run i))))⟩, q5 (q11.run (q14.run (q19.run i)))⟩, q12 (q14.run (q19.run i))⟩) (fun i => q15 (q19.run i)) q24 (@Rep.reidx _ q8 _ h q15 q16 q19) :);
          have q27 := (@Transfer.Prog.models_push q19.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × Gates ρ.1.1.2) (fun ρ => Gates ρ.1.1.1.2) q8 (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 q25 h) k (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run i))))⟩, q5 (q11.run (q14.run (q19.run i)))⟩, q12 (q14.run
          (q19.run i))⟩, q15 (q19.run i)⟩) q20 q26 q21 :); have q28 := (@Transfer.Prog.tr_readProp q19.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × Gates ρ.1.1.2) × Gates ρ.1.1.1.2) (fun ρ => Gate
          (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ∧ Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.1.2 ∧ Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.2 ∧ Gate (Stage.stock ρ.1.1.1.1.2) ρ.2 ∧ Square (Stage.e ρ.1.1.1.1.2)
          (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × Gates ρ.1.1.2) (fun ρ => Gates ρ.1.1.1.2) q8 (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 q25 h) k) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run i))))⟩, q5 (q11.run (q14.run (q19.run i)))⟩, q12 (q14.run
          (q19.run i))⟩, q15 (q19.run i)⟩, q20 i⟩) q27 :); have q85 := (fun (q29 : Reidx q19.stage) (q30 : ∀ (i : ShelfModel.Sample), Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) (q5 (q11.run (q14.run (q19.run
          (q29.run i))))) ∧ Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) (q12 (q14.run (q19.run (q29.run i)))) ∧ Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) (q15 (q19.run
          (q29.run i))) ∧ Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) (q20 (q29.run i)) ∧ Square (Stage.e (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) (Stage.stock (q2 (q4.run (q11.run (q14.run
          (q19.run (q29.run i))))))) (q5 (q11.run (q14.run (q19.run (q29.run i))))) (q12 (q14.run (q19.run (q29.run i)))) (q15 (q19.run (q29.run i))) (q20 (q29.run i))) => have q39 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q38) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q11) q14) q19) q29)) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i)))))))
          (@Transfer.Prog.models_empty q29.stage) q39 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q53) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q29.stage)
          (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q19) q29)) :); have q55 := (@Transfer.Prog.models_push q29.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q46 q45 (host p)
          (fun i => ⟨PUnit.unit, Stage.e (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))⟩) (fun i => Stage.stock (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) q40 q54 :); have q78 := (@Transfer.Prog.models_push q29.stage
          ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 k (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run (q29.run i)))))⟩) (fun i => q20 (q29.run i)) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _
          (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q19) q29)) (@Rep.reidx _ q8 _ k q20 q21 q29) :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q77) _ q78 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.2) q71 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q72 q71 q80) _
          (fun i => q20 (q29.run i)) q55 q79 :); have q82 := (Transfer.Prog.tr_readProp _ (fun ρ => Gate ρ.1.2 ρ.2) _ _ q81 :); have q84 := (Transfer.finish _ _ q82 (fun (q83 : ShelfModel.Sample) => q0 (q30 q83)) :);
          (Transfer.doneBase q29.stage _ q84 :) :); (Transfer.dischargeProof _ _ _ e _ q28 q85 :) :); (Transfer.discharge _ _ _ _ _ q18 q86 :) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2
          (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q88 :); (Transfer.discharge _ _ _ _ _ q89 q87 :) :);
          (Transfer.discharge _ _ _ _ _ q10 q90 :) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Gates ρ.2) _ _ q92 :); (Transfer.discharge _ _ _ _ _ q93 q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q94 :)
        exact Transfer.doneClose _ _ q96); clear p a f g h square k e; intro p f g h k e); exact e.2.2.2.1
  · (suffices q0 : ∀ {p : Stage} {f g h k : Gates p}, Gate (Stage.stock p) f ∧ Gate (Stage.stock p) g ∧ Gate (Stage.stock p) h ∧ Gate (Stage.stock p) k ∧ Square (Stage.e p) (Stage.stock p) f g h k → Square (Stage.e p)
       (Stage.stock p) f g h k from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
        let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
        let q23 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f
        let q25 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) q8 q23 g
        let q35 := fixed Env
        have q39 := fun (q31 : ShelfModel.Stage) => have q37 := (fun (q32 : ShelfModel.Sample → Stage) (q33 : Rep q31 p q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q32
          (@Transfer.Prog.models_empty q31) q33 :); have q36 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => Stage.e ρ.2) _ q35 _ q34 (@Transfer.tr_std q31 Type Env) :); (Transfer.doneBase q31 _ q36 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type Stage) q37 :)
        let q46 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) q35 Transfer.Prog.empty (model p)
        let q47 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q46
        have q54 := fun (q42 : ShelfModel.Stage) => have q52 := (fun (q43 : ShelfModel.Sample → Stage) (q44 : Rep q42 p q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q43
          (@Transfer.Prog.models_empty q42) q44 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q39) _ q45 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Env) q35 _ (model p) _ (fun i => Stage.e (q43 i))
          (@Transfer.Prog.models_empty q42) q48 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q49 :); have q51 := (@Transfer.Prog.fits q42 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock (Stage.e ρ.2).d) (fun ρ =>
          Stage.stock ρ.2) q7 q47 (fun i => ⟨PUnit.unit, q43 i⟩) q45 q50 :); (Transfer.doneBase q42 _ q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 Type Stage) q52 :)
        let q72 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Table ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q47 q46 (host p))
        have q77 := fun (q57 : ShelfModel.Stage) => have q75 := (fun (q58 : ShelfModel.Sample → Stage) (q59 : Rep q57 p q58) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q58
          (@Transfer.Prog.models_empty q57) q59 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q60 :); have q74 := (fun (q62 : Reidx q57) (q63 : (i : ShelfModel.Sample) → Gates (q58 (q62.run i)))
          (q64 : Rep q62.stage f q63) => have q65 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q58 (q62.run i)) (@Transfer.Prog.models_empty q62.stage) (Rep.reidx q59 q62) :);
          have q66 := (@Transfer.Prog.models_push q62.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f (fun i => ⟨PUnit.unit, q58 (q62.run i)⟩) q63 q65 q64 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q39) _ q65 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Env) q35 _ (model p) _ (fun i => Stage.e (q58 (q62.run i))) (@Transfer.Prog.models_empty q62.stage) q67 :);
          have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ q65 :); have q70 := (@Transfer.Prog.models_push q62.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q47 q46 (host p) (fun i => ⟨PUnit.unit, Stage.e
          (q58 (q62.run i))⟩) (fun i => Stage.stock (q58 (q62.run i))) q68 q69 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q70 :); have q73 := (@Transfer.Prog.fits q62.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q23 q72 (fun i => ⟨⟨PUnit.unit, q58 (q62.run i)⟩, q63 i⟩) q66 q71 :); (Transfer.doneBase q62.stage _ q73 :) :);
          (Transfer.discharge _ _ _ _ _ q61 q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q57 Type Stage) q75 :)
        have q81 := Transfer.doneClose _ _ q77
        let q98 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g
        have q103 := fun (q83 : ShelfModel.Stage) => have q101 := (fun (q84 : ShelfModel.Sample → Stage) (q85 : Rep q83 p q84) => have q86 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q84
          (@Transfer.Prog.models_empty q83) q85 :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q86 :); have q100 := (fun (q88 : Reidx q83) (q89 : (i : ShelfModel.Sample) → Gates (q84 (q88.run i)))
          (q90 : Rep q88.stage g q89) => have q91 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q84 (q88.run i)) (@Transfer.Prog.models_empty q88.stage) (Rep.reidx q85 q88) :);
          have q92 := (@Transfer.Prog.models_push q88.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g (fun i => ⟨PUnit.unit, q84 (q88.run i)⟩) q89 q91 q90 :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q39) _ q91 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Env) q35 _ (model p) _ (fun i => Stage.e (q84 (q88.run i))) (@Transfer.Prog.models_empty q88.stage) q93 :);
          have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ q91 :); have q96 := (@Transfer.Prog.models_push q88.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q47 q46 (host p) (fun i => ⟨PUnit.unit, Stage.e
          (q84 (q88.run i))⟩) (fun i => Stage.stock (q84 (q88.run i))) q94 q95 :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q96 :); have q99 := (@Transfer.Prog.fits q88.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q98 q72 (fun i => ⟨⟨PUnit.unit, q84 (q88.run i)⟩, q89 i⟩) q92 q97 :); (Transfer.doneBase q88.stage _ q99 :) :);
          (Transfer.discharge _ _ _ _ _ q87 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q83 Type Stage) q101 :)
        have q106 := Transfer.doneClose _ _ q103
        let q123 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 h
        have q128 := fun (q108 : ShelfModel.Stage) => have q126 := (fun (q109 : ShelfModel.Sample → Stage) (q110 : Rep q108 p q109) => have q111 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q109
          (@Transfer.Prog.models_empty q108) q110 :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q111 :); have q125 := (fun (q113 : Reidx q108) (q114 : (i : ShelfModel.Sample) → Gates (q109 (q113.run i)))
          (q115 : Rep q113.stage h q114) => have q116 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q109 (q113.run i)) (@Transfer.Prog.models_empty q113.stage) (Rep.reidx q110 q113) :);
          have q117 := (@Transfer.Prog.models_push q113.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 h (fun i => ⟨PUnit.unit, q109 (q113.run i)⟩) q114 q116 q115 :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q39) _ q116 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Env) q35 _ (model p) _ (fun i => Stage.e (q109 (q113.run i))) (@Transfer.Prog.models_empty q113.stage) q118 :);
          have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ q116 :); have q121 := (@Transfer.Prog.models_push q113.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q47 q46 (host p) (fun i =>
          ⟨PUnit.unit, Stage.e (q109 (q113.run i))⟩) (fun i => Stage.stock (q109 (q113.run i))) q119 q120 :); have q122 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q121 :); have q124 := (@Transfer.Prog.fits q113.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q123 q72 (fun i => ⟨⟨PUnit.unit, q109 (q113.run i)⟩, q114 i⟩) q117 q122 :); (Transfer.doneBase q113.stage _ q124 :) :);
          (Transfer.discharge _ _ _ _ _ q112 q125 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q108 Type Stage) q126 :)
        have q131 := Transfer.doneClose _ _ q128
        let q148 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 k
        have q153 := fun (q133 : ShelfModel.Stage) => have q151 := (fun (q134 : ShelfModel.Sample → Stage) (q135 : Rep q133 p q134) => have q136 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q134
          (@Transfer.Prog.models_empty q133) q135 :); have q137 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q136 :); have q150 := (fun (q138 : Reidx q133) (q139 : (i : ShelfModel.Sample) → Gates (q134 (q138.run i)))
          (q140 : Rep q138.stage k q139) => have q141 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q134 (q138.run i)) (@Transfer.Prog.models_empty q138.stage) (Rep.reidx q135 q138) :);
          have q142 := (@Transfer.Prog.models_push q138.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 k (fun i => ⟨PUnit.unit, q134 (q138.run i)⟩) q139 q141 q140 :); have q143 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q39) _ q141 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => Env) q35 _ (model p) _ (fun i => Stage.e (q134 (q138.run i))) (@Transfer.Prog.models_empty q138.stage) q143 :);
          have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ q141 :); have q146 := (@Transfer.Prog.models_push q138.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q47 q46 (host p) (fun i =>
          ⟨PUnit.unit, Stage.e (q134 (q138.run i))⟩) (fun i => Stage.stock (q134 (q138.run i))) q144 q145 :); have q147 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q146 :); have q149 := (@Transfer.Prog.fits q138.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q148 q72 (fun i => ⟨⟨PUnit.unit, q134 (q138.run i)⟩, q139 i⟩) q142 q147 :); (Transfer.doneBase q138.stage _ q149 :) :);
          (Transfer.discharge _ _ _ _ _ q137 q150 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q133 Type Stage) q151 :)
        have q156 := Transfer.doneClose _ _ q153
        have q172 := fun (q1 : ShelfModel.Stage) => have q170 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q167 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i)))
          (q6 : Rep q4.stage f q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
          have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q9 :); have q166 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage g q12) => have q163 := (fun
          (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run (q14.run i))))) (q16 : Rep q14.stage h q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run
          (q11.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q17 :); have q162 := (fun
          (q19 : Reidx q14.stage) (q20 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run (q14.run (q19.run i)))))) (q21 : Rep q19.stage k q20) => have q22 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Stage) (fun ρ =>
          Gates ρ.2) q8 q7 f (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run i))))⟩) (fun i => q5 (q11.run (q14.run (q19.run i)))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q19)) (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f q5 q6 q11) q14) q19) :); have q24 := (@Transfer.Prog.models_push q19.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) q8 q23 g (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run i))))⟩, q5 (q11.run (q14.run (q19.run i)))⟩) (fun i => q12 (q14.run (q19.run i))) q22
          (@Rep.reidx _ q8 _ g _ (@Rep.reidx _ q8 _ g q12 q13 q14) q19) :); have q26 := (@Transfer.Prog.models_push q19.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 q25 h (fun i =>
          ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run i))))⟩, q5 (q11.run (q14.run (q19.run i)))⟩, q12 (q14.run (q19.run i))⟩) (fun i => q15 (q19.run i)) q24 (@Rep.reidx _ q8 _ h q15 q16 q19) :);
          have q27 := (@Transfer.Prog.models_push q19.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × Gates ρ.1.1.2) (fun ρ => Gates ρ.1.1.1.2) q8 (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 q25 h) k (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run i))))⟩, q5 (q11.run (q14.run (q19.run i)))⟩, q12 (q14.run
          (q19.run i))⟩, q15 (q19.run i)⟩) q20 q26 q21 :); have q28 := (@Transfer.Prog.tr_readProp q19.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × Gates ρ.1.1.2) × Gates ρ.1.1.1.2) (fun ρ => Gate
          (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ∧ Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.1.2 ∧ Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.2 ∧ Gate (Stage.stock ρ.1.1.1.1.2) ρ.2 ∧ Square (Stage.e ρ.1.1.1.1.2)
          (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × Gates ρ.1.1.2) (fun ρ => Gates ρ.1.1.1.2) q8 (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 q25 h) k) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run i))))⟩, q5 (q11.run (q14.run (q19.run i)))⟩, q12 (q14.run
          (q19.run i))⟩, q15 (q19.run i)⟩, q20 i⟩) q27 :); have q161 := (fun (q29 : Reidx q19.stage) (q30 : ∀ (i : ShelfModel.Sample), Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) (q5 (q11.run (q14.run (q19.run
          (q29.run i))))) ∧ Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) (q12 (q14.run (q19.run (q29.run i)))) ∧ Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) (q15 (q19.run
          (q29.run i))) ∧ Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) (q20 (q29.run i)) ∧ Square (Stage.e (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) (Stage.stock (q2 (q4.run (q11.run (q14.run
          (q19.run (q29.run i))))))) (q5 (q11.run (q14.run (q19.run (q29.run i))))) (q12 (q14.run (q19.run (q29.run i)))) (q15 (q19.run (q29.run i))) (q20 (q29.run i))) => have q40 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q39) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q11) q14) q19) q29)) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Env) q35 _ (model p) _ (fun i => Stage.e (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i)))))))
          (@Transfer.Prog.models_empty q29.stage) q40 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q29.stage)
          (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q19) q29)) :); have q56 := (@Transfer.Prog.models_push q29.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q47 q46 (host p)
          (fun i => ⟨PUnit.unit, Stage.e (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))⟩) (fun i => Stage.stock (q2 (q4.run (q11.run (q14.run (q19.run (q29.run i))))))) q41 q55 :); have q78 := (Rep.reidx (@Rep.reidx _ q8 _ f _
          (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f q5 q6 q11) q14) q19) q29 :); have q79 := (@Transfer.Prog.models_push q29.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run
          (q19.run (q29.run i)))))⟩) (fun i => q5 (q11.run (q14.run (q19.run (q29.run i))))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _
          (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q19) q29)) q78 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q77) _ q79 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.2) q72 _
          (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q23 q72 q81) _ (fun i => q5 (q11.run (q14.run (q19.run (q29.run i))))) q56 q80 :);
          have q104 := (@Transfer.Prog.models_push q29.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run (q29.run i)))))⟩) (fun i => q12 (q14.run (q19.run
          (q29.run i)))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q19) q29))
          (@Rep.reidx _ q8 _ g _ (@Rep.reidx _ q8 _ g _ (@Rep.reidx _ q8 _ g q12 q13 q14) q19) q29) :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q103) _ q104 :); have q107 := (Transfer.Prog.models_push _
          (fun ρ => Stock.Table ρ.1.2) q72 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q98 q72 q106) _ (fun i => q12 (q14.run (q19.run (q29.run i)))) q82 q105 :);
          have q129 := (@Transfer.Prog.models_push q29.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 h (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run (q29.run i)))))⟩) (fun i => q15 (q19.run (q29.run i)))
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q19) q29)) (@Rep.reidx _ q8 _ h _
          (@Rep.reidx _ q8 _ h q15 q16 q19) q29) :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q128) _ q129 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.1.1.2) q72 _ (Transfer.Prog.read
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q123 q72 q131) _ (fun i => q15 (q19.run (q29.run i))) q107 q130 :); have q154 := (@Transfer.Prog.models_push q29.stage ((_ : PUnit.{1}) × Stage)
          (fun ρ => Gates ρ.2) q8 q7 k (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run (q29.run i)))))⟩) (fun i => q20 (q29.run i)) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q29.stage)
          (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q19) q29)) (@Rep.reidx _ q8 _ k q20 q21 q29) :); have q155 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q153) _ q154 :);
          have q157 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.1.1.1.2) q72 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q148 q72 q156) _ (fun i => q20
          (q29.run i)) q132 q155 :); have q158 := (Transfer.Prog.tr_readProp _ (fun ρ => Square ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q157 :); have q160 := (Transfer.finish _ _ q158 (fun (q159 : ShelfModel.Sample) => q0
          (q30 q159)) :); (Transfer.doneBase q29.stage _ q160 :) :); (Transfer.dischargeProof _ _ _ e _ q28 q161 :) :); (Transfer.discharge _ _ _ _ _ q18 q162 :) :); have q164 := (Transfer.Prog.models_push _ (fun ρ => Stage)
          (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q165 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q164 :);
          (Transfer.discharge _ _ _ _ _ q165 q163 :) :); (Transfer.discharge _ _ _ _ _ q10 q166 :) :); have q168 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q169 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q168 :); (Transfer.discharge _ _ _ _ _ q169 q167 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q170 :)
        exact Transfer.doneClose _ _ q172); clear p a f g h square k e; intro p f g h k e); exact e.2.2.2.2

end Console
end OAI.NumberTheory.EllipticRank.Geo
