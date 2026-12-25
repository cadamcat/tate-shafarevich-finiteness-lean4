-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Geo.Console

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

namespace Console

variable {p : (fixed Stage)} {V : C.Obj} (a : Console p V)

/-- Slot mask projector. -/
def proj (P : Window p) := a.chip (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => ChipScalar (delta% (delta% ρ.1).2)) (fun ρ => diag (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ =>
  Scope (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p) P) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                                      (set_option backward.isDefEq.respectTransparency false in
                                       have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Scope (q2
                                         (q4.run i))) (q6 : Rep q4.stage P q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                         (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                         Stage) (fixed Stage) Transfer.Prog.empty p)) _ P _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q7 :); have q10 := (@Transfer.Prog.fits q4.stage
                                         ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => diag ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.readType
                                         ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                                         (fixed Stage) Transfer.Prog.empty p) P) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                                         (fixed Stage) Transfer.Prog.empty p)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 q9 :); (Transfer.doneBase q4.stage _ q10 :) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                         (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q12 :); (Transfer.discharge _ _ _ _ _ q13 q11 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q14 :)
                                       exact Transfer.doneClose _ _ q16)))

/-- Associated subobject; preserves intersections/unions as meet/join. -/
def view (P : Window p) := (a.proj P).range

theorem legal_proj : Legal a.proj := by unfold proj; exact fun I => plot_fun fun J r x a_1 => Plot.app (legal_chip a J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => diag ρ.2)
  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) J) ‹Plot x›))
theorem legal_view : Legal a.view := by unfold view; exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Hom.legal_range J) (legal_auto V J)) (legal_auto V J)) (Plot.app (legal_proj a J) ‹Plot x›)

variable {P Q R : Window p} {x : V.El ⊤}

theorem proj_top (h : (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => ∀ (i : Slot (delta% (delta% ρ.1).2)), (delta% ρ.2) i) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2))
  (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p) P))) : a.proj P = .id V :=
  a.chip_identity (by (suffices q0 : ∀ {p : Stage} {P : Scope p}, (∀ (i : Slot p), P i) → diag P = Stock.identity (Stage.stock p) from (by
                          set_option backward.isDefEq.respectTransparency false in
                          let q4 := fixed Stage
                          let q8 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p
                          let q9 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q8
                          let q12 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q9 q8 P
                          let q28 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8
                          have q33 := fun (q17 : ShelfModel.Stage) => have q31 := (fun (q18 : ShelfModel.Sample → Stage) (q19 : Rep q17 p q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q18
                            (@Transfer.Prog.models_empty q17) q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q20 :); have q30 := (fun (q22 : Reidx q17) (q23 : (i : ShelfModel.Sample) → Scope (q18 (q22.run i)))
                            (q24 : Rep q22.stage P q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q18 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q19 q22) :);
                            have q26 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q9 _ P _ q23 q25 q24 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q25 :);
                            have q29 := (@Transfer.Prog.fits.{0, 0} q22.stage ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => diag ρ.2) q12 q28 (fun i => ⟨⟨PUnit.unit, q18 (q22.run i)⟩, q23 i⟩) q26 q27 :);
                            (Transfer.doneBase q22.stage _ q29 :) :); (Transfer.discharge _ _ _ _ _ q21 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type Stage) q31 :)
                          have q35 := Transfer.doneClose _ _ q33
                          let q36 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => diag ρ.2) q12 q28 q35
                          have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q42 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Scope (q2 (q5.run i)))
                            (q7 : Rep q5.stage P q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
                            have q11 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q9 _ P _ q6 q10 q7 :); have q13 := (@Transfer.Prog.tr_readProp q5.stage ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ =>
                            ∀ (i : Slot ρ.1.2), ρ.2 i) q12 (fun i => ⟨⟨PUnit.unit, q2 (q5.run i)⟩, q6 i⟩) q11 :); have q41 := (fun (q14 : Reidx q5.stage) (q15 : ∀ (i : ShelfModel.Sample) (i_1 : Slot (q2 (q5.run (q14.run i)))), q6
                            (q14.run i) i_1) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q5) q14) :);
                            have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ (@Transfer.Prog.models_push _ _ _ q9 q8 P _ _ q16 (@Rep.reidx _ q9 _ P q6 q7 q14)) :);
                            have q37 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q28 q8 q36 (fun i => ⟨PUnit.unit, q2 (q5.run (q14.run i))⟩) (fun i => diag (q6 (q14.run i))) q16 q34 :);
                            have q38 := (@Transfer.Prog.tr_readProp q14.stage ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ρ.2 = Stock.identity (Stage.stock ρ.1.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ =>
                            ChipScalar ρ.2) q28 q8 q36) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q14.run i))⟩, diag (q6 (q14.run i))⟩) q37 :); have q40 := (Transfer.finish _ _ q38 (fun (q39 : ShelfModel.Sample) => q0 (q15 q39)) :);
                            (Transfer.doneBase q14.stage _ q40 :) :); (Transfer.dischargeProof _ _ _ h _ q13 q41 :) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                            have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q43 :); (Transfer.discharge _ _ _ _ _ q44 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q45 :)
                          exact Transfer.doneClose _ _ q47); clear p a P proj_top h; intro p P h); exact diag.identity _ h)

theorem proj_bot (h : (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => ∀ (i : Slot (delta% (delta% ρ.1).2)), ¬(delta% ρ.2) i) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2))
  (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p) P))) : a.proj P = 0 :=
  a.chip_zero (by (suffices q0 : ∀ {p : Stage} {P : Scope p}, (∀ (i : Slot p), ¬P i) → diag P = 0 from (by
                      set_option backward.isDefEq.respectTransparency false in
                      let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                      let q24 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7
                      let q26 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7) q7 P
                      have q31 := fun (q14 : ShelfModel.Stage) => have q29 := (fun (q15 : ShelfModel.Sample → Stage) (q16 : Rep q14 p q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q15
                        (@Transfer.Prog.models_empty q14) q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q17 :); have q28 := (fun (q19 : Reidx q14) (q20 : (i : ShelfModel.Sample) → Scope (q15 (q19.run i)))
                        (q21 : Rep q19.stage P q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q15 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q16 q19) :);
                        have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ =>
                        Scope ρ.2) q7) _ P _ q20 q22 q21 :); have q27 := (@Transfer.Prog.fits q19.stage ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => diag ρ.2) q26 q24 (fun i => ⟨⟨PUnit.unit, q15
                        (q19.run i)⟩, q20 i⟩) q25 q23 :); (Transfer.doneBase q19.stage _ q27 :) :); (Transfer.discharge _ _ _ _ _ q18 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type Stage) q29 :)
                      have q33 := Transfer.doneClose _ _ q31
                      have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q39 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Scope (q2 (q4.run i)))
                        (q6 : Rep q4.stage P q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                        have q9 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7) _ P _ q5 q8 q6 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                        ∀ (i : Slot ρ.1.2), ¬ρ.2 i) _ _ q9 :); have q38 := (fun (q11 : Reidx q4.stage) (q12 : ∀ (i : ShelfModel.Sample) (i_1 : Slot (q2 (q4.run (q11.run i)))), ¬q5 (q11.run i) i_1) => have q13 := (Transfer.Prog.models_push _
                        (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
                        (Transfer.doneClose _ _ q31) _ (@Transfer.Prog.models_push _ _ _ _ q7 P _ _ q13 (@Rep.reidx _ _ _ P q5 q6 q11)) :); have q34 := (@Transfer.Prog.models_push q11.stage ((_ : PUnit.{1}) × Stage) (fun ρ =>
                        ChipScalar ρ.2) q24 q7 (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => diag ρ.2) q26 q24 q33) (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run i))⟩) (fun i => diag (q5
                        (q11.run i))) q13 q32 :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 = 0) _ _ q34 :); have q37 := (Transfer.finish _ _ q35 (fun (q36 : ShelfModel.Sample) => q0 (q12 q36)) :);
                        (Transfer.doneBase q11.stage _ q37 :) :); (Transfer.dischargeProof _ _ _ h _ q10 q38 :) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                        have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q40 :); (Transfer.discharge _ _ _ _ _ q41 q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q42 :)
                      exact Transfer.doneClose _ _ q44); clear p a P proj_bot h; intro p P h); exact diag.zero _ h)

theorem proj_mul (h : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) × Scope (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => ∀ (i : Slot
  (delta% (delta% (delta% (delta% ρ.1).1).1).2)), (delta% (delta% (delta% ρ.1).1).2) i ↔ (delta% (delta% ρ.1).2) i ∧ (delta% ρ.2) i) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) × Scope
  (delta% (delta% ρ.1).2)) (fun ρ => Scope (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => Scope (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope
  (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) R) P) Q))) :
    a.proj R = (a.proj P).comp (a.proj Q) := by
  apply a.chip_mul
  (suffices q0 : ∀ {p : Stage} {R P Q : Scope p}, (∀ (i : Slot p), R i ↔ P i ∧ Q i) → Scalar (Stage.stock p) (diag P) ∧ Scalar (Stage.stock p) (diag Q) ∧ diag R = Stock.mul (Stage.stock p) (diag P) (diag Q) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Stage
      let q8 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p
      let q9 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q8
      let q36 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q9 q8 P
      let q37 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8
      have q42 := fun (q25 : ShelfModel.Stage) => have q40 := (fun (q26 : ShelfModel.Sample → Stage) (q27 : Rep q25 p q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q26 (@Transfer.Prog.models_empty q25) q27 :);
        have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q28 :); have q39 := (fun (q30 : Reidx q25) (q31 : (i : ShelfModel.Sample) → Scope (q26 (q30.run i))) (q32 : Rep q30.stage P q31) =>
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q26 (q30.run i)) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q27 q30) :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
        Scope ρ.2) q9 _ P _ q31 q33 q32 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q33 :); have q38 := (@Transfer.Prog.fits q30.stage ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => ChipScalar ρ.1.2)
        (fun ρ => diag ρ.2) q36 q37 (fun i => ⟨⟨PUnit.unit, q26 (q30.run i)⟩, q31 i⟩) q34 q35 :); (Transfer.doneBase q30.stage _ q38 :) :); (Transfer.discharge _ _ _ _ _ q29 q39 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type Stage) q40 :)
      have q44 := Transfer.doneClose _ _ q42
      let q45 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => diag ρ.2) q36 q37 q44
      let q58 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q9 q8 Q
      have q63 := fun (q47 : ShelfModel.Stage) => have q61 := (fun (q48 : ShelfModel.Sample → Stage) (q49 : Rep q47 p q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q48 (@Transfer.Prog.models_empty q47) q49 :);
        have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q50 :); have q60 := (fun (q52 : Reidx q47) (q53 : (i : ShelfModel.Sample) → Scope (q48 (q52.run i))) (q54 : Rep q52.stage Q q53) =>
        have q55 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q48 (q52.run i)) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx q49 q52) :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
        Scope ρ.2) q9 _ Q _ q53 q55 q54 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q55 :); have q59 := (@Transfer.Prog.fits q52.stage ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => ChipScalar ρ.1.2)
        (fun ρ => diag ρ.2) q58 q37 (fun i => ⟨⟨PUnit.unit, q48 (q52.run i)⟩, q53 i⟩) q56 q57 :); (Transfer.doneBase q52.stage _ q59 :) :); (Transfer.discharge _ _ _ _ _ q51 q60 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 Type Stage) q61 :)
      let q65 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q37 q8 q45
      have q66 := Transfer.doneClose _ _ q63
      let q67 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => diag ρ.2) q58 q37 q66
      let q80 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q9 q8 R
      have q85 := fun (q69 : ShelfModel.Stage) => have q83 := (fun (q70 : ShelfModel.Sample → Stage) (q71 : Rep q69 p q70) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q70 (@Transfer.Prog.models_empty q69) q71 :);
        have q73 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q72 :); have q82 := (fun (q74 : Reidx q69) (q75 : (i : ShelfModel.Sample) → Scope (q70 (q74.run i))) (q76 : Rep q74.stage R q75) =>
        have q77 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q70 (q74.run i)) (@Transfer.Prog.models_empty q74.stage) (Rep.reidx q71 q74) :); have q78 := (Transfer.Prog.models_push _ (fun ρ =>
        Scope ρ.2) q9 _ R _ q75 q77 q76 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q77 :); have q81 := (@Transfer.Prog.fits q74.stage ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => ChipScalar ρ.1.2)
        (fun ρ => diag ρ.2) q80 q37 (fun i => ⟨⟨PUnit.unit, q70 (q74.run i)⟩, q75 i⟩) q78 q79 :); (Transfer.doneBase q74.stage _ q81 :) :); (Transfer.discharge _ _ _ _ _ q73 q82 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q69 Type Stage) q83 :)
      let q87 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q37 q65 q67
      have q88 := Transfer.doneClose _ _ q85
      let q89 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => diag ρ.2) q80 q37 q88
      have q104 := fun (q1 : ShelfModel.Stage) => have q102 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q99 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Scope (q2 (q5.run i))) (q7 : Rep q5.stage R q6) =>
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q10 :);
        have q98 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → Scope (q2 (q5.run (q12.run i)))) (q14 : Rep q12.stage P q13) => have q95 := (fun (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → Scope (q2 (q5.run
        (q12.run (q15.run i))))) (q17 : Rep q15.stage Q q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q12) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q9 _ R _ (fun i => q6 (q12.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q7 q12) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
        Scope ρ.1.2) q9 _ P _ (fun i => q13 (q15.run i)) q19 (Rep.reidx q14 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q9 _ Q _ q16 q20 q17 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (i : Slot ρ.1.1.1.2), ρ.1.1.2 i ↔ ρ.1.2 i ∧ ρ.2 i) _ _ q21 :); have q94 := (fun (q23 : Reidx q15.stage) (q24 : ∀ (i : ShelfModel.Sample) (i_1 : Slot (q2 (q5.run (q12.run (q15.run (q23.run i)))))), q6 (q12.run (q15.run
        (q23.run i))) i_1 ↔ q13 (q15.run (q23.run i)) i_1 ∧ q16 (q23.run i) i_1) => have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q42) _ (@Transfer.Prog.models_push _ _ _ q9 q8 P _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q15) q23)) (@Rep.reidx _ q9 _ P _ (Rep.reidx q14 q15) q23)) :);
        have q46 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q37 q8 q45 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q15.run (q23.run i))))⟩) (fun i => diag (q13 (q15.run (q23.run i))))
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q15) q23)) q43 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q63) _ (@Transfer.Prog.models_push _ _ _ q9 q8 Q _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q12) q15) q23)) (@Rep.reidx _ q9 _ Q q16 q17 q23)) :); have q68 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q37 q65 q67 (fun i =>
        ⟨⟨PUnit.unit, q2 (q5.run (q12.run (q15.run (q23.run i))))⟩, diag (q13 (q15.run (q23.run i)))⟩) (fun i => diag (q16 (q23.run i))) q46 q64 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q85) _
        (@Transfer.Prog.models_push _ _ _ q9 q8 R _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q15) q23))
        (@Rep.reidx _ q9 _ R _ (Rep.reidx (Rep.reidx q7 q12) q15) q23)) :); have q90 := (@Transfer.Prog.models_push q23.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) (fun ρ =>
        ChipScalar ρ.1.1.2) q37 q87 q89 (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q15.run (q23.run i))))⟩, diag (q13 (q15.run (q23.run i)))⟩, diag (q16 (q23.run i))⟩) (fun i => diag (q6 (q12.run (q15.run (q23.run i))))) q68 q86 :);
        have q91 := (@Transfer.Prog.tr_readProp q23.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) × ChipScalar ρ.1.1.2) (fun ρ => Scalar (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar
        (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ ρ.2 = Stock.mul (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ρ.1.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q37 q87 q89)
        (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q15.run (q23.run i))))⟩, diag (q13 (q15.run (q23.run i)))⟩, diag (q16 (q23.run i))⟩, diag (q6 (q12.run (q15.run (q23.run i))))⟩) q90 :); have q93 := (Transfer.finish _ _ q91 (fun
        (q92 : ShelfModel.Sample) => q0 (q24 q92)) :); (Transfer.doneBase q23.stage _ q93 :) :); (Transfer.dischargeProof _ _ _ h _ q22 q94 :) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run
        (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q96 :); (Transfer.discharge _ _ _ _ _ q97 q95 :) :);
        (Transfer.discharge _ _ _ _ _ q11 q98 :) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q100 :);
        (Transfer.discharge _ _ _ _ _ q101 q99 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q102 :)
      exact Transfer.doneClose _ _ q104); clear p a P Q R proj_mul h; intro p R P Q h)
  exact ⟨diag.scalar _,diag.scalar _,(diag.mul h).symm⟩

theorem proj_add (h : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) × Scope (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => ∀ (i : Slot
  (delta% (delta% (delta% (delta% ρ.1).1).1).2)), (delta% (delta% (delta% ρ.1).1).2) i ↔ (delta% (delta% ρ.1).2) i ∨ (delta% ρ.2) i) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) × Scope
  (delta% (delta% ρ.1).2)) (fun ρ => Scope (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => Scope (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope
  (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) R) P) Q))) (
                                                d : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) (fun ρ => ∀ (i : Slot
                                                  (delta% (delta% (delta% ρ.1).1).2)), (delta% (delta% ρ.1).2) i → ¬(delta% ρ.2) i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => Scope
                                                  (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p))
                                                  (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2))
                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) P) Q))) :
    a.proj R = a.proj P + a.proj Q := by
  apply a.chip_add
  (suffices q0 : ∀ {p : Stage} {R P Q : Scope p}, (∀ (i : Slot p), R i ↔ P i ∨ Q i) → (∀ (i : Slot p), P i → ¬Q i) → Scalar (Stage.stock p) (diag P) ∧ Scalar (Stage.stock p) (diag Q) ∧ Scalar (Stage.stock p)
     (diag R) ∧ diag R = diag P + diag Q from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Stage
      let q8 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p
      let q9 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q8
      let q43 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q9 q8 P
      let q44 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8
      have q49 := fun (q32 : ShelfModel.Stage) => have q47 := (fun (q33 : ShelfModel.Sample → Stage) (q34 : Rep q32 p q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q33 (@Transfer.Prog.models_empty q32) q34 :);
        have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q35 :); have q46 := (fun (q37 : Reidx q32) (q38 : (i : ShelfModel.Sample) → Scope (q33 (q37.run i))) (q39 : Rep q37.stage P q38) =>
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q33 (q37.run i)) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q34 q37) :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
        Scope ρ.2) q9 _ P _ q38 q40 q39 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q40 :); have q45 := (@Transfer.Prog.fits q37.stage ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => ChipScalar ρ.1.2)
        (fun ρ => diag ρ.2) q43 q44 (fun i => ⟨⟨PUnit.unit, q33 (q37.run i)⟩, q38 i⟩) q41 q42 :); (Transfer.doneBase q37.stage _ q45 :) :); (Transfer.discharge _ _ _ _ _ q36 q46 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 Type Stage) q47 :)
      have q51 := Transfer.doneClose _ _ q49
      let q52 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => diag ρ.2) q43 q44 q51
      let q65 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q9 q8 Q
      have q70 := fun (q54 : ShelfModel.Stage) => have q68 := (fun (q55 : ShelfModel.Sample → Stage) (q56 : Rep q54 p q55) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q55 (@Transfer.Prog.models_empty q54) q56 :);
        have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q57 :); have q67 := (fun (q59 : Reidx q54) (q60 : (i : ShelfModel.Sample) → Scope (q55 (q59.run i))) (q61 : Rep q59.stage Q q60) =>
        have q62 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q55 (q59.run i)) (@Transfer.Prog.models_empty q59.stage) (Rep.reidx q56 q59) :); have q63 := (Transfer.Prog.models_push _ (fun ρ =>
        Scope ρ.2) q9 _ Q _ q60 q62 q61 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q62 :); have q66 := (@Transfer.Prog.fits q59.stage ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => ChipScalar ρ.1.2)
        (fun ρ => diag ρ.2) q65 q44 (fun i => ⟨⟨PUnit.unit, q55 (q59.run i)⟩, q60 i⟩) q63 q64 :); (Transfer.doneBase q59.stage _ q66 :) :); (Transfer.discharge _ _ _ _ _ q58 q67 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q54 Type Stage) q68 :)
      let q72 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q44 q8 q52
      have q73 := Transfer.doneClose _ _ q70
      let q74 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => diag ρ.2) q65 q44 q73
      let q87 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q9 q8 R
      have q92 := fun (q76 : ShelfModel.Stage) => have q90 := (fun (q77 : ShelfModel.Sample → Stage) (q78 : Rep q76 p q77) => have q79 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q77 (@Transfer.Prog.models_empty q76) q78 :);
        have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q79 :); have q89 := (fun (q81 : Reidx q76) (q82 : (i : ShelfModel.Sample) → Scope (q77 (q81.run i))) (q83 : Rep q81.stage R q82) =>
        have q84 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q77 (q81.run i)) (@Transfer.Prog.models_empty q81.stage) (Rep.reidx q78 q81) :); have q85 := (Transfer.Prog.models_push _ (fun ρ =>
        Scope ρ.2) q9 _ R _ q82 q84 q83 :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q84 :); have q88 := (@Transfer.Prog.fits q81.stage ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => ChipScalar ρ.1.2)
        (fun ρ => diag ρ.2) q87 q44 (fun i => ⟨⟨PUnit.unit, q77 (q81.run i)⟩, q82 i⟩) q85 q86 :); (Transfer.doneBase q81.stage _ q88 :) :); (Transfer.discharge _ _ _ _ _ q80 q89 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76 Type Stage) q90 :)
      have q94 := Transfer.doneClose _ _ q92
      have q111 := fun (q1 : ShelfModel.Stage) => have q109 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q106 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Scope (q2 (q5.run i))) (q7 : Rep q5.stage R q6) =>
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q10 :);
        have q105 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → Scope (q2 (q5.run (q12.run i)))) (q14 : Rep q12.stage P q13) => have q102 := (fun (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → Scope (q2 (q5.run
        (q12.run (q15.run i))))) (q17 : Rep q15.stage Q q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q12) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q9 _ R _ (fun i => q6 (q12.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q7 q12) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
        Scope ρ.1.2) q9 _ P _ (fun i => q13 (q15.run i)) q19 (Rep.reidx q14 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q9 _ Q _ q16 q20 q17 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (i : Slot ρ.1.1.1.2), ρ.1.1.2 i ↔ ρ.1.2 i ∨ ρ.2 i) _ _ q21 :); have q101 := (fun (q23 : Reidx q15.stage) (q24 : ∀ (i : ShelfModel.Sample) (i_1 : Slot (q2 (q5.run (q12.run (q15.run (q23.run i)))))), q6 (q12.run (q15.run
        (q23.run i))) i_1 ↔ q13 (q15.run (q23.run i)) i_1 ∨ q16 (q23.run i) i_1) => have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q15) q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _
        (fun i => q2 (q5.run (q12.run (q15.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q9 _ P _ (fun i => q13 (q15.run (q23.run i))) q26 (Rep.reidx
        (Rep.reidx q14 q15) q23) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q9 _ Q _ (fun i => q16 (q23.run i)) q27 (Rep.reidx q17 q23) :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (i : Slot ρ.1.1.2), ρ.1.2 i → ¬ρ.2 i) _ _ q28 :); have q100 := (fun (q30 : Reidx q23.stage) (q31 : ∀ (i : ShelfModel.Sample) (i_1 : Slot (q2 (q5.run (q12.run (q15.run (q23.run (q30.run i))))))), q13 (q15.run (q23.run
        (q30.run i))) i_1 → ¬q16 (q23.run (q30.run i)) i_1) => have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ (@Transfer.Prog.models_push _ _ _ q9 q8 P _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ p _ q25 q30)) (@Rep.reidx _ q9 _ P _ (Rep.reidx (Rep.reidx q14 q15) q23) q30)) :); have q53 := (@Transfer.Prog.models_push q30.stage ((_ : PUnit.{1}) × Stage) (fun ρ =>
        ChipScalar ρ.2) q44 q8 q52 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q15.run (q23.run (q30.run i)))))⟩) (fun i => diag (q13 (q15.run (q23.run (q30.run i))))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ p _ q25 q30)) q50 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q70) _ (@Transfer.Prog.models_push _ _ _ q9 q8 Q _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ p _ q25 q30)) (@Rep.reidx _ q9 _ Q _ (Rep.reidx q17 q23) q30)) :); have q75 := (@Transfer.Prog.models_push q30.stage
        ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q44 q72 q74 (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run (q15.run (q23.run (q30.run i)))))⟩, diag (q13 (q15.run (q23.run (q30.run i))))⟩) (fun i => diag
        (q16 (q23.run (q30.run i)))) q53 q71 :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q92) _ (@Transfer.Prog.models_push _ _ _ q9 q8 R _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ p _ q25 q30)) (@Rep.reidx _ q9 _ R _ (@Rep.reidx _ q9 _ R _ (Rep.reidx (Rep.reidx q7 q12) q15) q23) q30)) :); have q95 := (@Transfer.Prog.models_push q30.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q44 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q44 q72 q74)
        (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => diag ρ.2) q87 q44 q94) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q15.run (q23.run (q30.run i)))))⟩, diag (q13 (q15.run
        (q23.run (q30.run i))))⟩, diag (q16 (q23.run (q30.run i)))⟩) (fun i => diag (q6 (q12.run (q15.run (q23.run (q30.run i)))))) q75 q93 :); have q96 := (Transfer.Prog.tr_readProp _ (fun ρ => Scalar
        (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.2 ∧ ρ.2 = ρ.1.1.2 + ρ.1.2) _ _ q95 :); have q98 := (fun (q97 : ShelfModel.Sample) => q0 (q24 (q30.run q97)) (q31 q97) :);
        (Transfer.doneBase q30.stage _ (Transfer.finish _ _ q96 q98) :) :); (Transfer.dischargeProof _ _ _ d _ q29 q100 :) :); (Transfer.dischargeProof _ _ _ h _ q22 q101 :) :); have q103 := (Transfer.Prog.models_push _ (fun ρ =>
        Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :); have q104 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q103 :);
        (Transfer.discharge _ _ _ _ _ q104 q102 :) :); (Transfer.discharge _ _ _ _ _ q11 q105 :) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q108 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q107 :); (Transfer.discharge _ _ _ _ _ q108 q106 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q109 :)
      exact Transfer.doneClose _ _ q111); clear p a P Q R proj_add h d; intro p R P Q h d)
  exact ⟨diag.scalar _,diag.scalar _,diag.scalar _,diag.add h d⟩

@[simp] theorem proj_proj (P : Window p) (x : V.El ⊤) :
    a.proj P (a.proj P x) = a.proj P x :=
  (Hom.comp_apply ..).symm.trans (Hom.congr (a.proj_mul (by (suffices q0 : ∀ {p : Stage} (P : Scope p) (i : Slot p), P i ↔ P i ∧ P i from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                let q7 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
                                                                have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q16 := (fun (q4 : Reidx q1)
                                                                  (q5 : (i : ShelfModel.Sample) → Scope (q2 (q4.run i))) (q6 : Rep q4.stage P q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2
                                                                  (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q7 _ P _ q5 q8 q6 :);
                                                                  have q10 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q7 _ P _ q5 q9 q6 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q7 _ P _ q5 q10 q6 :);
                                                                  have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.1.1.2), ρ.1.1.2 i ↔ ρ.1.2 i ∧ ρ.2 i) _ _ q11 :); have q14 := (fun (q13 : ShelfModel.Sample) => @q0 (q2
                                                                  (q4.run q13)) (q5 q13) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q12 q14) :) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                                                  (@Transfer.Prog.models_empty q1) q3 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q17 :); (Transfer.discharge _ _ _ _ _ q18 q16 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q19 :)
                                                                exact Transfer.doneClose _ _ q21); clear p a proj_proj P; intro p P); simp)).symm x)

theorem proj_mem (P) (x : V.El ⊤) : a.proj P x ∈ₕ a.view P := Hom.apply_mem_range ..

theorem mem_view : x ∈ₕ a.view P ↔ a.proj P x = x := by
  rw [view,Hom.mem_range]
  constructor
  · rintro ⟨y,rfl⟩; simp
  · exact fun h => ⟨x,h⟩

theorem view_top (h : (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => ∀ (i : Slot (delta% (delta% ρ.1).2)), (delta% ρ.2) i) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2))
  (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p) P))) : a.view P = ⊤ := by
  ext; simp [a.mem_view,a.proj_top h]

theorem view_bot (h : (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => ∀ (i : Slot (delta% (delta% ρ.1).2)), ¬(delta% ρ.2) i) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2))
  (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p) P))) : a.view P = ⊥ := by
  ext; simp [a.mem_view,a.proj_bot h,eq_comm]

theorem view_mono (h : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) (fun ρ => ∀ (i : Slot (delta% (delta% (delta% ρ.1).1).2)), (delta% (delta% ρ.1).2) i → (delta% ρ.2) i)
  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => Scope (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) P) Q))) : a.view P ≤ a.view Q := by
  have f : a.proj P = (a.proj Q).comp (a.proj P) := by
    apply a.proj_mul
    (suffices q0 : ∀ {p : Stage} {P Q : Scope p}, (∀ (i : Slot p), P i → Q i) → ∀ (i : Slot p), P i ↔ Q i ∧ P i from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
        have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q28 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Scope (q2 (q4.run i))) (q6 : Rep q4.stage P q5) =>
          have q25 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q8.run i)))) (q10 : Rep q8.stage Q q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run
          (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q7 _ P _ (fun i => q5 (q8.run i)) q11 (Rep.reidx q6 q8) :);
          have q13 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q7 _ Q _ q9 q12 q10 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.1.2), ρ.1.2 i → ρ.2 i) _ _ q13 :); have q24 := (fun (q15 : Reidx q8.stage)
          (q16 : ∀ (i : ShelfModel.Sample) (i_1 : Slot (q2 (q4.run (q8.run (q15.run i))))), q5 (q8.run (q15.run i)) i_1 → q9 (q15.run i) i_1) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2
          (q4.run (q8.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q15) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q7 _ P _ (fun i => q5 (q8.run
          (q15.run i))) q17 (Rep.reidx (Rep.reidx q6 q8) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q7 _ Q _ (fun i => q9 (q15.run i)) q18 (Rep.reidx q10 q15) :); have q20 := (Transfer.Prog.models_push _
          (fun ρ => Scope ρ.1.1.2) q7 _ P _ (fun i => q5 (q8.run (q15.run i))) q19 (Rep.reidx (Rep.reidx q6 q8) q15) :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.1.1.2), ρ.1.1.2 i ↔ ρ.1.2 i ∧ ρ.2 i) _ _ q20 :);
          have q23 := (Transfer.finish _ _ q21 (fun (q22 : ShelfModel.Sample) => q0 (q16 q22)) :); (Transfer.doneBase q15.stage _ q23 :) :); (Transfer.dischargeProof _ _ _ h _ q14 q24 :) :); have q26 := (Transfer.Prog.models_push _
          (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q26 :);
          (Transfer.discharge _ _ _ _ _ q27 q25 :) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Scope ρ.2) _ _ q29 :); (Transfer.discharge _ _ _ _ _ q30 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q31 :)
        exact Transfer.doneClose _ _ q33); clear p a P Q view_mono h; intro p P Q h)
    exact fun i => ⟨fun p => ⟨h i p,p⟩,And.right⟩
  rw [Sub.le_iff]
  intro x hx
  replace hx := a.mem_view.mp hx
  exact a.mem_view.mpr (by simpa [hx] using Hom.congr f.symm x)

theorem view_inf (h : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) × Scope (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => ∀ (i : Slot
  (delta% (delta% (delta% (delta% ρ.1).1).1).2)), (delta% (delta% (delta% ρ.1).1).2) i ↔ (delta% (delta% ρ.1).2) i ∧ (delta% ρ.2) i) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) × Scope
  (delta% (delta% ρ.1).2)) (fun ρ => Scope (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => Scope (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope
  (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) R) P) Q))) : a.view R = a.view P ⊓ a.view Q := by
  apply le_antisymm
  · exact le_inf
      (a.view_mono (by (suffices q0 : ∀ {p : Stage} {R P Q : Scope p}, (∀ (i : Slot p), R i ↔ P i ∧ Q i) → ∀ (i : Slot p), R i → P i from (by
                           set_option backward.isDefEq.respectTransparency false in
                           let q7 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
                           have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q35 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Scope (q2 (q4.run i)))
                             (q6 : Rep q4.stage R q5) => have q32 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q8.run i)))) (q10 : Rep q8.stage P q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                             Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q11 :);
                             have q31 := (fun (q13 : Reidx q8.stage) (q14 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q8.run (q13.run i))))) (q15 : Rep q13.stage Q q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                             (fixed Stage) _ p _ (fun i => q2 (q4.run (q8.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
                             Scope ρ.2) q7 _ R _ (fun i => q5 (q8.run (q13.run i))) q16 (Rep.reidx (Rep.reidx q6 q8) q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q7 _ P _ (fun i => q9 (q13.run i)) q17
                             (Rep.reidx q10 q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q7 _ Q _ q14 q18 q15 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                             ∀ (i : Slot ρ.1.1.1.2), ρ.1.1.2 i ↔ ρ.1.2 i ∧ ρ.2 i) _ _ q19 :); have q30 := (fun (q21 : Reidx q13.stage) (q22 : ∀ (i : ShelfModel.Sample) (i_1 : Slot (q2 (q4.run (q8.run (q13.run (q21.run i)))))), q5 (q8.run
                             (q13.run (q21.run i))) i_1 ↔ q9 (q13.run (q21.run i)) i_1 ∧ q14 (q21.run i) i_1) => have q23 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q13) q21 :); have q24 := (Transfer.Prog.models_push _
                             (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q8.run (q13.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q7 _ R _
                             (fun i => q5 (q8.run (q13.run (q21.run i)))) q24 (Rep.reidx (Rep.reidx (Rep.reidx q6 q8) q13) q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q7 _ P _ (fun i => q9 (q13.run
                             (q21.run i))) q25 (Rep.reidx (Rep.reidx q10 q13) q21) :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.1.2), ρ.1.2 i → ρ.2 i) _ _ q26 :); have q29 := (Transfer.finish _ _ q27 (fun
                             (q28 : ShelfModel.Sample) => q0 (q22 q28)) :); (Transfer.doneBase q21.stage _ q29 :) :); (Transfer.dischargeProof _ _ _ h _ q20 q30 :) :); (Transfer.discharge _ _ _ _ _ q12 q31 :) :);
                             have q33 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q34 := (Transfer.Prog.rep_readType _
                             (fun ρ => Scope ρ.2) _ _ q33 :); (Transfer.discharge _ _ _ _ _ q34 q32 :) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                             have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q36 :); (Transfer.discharge _ _ _ _ _ q37 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q38 :)
                           exact Transfer.doneClose _ _ q40); clear p a P Q R view_inf h; intro p R P Q h); exact fun i g => ((h i).mp g).1))
      (a.view_mono (by (suffices q0 : ∀ {p : Stage} {R P Q : Scope p}, (∀ (i : Slot p), R i ↔ P i ∧ Q i) → ∀ (i : Slot p), R i → Q i from (by
                           set_option backward.isDefEq.respectTransparency false in
                           let q7 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
                           have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q35 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Scope (q2 (q4.run i)))
                             (q6 : Rep q4.stage R q5) => have q32 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q8.run i)))) (q10 : Rep q8.stage P q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                             Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q11 :);
                             have q31 := (fun (q13 : Reidx q8.stage) (q14 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q8.run (q13.run i))))) (q15 : Rep q13.stage Q q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                             (fixed Stage) _ p _ (fun i => q2 (q4.run (q8.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
                             Scope ρ.2) q7 _ R _ (fun i => q5 (q8.run (q13.run i))) q16 (Rep.reidx (Rep.reidx q6 q8) q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q7 _ P _ (fun i => q9 (q13.run i)) q17
                             (Rep.reidx q10 q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q7 _ Q _ q14 q18 q15 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                             ∀ (i : Slot ρ.1.1.1.2), ρ.1.1.2 i ↔ ρ.1.2 i ∧ ρ.2 i) _ _ q19 :); have q30 := (fun (q21 : Reidx q13.stage) (q22 : ∀ (i : ShelfModel.Sample) (i_1 : Slot (q2 (q4.run (q8.run (q13.run (q21.run i)))))), q5 (q8.run
                             (q13.run (q21.run i))) i_1 ↔ q9 (q13.run (q21.run i)) i_1 ∧ q14 (q21.run i) i_1) => have q23 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q13) q21 :); have q24 := (Transfer.Prog.models_push _
                             (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q8.run (q13.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q7 _ R _
                             (fun i => q5 (q8.run (q13.run (q21.run i)))) q24 (Rep.reidx (Rep.reidx (Rep.reidx q6 q8) q13) q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q7 _ Q _ (fun i => q14 (q21.run i)) q25
                             (Rep.reidx q15 q21) :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.1.2), ρ.1.2 i → ρ.2 i) _ _ q26 :); have q29 := (Transfer.finish _ _ q27 (fun (q28 : ShelfModel.Sample) => q0
                             (q22 q28)) :); (Transfer.doneBase q21.stage _ q29 :) :); (Transfer.dischargeProof _ _ _ h _ q20 q30 :) :); (Transfer.discharge _ _ _ _ _ q12 q31 :) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                             (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q33 :);
                             (Transfer.discharge _ _ _ _ _ q34 q32 :) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q37 := (Transfer.Prog.rep_readType _
                             (fun ρ => Scope ρ.2) _ _ q36 :); (Transfer.discharge _ _ _ _ _ q37 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q38 :)
                           exact Transfer.doneClose _ _ q40); clear p a P Q R view_inf h; intro p R P Q h); exact fun i g => ((h i).mp g).2))
  · rw [Sub.le_iff]
    simp only [Sub.mem_inf,a.mem_view,a.proj_mul h,Hom.comp_apply]
    rintro x ⟨hx,g⟩
    rw [g,hx]

set_option maxHeartbeats 4000000 in
theorem view_sup (h : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) × Scope (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => ∀ (i : Slot
  (delta% (delta% (delta% (delta% ρ.1).1).1).2)), (delta% (delta% (delta% ρ.1).1).2) i ↔ (delta% (delta% ρ.1).2) i ∨ (delta% ρ.2) i) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) × Scope
  (delta% (delta% ρ.1).2)) (fun ρ => Scope (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => Scope (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope
  (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) R) P) Q))) : a.view R = a.view P ⊔ a.view Q := by
  refine le_antisymm ?_ (sup_le
    (a.view_mono (by (suffices q0 : ∀ {p : Stage} {R P Q : Scope p}, (∀ (i : Slot p), R i ↔ P i ∨ Q i) → ∀ (i : Slot p), P i → R i from (by
                         set_option backward.isDefEq.respectTransparency false in
                         let q7 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
                         have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q35 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Scope (q2 (q4.run i)))
                           (q6 : Rep q4.stage R q5) => have q32 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q8.run i)))) (q10 : Rep q8.stage P q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                           Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q11 :);
                           have q31 := (fun (q13 : Reidx q8.stage) (q14 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q8.run (q13.run i))))) (q15 : Rep q13.stage Q q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                           (fixed Stage) _ p _ (fun i => q2 (q4.run (q8.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
                           Scope ρ.2) q7 _ R _ (fun i => q5 (q8.run (q13.run i))) q16 (Rep.reidx (Rep.reidx q6 q8) q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q7 _ P _ (fun i => q9 (q13.run i)) q17
                           (Rep.reidx q10 q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q7 _ Q _ q14 q18 q15 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                           ∀ (i : Slot ρ.1.1.1.2), ρ.1.1.2 i ↔ ρ.1.2 i ∨ ρ.2 i) _ _ q19 :); have q30 := (fun (q21 : Reidx q13.stage) (q22 : ∀ (i : ShelfModel.Sample) (i_1 : Slot (q2 (q4.run (q8.run (q13.run (q21.run i)))))), q5 (q8.run
                           (q13.run (q21.run i))) i_1 ↔ q9 (q13.run (q21.run i)) i_1 ∨ q14 (q21.run i) i_1) => have q23 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q13) q21 :); have q24 := (Transfer.Prog.models_push _
                           (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q8.run (q13.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q7 _ P _
                           (fun i => q9 (q13.run (q21.run i))) q24 (Rep.reidx (Rep.reidx q10 q13) q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q7 _ R _ (fun i => q5 (q8.run (q13.run (q21.run i)))) q25 (Rep.reidx
                           (Rep.reidx (Rep.reidx q6 q8) q13) q21) :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.1.2), ρ.1.2 i → ρ.2 i) _ _ q26 :); have q29 := (Transfer.finish _ _ q27 (fun
                           (q28 : ShelfModel.Sample) => q0 (q22 q28)) :); (Transfer.doneBase q21.stage _ q29 :) :); (Transfer.dischargeProof _ _ _ h _ q20 q30 :) :); (Transfer.discharge _ _ _ _ _ q12 q31 :) :);
                           have q33 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q34 := (Transfer.Prog.rep_readType _
                           (fun ρ => Scope ρ.2) _ _ q33 :); (Transfer.discharge _ _ _ _ _ q34 q32 :) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                           have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q36 :); (Transfer.discharge _ _ _ _ _ q37 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q38 :)
                         exact Transfer.doneClose _ _ q40); clear p a P Q R view_sup h; intro p R P Q h); exact fun i g => (h i).mpr (.inl g)))
    (a.view_mono (by (suffices q0 : ∀ {p : Stage} {R P Q : Scope p}, (∀ (i : Slot p), R i ↔ P i ∨ Q i) → ∀ (i : Slot p), Q i → R i from (by
                         set_option backward.isDefEq.respectTransparency false in
                         let q7 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
                         have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q35 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Scope (q2 (q4.run i)))
                           (q6 : Rep q4.stage R q5) => have q32 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q8.run i)))) (q10 : Rep q8.stage P q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                           Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q11 :);
                           have q31 := (fun (q13 : Reidx q8.stage) (q14 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q8.run (q13.run i))))) (q15 : Rep q13.stage Q q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                           (fixed Stage) _ p _ (fun i => q2 (q4.run (q8.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
                           Scope ρ.2) q7 _ R _ (fun i => q5 (q8.run (q13.run i))) q16 (Rep.reidx (Rep.reidx q6 q8) q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q7 _ P _ (fun i => q9 (q13.run i)) q17
                           (Rep.reidx q10 q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q7 _ Q _ q14 q18 q15 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                           ∀ (i : Slot ρ.1.1.1.2), ρ.1.1.2 i ↔ ρ.1.2 i ∨ ρ.2 i) _ _ q19 :); have q30 := (fun (q21 : Reidx q13.stage) (q22 : ∀ (i : ShelfModel.Sample) (i_1 : Slot (q2 (q4.run (q8.run (q13.run (q21.run i)))))), q5 (q8.run
                           (q13.run (q21.run i))) i_1 ↔ q9 (q13.run (q21.run i)) i_1 ∨ q14 (q21.run i) i_1) => have q23 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q13) q21 :); have q24 := (Transfer.Prog.models_push _
                           (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q8.run (q13.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q7 _ Q _
                           (fun i => q14 (q21.run i)) q24 (Rep.reidx q15 q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q7 _ R _ (fun i => q5 (q8.run (q13.run (q21.run i)))) q25 (Rep.reidx (Rep.reidx
                           (Rep.reidx q6 q8) q13) q21) :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.1.2), ρ.1.2 i → ρ.2 i) _ _ q26 :); have q29 := (Transfer.finish _ _ q27 (fun (q28 : ShelfModel.Sample) => q0
                           (q22 q28)) :); (Transfer.doneBase q21.stage _ q29 :) :); (Transfer.dischargeProof _ _ _ h _ q20 q30 :) :); (Transfer.discharge _ _ _ _ _ q12 q31 :) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                           (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q33 :);
                           (Transfer.discharge _ _ _ _ _ q34 q32 :) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q37 := (Transfer.Prog.rep_readType _
                           (fun ρ => Scope ρ.2) _ _ q36 :); (Transfer.discharge _ _ _ _ _ q37 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q38 :)
                         exact Transfer.doneClose _ _ q40); clear p a P Q R view_sup h; intro p R P Q h); exact fun i g => (h i).mpr (.inr g))))
  let U : Window p := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) (fun ρ => Slot (delta% (delta% (delta% ρ.1).1).2) → Prop) (fun ρ i =>
    (delta% (delta% ρ.1).2) i ∧ ¬(delta% ρ.2) i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => Scope (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope
    (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ =>
    Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) Q) P) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                          (set_option backward.isDefEq.respectTransparency false in
                           let q7 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
                           have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q18 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Scope (q2 (q4.run i)))
                             (q6 : Rep q4.stage Q q5) => have q15 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q8.run i)))) (q10 : Rep q8.stage P q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                             Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q7 _ Q _
                             (fun i => q5 (q8.run i)) q11 (Rep.reidx q6 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q7 _ P _ q9 q12 q10 :); have q14 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.1.1.2 → Prop)
                             (fun ρ i => ρ.1.2 i ∧ ¬ρ.2 i) _ q7 _ q13 (@Transfer.Prog.rep_readType _ _ _ _ _ q11) :); (Transfer.doneBase q8.stage _ q14 :) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _
                             (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q16 :); (Transfer.discharge _ _ _ _ _ q17 q15 :) :);
                             have q19 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q19 :);
                             (Transfer.discharge _ _ _ _ _ q20 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q21 :)
                           exact Transfer.doneClose _ _ q23))
  have e : a.proj R = a.proj P + a.proj U := by
    apply a.proj_add <;> unfold U <;> (first
                                       | (suffices q0 : ∀ {p : Stage} {R P Q : Scope p}, (∀ (i : Slot p), R i ↔ P i ∨ Q i) → ∀ (i : Slot p), R i ↔ P i ∨ (fun i => Q i ∧ ¬P i) i from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             let q4 := fixed Stage
                                             let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p)
                                             have q49 := fun (q28 : ShelfModel.Stage) => have q47 := (fun (q29 : ShelfModel.Sample → Stage) (q30 : Rep q28 p q29) => have q44 := (fun (q31 : Reidx q28) (q32 : (i : ShelfModel.Sample) → Scope
                                               (q29 (q31.run i))) (q33 : Rep q31.stage Q q32) => have q41 := (fun (q34 : Reidx q31.stage) (q35 : (i : ShelfModel.Sample) → Scope (q29 (q31.run (q34.run i)))) (q36 : Rep q34.stage P q35) =>
                                               have q37 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q29 (q31.run (q34.run i))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q30 q31) q34) :);
                                               have q38 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q8 _ Q _ (fun i => q32 (q34.run i)) q37 (Rep.reidx q33 q34) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
                                               Scope ρ.1.2) q8 _ P _ q35 q38 q36 :); have q40 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∧ ¬ρ.2 i) _ q8 _ q39 (@Transfer.Prog.rep_readType _ _ _ _ _ q37) :);
                                               (Transfer.doneBase q34.stage _ q40 :) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q29 (q31.run i)) (@Transfer.Prog.models_empty q31.stage)
                                               (Rep.reidx q30 q31) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q42 :); (Transfer.discharge _ _ _ _ _ q43 q41 :) :); have q45 := (Transfer.Prog.models_push _
                                               (fun ρ => Stage) q4 _ p _ q29 (@Transfer.Prog.models_empty q28) q30 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q45 :); (Transfer.discharge _ _ _ _ _ q46 q44 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 Type Stage) q47 :)
                                             let q51 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Scope ρ.1.2) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q8
                                               (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) Q) P
                                             have q52 := Transfer.doneClose _ _ q49
                                             have q67 := fun (q1 : ShelfModel.Stage) => have q65 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q62 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Scope (q2
                                               (q5.run i))) (q7 : Rep q5.stage R q6) => have q59 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Scope (q2 (q5.run (q9.run i)))) (q11 : Rep q9.stage P q10) =>
                                               have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :);
                                               have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q12 :); have q58 := (fun (q14 : Reidx q9.stage) (q15 : (i : ShelfModel.Sample) → Scope (q2 (q5.run (q9.run (q14.run i)))))
                                               (q16 : Rep q14.stage Q q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q9.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx
                                               (Rep.reidx (Rep.reidx q3 q5) q9) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q8 _ R _ (fun i => q6 (q9.run (q14.run i))) q17 (Rep.reidx (Rep.reidx q7 q9) q14) :);
                                               have q19 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q8 _ P _ (fun i => q10 (q14.run i)) q18 (Rep.reidx q11 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                                               Scope ρ.1.1.2) q8 _ Q _ q15 q19 q16 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.1.1.2), ρ.1.1.2 i ↔ ρ.1.2 i ∨ ρ.2 i) _ _ q20 :); have q57 := (fun
                                               (q22 : Reidx q14.stage) (q23 : ∀ (i : ShelfModel.Sample) (i_1 : Slot (q2 (q5.run (q9.run (q14.run (q22.run i)))))), q6 (q9.run (q14.run (q22.run i))) i_1 ↔ q10 (q14.run (q22.run i)) i_1 ∨ q15
                                               (q22.run i) i_1) => have q24 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q14) q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run
                                               (q9.run (q14.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q8 _ R _ (fun i => q6 (q9.run (q14.run
                                               (q22.run i)))) q25 (Rep.reidx (Rep.reidx (Rep.reidx q7 q9) q14) q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q8 _ P _ (fun i => q10 (q14.run (q22.run i))) q26
                                               (Rep.reidx (Rep.reidx q11 q14) q22) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ (@Transfer.Prog.models_push _ _ _ q8 _ P _ _
                                               (@Transfer.Prog.models_push _ _ _ q8 _ Q _ _ q25 (@Rep.reidx _ q8 _ Q q15 q16 q22)) (Rep.reidx (Rep.reidx q11 q14) q22)) :); have q53 := (Transfer.Prog.models_push _ (fun ρ =>
                                               Scope ρ.1.1.2) q8 _ (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) × Scope ρ.1.2) (fun ρ => Slot ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∧ ¬ρ.2 i) q51 q8 q52) _ (fun i i_1 =>
                                               q15 (q22.run i) i_1 ∧ ¬q10 (q14.run (q22.run i)) i_1) q27 q50 :); have q54 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.1.1.2), ρ.1.1.2 i ↔ ρ.1.2 i ∨ ρ.2 i) _ _ q53 :);
                                               have q56 := (Transfer.finish _ _ q54 (fun (q55 : ShelfModel.Sample) => q0 (q23 q55)) :); (Transfer.doneBase q22.stage _ q56 :) :); (Transfer.dischargeProof _ _ _ h _ q21 q57 :) :);
                                               (Transfer.discharge _ _ _ _ _ q13 q58 :) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage)
                                               (Rep.reidx q3 q5) :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q60 :); (Transfer.discharge _ _ _ _ _ q61 q59 :) :); have q63 := (Transfer.Prog.models_push _ (fun ρ =>
                                               Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q63 :); (Transfer.discharge _ _ _ _ _ q64 q62 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q65 :)
                                             exact Transfer.doneClose _ _ q67); clear p a P Q R view_sup h U; intro p R P Q h)
                                       | (suffices q0 : ∀ {p : Stage} {R P Q : Scope p}, (∀ (i : Slot p), R i ↔ P i ∨ Q i) → ∀ (i : Slot p), P i → ¬(fun i => Q i ∧ ¬P i) i from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             let q4 := fixed Stage
                                             let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p)
                                             have q45 := fun (q24 : ShelfModel.Stage) => have q43 := (fun (q25 : ShelfModel.Sample → Stage) (q26 : Rep q24 p q25) => have q40 := (fun (q27 : Reidx q24) (q28 : (i : ShelfModel.Sample) → Scope
                                               (q25 (q27.run i))) (q29 : Rep q27.stage Q q28) => have q37 := (fun (q30 : Reidx q27.stage) (q31 : (i : ShelfModel.Sample) → Scope (q25 (q27.run (q30.run i)))) (q32 : Rep q30.stage P q31) =>
                                               have q33 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q25 (q27.run (q30.run i))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx q26 q27) q30) :);
                                               have q34 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q8 _ Q _ (fun i => q28 (q30.run i)) q33 (Rep.reidx q29 q30) :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
                                               Scope ρ.1.2) q8 _ P _ q31 q34 q32 :); have q36 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∧ ¬ρ.2 i) _ q8 _ q35 (@Transfer.Prog.rep_readType _ _ _ _ _ q33) :);
                                               (Transfer.doneBase q30.stage _ q36 :) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q25 (q27.run i)) (@Transfer.Prog.models_empty q27.stage)
                                               (Rep.reidx q26 q27) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q38 :); (Transfer.discharge _ _ _ _ _ q39 q37 :) :); have q41 := (Transfer.Prog.models_push _
                                               (fun ρ => Stage) q4 _ p _ q25 (@Transfer.Prog.models_empty q24) q26 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q41 :); (Transfer.discharge _ _ _ _ _ q42 q40 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 Type Stage) q43 :)
                                             let q52 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Scope ρ.1.2) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q8
                                               (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) Q) P
                                             have q53 := Transfer.doneClose _ _ q45
                                             have q68 := fun (q1 : ShelfModel.Stage) => have q66 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q63 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Scope (q2
                                               (q5.run i))) (q7 : Rep q5.stage R q6) => have q60 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Scope (q2 (q5.run (q9.run i)))) (q11 : Rep q9.stage P q10) =>
                                               have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :);
                                               have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q12 :); have q59 := (fun (q14 : Reidx q9.stage) (q15 : (i : ShelfModel.Sample) → Scope (q2 (q5.run (q9.run (q14.run i)))))
                                               (q16 : Rep q14.stage Q q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q9.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx
                                               (Rep.reidx (Rep.reidx q3 q5) q9) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q8 _ R _ (fun i => q6 (q9.run (q14.run i))) q17 (Rep.reidx (Rep.reidx q7 q9) q14) :);
                                               have q19 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q8 _ P _ (fun i => q10 (q14.run i)) q18 (Rep.reidx q11 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                                               Scope ρ.1.1.2) q8 _ Q _ q15 q19 q16 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.1.1.2), ρ.1.1.2 i ↔ ρ.1.2 i ∨ ρ.2 i) _ _ q20 :); have q58 := (fun
                                               (q22 : Reidx q14.stage) (q23 : ∀ (i : ShelfModel.Sample) (i_1 : Slot (q2 (q5.run (q9.run (q14.run (q22.run i)))))), q6 (q9.run (q14.run (q22.run i))) i_1 ↔ q10 (q14.run (q22.run i)) i_1 ∨ q15
                                               (q22.run i) i_1) => have q46 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q14) q22 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run
                                               (q9.run (q14.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q8 _ Q _ (fun i => q15 (q22.run i)) q47
                                               (Rep.reidx q16 q22) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q8 _ P _ (fun i => q10 (q14.run (q22.run i))) q48 (Rep.reidx (Rep.reidx q11 q14) q22) :);
                                               have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q8 _ P _ (fun i => q10 (q14.run
                                               (q22.run i))) q47 (Rep.reidx (Rep.reidx q11 q14) q22) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q8 _ (Transfer.Prog.read
                                               ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) × Scope ρ.1.2) (fun ρ => Slot ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∧ ¬ρ.2 i) q52 q8 q53) _ (fun i i_1 => q15 (q22.run i) i_1 ∧ ¬q10 (q14.run
                                               (q22.run i)) i_1) q51 q50 :); have q55 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.1.2), ρ.1.2 i → ¬ρ.2 i) _ _ q54 :); have q57 := (Transfer.finish _ _ q55 (fun
                                               (q56 : ShelfModel.Sample) => q0 (q23 q56)) :); (Transfer.doneBase q22.stage _ q57 :) :); (Transfer.dischargeProof _ _ _ h _ q21 q58 :) :); (Transfer.discharge _ _ _ _ _ q13 q59 :) :);
                                               have q61 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
                                               have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q61 :); (Transfer.discharge _ _ _ _ _ q62 q60 :) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2
                                               (@Transfer.Prog.models_empty q1) q3 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q64 :); (Transfer.discharge _ _ _ _ _ q65 q63 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q66 :)
                                             exact Transfer.doneClose _ _ q68); clear p a P Q R view_sup h U; intro p R P Q h))
    · intro i; rw [h]; tauto
    · tauto
  have l : a.view U ≤ a.view Q := a.view_mono (by unfold U; (suffices q0 : ∀ {p : Stage} {Q P : Scope p} (i : Slot p), (fun i => Q i ∧ ¬P i) i → Q i from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                let q4 := fixed Stage
                                                                let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p)
                                                                have q34 := fun (q13 : ShelfModel.Stage) => have q32 := (fun (q14 : ShelfModel.Sample → Stage) (q15 : Rep q13 p q14) => have q29 := (fun (q16 : Reidx q13)
                                                                  (q17 : (i : ShelfModel.Sample) → Scope (q14 (q16.run i))) (q18 : Rep q16.stage Q q17) => have q26 := (fun (q19 : Reidx q16.stage) (q20 : (i : ShelfModel.Sample) → Scope (q14
                                                                  (q16.run (q19.run i)))) (q21 : Rep q19.stage P q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q14 (q16.run (q19.run i)))
                                                                  (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q15 q16) q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q8 _ Q _ (fun i => q17
                                                                  (q19.run i)) q22 (Rep.reidx q18 q19) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q8 _ P _ q20 q23 q21 :); have q25 := (Transfer.Prog.fits _ (fun ρ =>
                                                                  Slot ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∧ ¬ρ.2 i) _ q8 _ q24 (@Transfer.Prog.rep_readType _ _ _ _ _ q22) :); (Transfer.doneBase q19.stage _ q25 :) :);
                                                                  have q27 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q14 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q15 q16) :);
                                                                  have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q27 :); (Transfer.discharge _ _ _ _ _ q28 q26 :) :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Stage) q4 _ p _ q14 (@Transfer.Prog.models_empty q13) q15 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q30 :);
                                                                  (Transfer.discharge _ _ _ _ _ q31 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type Stage) q32 :)
                                                                let q38 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Scope ρ.1.2) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q8
                                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) Q) P
                                                                have q39 := Transfer.doneClose _ _ q34
                                                                have q55 := fun (q1 : ShelfModel.Stage) => have q53 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q50 := (fun (q5 : Reidx q1)
                                                                  (q6 : (i : ShelfModel.Sample) → Scope (q2 (q5.run i))) (q7 : Rep q5.stage Q q6) => have q47 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Scope (q2 (q5.run
                                                                  (q9.run i)))) (q11 : Rep q9.stage P q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q9.run i)))
                                                                  (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q8 _ Q _ (fun i => q6
                                                                  (q9.run i)) q12 (Rep.reidx q7 q9) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q8 _ P _ q10 q35 q11 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                  (Transfer.doneClose _ _ q34) _ q36 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q8 _ (Transfer.Prog.read
                                                                  ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) × Scope ρ.1.2) (fun ρ => Slot ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∧ ¬ρ.2 i) q38 q8 q39) _ (fun i i_1 => q6
                                                                  (q9.run i) i_1 ∧ ¬q10 i i_1) q12 q37 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q8 _ Q _ (fun i => q6 (q9.run i)) q40 (Rep.reidx q7 q9) :);
                                                                  have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.1.2), ρ.1.2 i → ρ.2 i) _ _ q41 :); have q45 := (fun (q43 : ShelfModel.Sample) => @q0 (q2 (q5.run
                                                                  (q9.run q43))) (q6 (q9.run q43)) (q10 q43) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q42 q45) :) :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Stage) q4 _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                  Scope ρ.2) _ _ q48 :); (Transfer.discharge _ _ _ _ _ q49 q47 :) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2
                                                                  (@Transfer.Prog.models_empty q1) q3 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q51 :); (Transfer.discharge _ _ _ _ _ q52 q50 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q53 :)
                                                                exact Transfer.doneClose _ _ q55); clear p a P Q R view_sup h U e; intro p Q P); exact fun _ => And.left)
  rw [Sub.le_iff]
  intro x hx
  rw [←a.mem_view.mp hx,e,Hom.add_apply,Sub.mem_sup]
  exact ⟨_,a.proj_mem P x,_,Sub.le_iff.mp l (a.proj_mem U x),rfl⟩

set_option maxHeartbeats 4000000 in
theorem view_disj (h : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) (fun ρ => ∀ (i : Slot
  (delta% (delta% (delta% ρ.1).1).2)), (delta% (delta% ρ.1).2) i → ¬(delta% ρ.2) i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => Scope (delta% (delta% ρ.1).2)) (Transfer.Prog.readType
  ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2))
  (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p) P) Q))) : a.view P ⊓ a.view Q = ⊥ := by
  rw [← a.view_inf (R := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) (fun ρ => Slot (delta% (delta% (delta% ρ.1).1).2) → Prop) (fun ρ i =>
    (delta% (delta% ρ.1).2) i ∧ (delta% ρ.2) i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => Scope (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope
    (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ =>
    Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) P) Q) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                             (set_option backward.isDefEq.respectTransparency false in
                              let q7 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
                              have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q18 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Scope (q2 (q4.run i)))
                                (q6 : Rep q4.stage P q5) => have q15 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q8.run i)))) (q10 : Rep q8.stage Q q9) => have q11 := (Transfer.Prog.models_push _
                                (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                Scope ρ.2) q7 _ P _ (fun i => q5 (q8.run i)) q11 (Rep.reidx q6 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q7 _ Q _ q9 q12 q10 :); have q14 := (Transfer.Prog.fits _ (fun ρ =>
                                Slot ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∧ ρ.2 i) _ q7 _ q13 (@Transfer.Prog.rep_readType _ _ _ _ _ q11) :); (Transfer.doneBase q8.stage _ q14 :) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q16 :);
                                (Transfer.discharge _ _ _ _ _ q17 q15 :) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q20 := (Transfer.Prog.rep_readType _
                                (fun ρ => Scope ρ.2) _ _ q19 :); (Transfer.discharge _ _ _ _ _ q20 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q21 :)
                              exact Transfer.doneClose _ _ q23))) (by (suffices q0 : ∀ {p : Stage} {P Q : Scope p} (i : Slot p), (fun i => P i ∧ Q i) i ↔ P i ∧ Q i from (by
                                                                          set_option backward.isDefEq.respectTransparency false in
                                                                          let q4 := fixed Stage
                                                                          let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p)
                                                                          have q34 := fun (q13 : ShelfModel.Stage) => have q32 := (fun (q14 : ShelfModel.Sample → Stage) (q15 : Rep q13 p q14) => have q29 := (fun (q16 : Reidx q13)
                                                                            (q17 : (i : ShelfModel.Sample) → Scope (q14 (q16.run i))) (q18 : Rep q16.stage P q17) => have q26 := (fun (q19 : Reidx q16.stage)
                                                                            (q20 : (i : ShelfModel.Sample) → Scope (q14 (q16.run (q19.run i)))) (q21 : Rep q19.stage Q q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                            Stage) q4 _ p _ (fun i => q14 (q16.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q15 q16) q19) :);
                                                                            have q23 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q8 _ P _ (fun i => q17 (q19.run i)) q22 (Rep.reidx q18 q19) :);
                                                                            have q24 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q8 _ Q _ q20 q23 q21 :); have q25 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.1.1.2 → Prop)
                                                                            (fun ρ i => ρ.1.2 i ∧ ρ.2 i) _ q8 _ q24 (@Transfer.Prog.rep_readType _ _ _ _ _ q22) :); (Transfer.doneBase q19.stage _ q25 :) :);
                                                                            have q27 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q14 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q15 q16) :);
                                                                            have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q27 :); (Transfer.discharge _ _ _ _ _ q28 q26 :) :); have q30 := (Transfer.Prog.models_push _
                                                                            (fun ρ => Stage) q4 _ p _ q14 (@Transfer.Prog.models_empty q13) q15 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q30 :);
                                                                            (Transfer.discharge _ _ _ _ _ q31 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type Stage) q32 :)
                                                                          let q38 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Scope ρ.1.2) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ =>
                                                                            Scope ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) P) Q
                                                                          have q39 := Transfer.doneClose _ _ q34
                                                                          have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q51 := (fun (q5 : Reidx q1)
                                                                            (q6 : (i : ShelfModel.Sample) → Scope (q2 (q5.run i))) (q7 : Rep q5.stage P q6) => have q48 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Scope (q2
                                                                            (q5.run (q9.run i)))) (q11 : Rep q9.stage Q q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q9.run i)))
                                                                            (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q8 _ P _ (fun i => q6
                                                                            (q9.run i)) q12 (Rep.reidx q7 q9) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q8 _ Q _ q10 q35 q11 :);
                                                                            have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q34) _ q36 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q8 _
                                                                            (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) × Scope ρ.1.2) (fun ρ => Slot ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∧ ρ.2 i) q38 q8 q39) _
                                                                            (fun i i_1 => q6 (q9.run i) i_1 ∧ q10 i i_1) q12 q37 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q8 _ P _ (fun i => q6 (q9.run i)) q40
                                                                            (Rep.reidx q7 q9) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q8 _ Q _ q10 q41 q11 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                            ∀ (i : Slot ρ.1.1.1.2), ρ.1.1.2 i ↔ ρ.1.2 i ∧ ρ.2 i) _ _ q42 :); have q46 := (fun (q44 : ShelfModel.Sample) => @q0 (q2 (q5.run (q9.run q44))) (q6 (q9.run q44))
                                                                            (q10 q44) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q43 q46) :) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2
                                                                            (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q49 :);
                                                                            (Transfer.discharge _ _ _ _ _ q50 q48 :) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                            have q53 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q52 :); (Transfer.discharge _ _ _ _ _ q53 q51 :) :);
                                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q54 :)
                                                                          exact Transfer.doneClose _ _ q56); clear p a P Q view_disj h; intro p P Q); simp)]
  exact a.view_bot (by (suffices q0 : ∀ {p : Stage} {P Q : Scope p}, (∀ (i : Slot p), P i → ¬Q i) → ∀ (i : Slot p), ¬(fun i => P i ∧ Q i) i from (by
                           set_option backward.isDefEq.respectTransparency false in
                           let q4 := fixed Stage
                           let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p)
                           have q40 := fun (q19 : ShelfModel.Stage) => have q38 := (fun (q20 : ShelfModel.Sample → Stage) (q21 : Rep q19 p q20) => have q35 := (fun (q22 : Reidx q19) (q23 : (i : ShelfModel.Sample) → Scope (q20 (q22.run i)))
                             (q24 : Rep q22.stage P q23) => have q32 := (fun (q25 : Reidx q22.stage) (q26 : (i : ShelfModel.Sample) → Scope (q20 (q22.run (q25.run i)))) (q27 : Rep q25.stage Q q26) => have q28 := (Transfer.Prog.models_push _
                             (fun ρ => Stage) q4 _ p _ (fun i => q20 (q22.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q21 q22) q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                             Scope ρ.2) q8 _ P _ (fun i => q23 (q25.run i)) q28 (Rep.reidx q24 q25) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q8 _ Q _ q26 q29 q27 :); have q31 := (Transfer.Prog.fits _ (fun ρ =>
                             Slot ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∧ ρ.2 i) _ q8 _ q30 (@Transfer.Prog.rep_readType _ _ _ _ _ q28) :); (Transfer.doneBase q25.stage _ q31 :) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
                             Stage) q4 _ p _ (fun i => q20 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q21 q22) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q33 :);
                             (Transfer.discharge _ _ _ _ _ q34 q32 :) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q20 (@Transfer.Prog.models_empty q19) q21 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ =>
                             Scope ρ.2) _ _ q36 :); (Transfer.discharge _ _ _ _ _ q37 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type Stage) q38 :)
                           let q42 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Scope ρ.1.2) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                             Stage) q4 Transfer.Prog.empty p) P) Q
                           have q43 := Transfer.doneClose _ _ q40
                           have q57 := fun (q1 : ShelfModel.Stage) => have q55 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q52 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Scope (q2 (q5.run i)))
                             (q7 : Rep q5.stage P q6) => have q49 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Scope (q2 (q5.run (q9.run i)))) (q11 : Rep q9.stage Q q10) => have q12 := (Transfer.Prog.models_push _
                             (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q8 _ P _
                             (fun i => q6 (q9.run i)) q12 (Rep.reidx q7 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q8 _ Q _ q10 q13 q11 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                             ∀ (i : Slot ρ.1.1.2), ρ.1.2 i → ¬ρ.2 i) _ _ q14 :); have q48 := (fun (q16 : Reidx q9.stage) (q17 : ∀ (i : ShelfModel.Sample) (i_1 : Slot (q2 (q5.run (q9.run (q16.run i))))), q6 (q9.run (q16.run i)) i_1 → ¬q10
                             (q16.run i) i_1) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q9.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx
                             (Rep.reidx q3 q5) q9) q16) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q40) _ (@Transfer.Prog.models_push _ _ _ q8 _ Q _ _ (@Transfer.Prog.models_push _ _ _ q8 _ P _ _ q18
                             (@Rep.reidx _ q8 _ P _ (Rep.reidx q7 q9) q16)) (@Rep.reidx _ q8 _ Q q10 q11 q16)) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q8 _ (Transfer.Prog.read
                             ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) × Scope ρ.1.2) (fun ρ => Slot ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∧ ρ.2 i) q42 q8 q43) _ (fun i i_1 => q6 (q9.run (q16.run i)) i_1 ∧ q10
                             (q16.run i) i_1) q18 q41 :); have q45 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.2), ¬ρ.2 i) _ _ q44 :); have q47 := (Transfer.finish _ _ q45 (fun (q46 : ShelfModel.Sample) => q0 (q17 q46)) :);
                             (Transfer.doneBase q16.stage _ q47 :) :); (Transfer.dischargeProof _ _ _ h _ q15 q48 :) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run i))
                             (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q50 :); (Transfer.discharge _ _ _ _ _ q51 q49 :) :);
                             have q53 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q53 :);
                             (Transfer.discharge _ _ _ _ _ q54 q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q55 :)
                           exact Transfer.doneClose _ _ q57); clear p a P Q view_disj h; intro p P Q h); tauto)

theorem dim_add (h : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) × Scope (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => ∀ (i : Slot
  (delta% (delta% (delta% (delta% ρ.1).1).1).2)), (delta% (delta% (delta% ρ.1).1).2) i ↔ (delta% (delta% ρ.1).2) i ∨ (delta% ρ.2) i) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) × Scope
  (delta% (delta% ρ.1).2)) (fun ρ => Scope (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => Scope (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope
  (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) R) P) Q))) (
                                               d : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) (fun ρ => ∀ (i : Slot
                                                 (delta% (delta% (delta% ρ.1).1).2)), (delta% (delta% ρ.1).2) i → ¬(delta% ρ.2) i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => Scope
                                                 (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p))
                                                 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2))
                                                 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) P) Q))) :
    (a.view R).dim = (a.view P).dim + (a.view Q).dim := by
  rw [a.view_sup h, ← Sub.dim_inf_add_sup, a.view_disj d, Sub.dim_bot, zero_add]

theorem view_not (h : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) (fun ρ => ∀ (i : Slot (delta% (delta% (delta% ρ.1).1).2)), (delta% (delta% ρ.1).2) i ↔ ¬(delta% ρ.2) i)
  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => Scope (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) Q) P))) : a.view Q = (a.proj P).ker := by
  have e : a.proj P + a.proj Q = Hom.id V := by
    rw [← a.proj_add (R:=Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Slot (delta% ρ.2) → Prop) (fun ρ x => True) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (Transfer.Prog.readType
      ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                             (set_option backward.isDefEq.respectTransparency false in
                              have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.2 → Prop) (fun ρ x => True) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2)
                                (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q4 (@Transfer.Prog.rep_readType q1 _ _ _ _ q4) :); (Transfer.doneBase q1 _ q5 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                              exact Transfer.doneClose _ _ q8)))
      (by (suffices q0 : ∀ {p : Stage} {Q P : Scope p}, (∀ (i : Slot p), Q i ↔ ¬P i) → ∀ (i : Slot p), (fun x => True) i ↔ P i ∨ Q i from (by
              set_option backward.isDefEq.respectTransparency false in
              let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
              let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7
              have q29 := fun (q21 : ShelfModel.Stage) => have q27 := (fun (q22 : ShelfModel.Sample → Stage) (q23 : Rep q21 p q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q22
                (@Transfer.Prog.models_empty q21) q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.2 → Prop) (fun ρ x => True) _ q8 _ q24 q25 :);
                (Transfer.doneBase q21 _ q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 Type Stage) q27 :)
              have q31 := Transfer.doneClose _ _ q29
              have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q40 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Scope (q2 (q4.run i)))
                (q6 : Rep q4.stage Q q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q9 :); have q39 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage P q12) =>
                have q14 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :);
                have q15 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q8 _ Q _ (fun i => q5 (q11.run i)) q14 (Rep.reidx q6 q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q8 _ P _ q12 q15 q13 :);
                have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.1.2), ρ.1.2 i ↔ ¬ρ.2 i) _ _ q16 :); have q38 := (fun (q18 : Reidx q11.stage) (q19 : ∀ (i : ShelfModel.Sample) (i_1 : Slot (q2 (q4.run (q11.run
                (q18.run i))))), q5 (q11.run (q18.run i)) i_1 ↔ ¬q12 (q18.run i) i_1) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q18.run i))))
                (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q18) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q29) _ q20 :); have q32 := (Transfer.Prog.models_push _
                (fun ρ => Scope ρ.2) q8 _ (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Slot ρ.2 → Prop) (fun ρ x => True) q7 q8 q31) _ (fun i x => True) q20 q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
                Scope ρ.1.2) q8 _ P _ (fun i => q12 (q18.run i)) q32 (Rep.reidx q13 q18) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q8 _ Q _ (fun i => q5 (q11.run (q18.run i))) q33 (Rep.reidx
                (Rep.reidx q6 q11) q18) :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.1.1.2), ρ.1.1.2 i ↔ ρ.1.2 i ∨ ρ.2 i) _ _ q34 :); have q37 := (Transfer.finish _ _ q35 (fun (q36 : ShelfModel.Sample) => q0
                (q19 q36)) :); (Transfer.doneBase q18.stage _ q37 :) :); (Transfer.dischargeProof _ _ _ h _ q17 q38 :) :); (Transfer.discharge _ _ _ _ _ q10 q39 :) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q41 :); (Transfer.discharge _ _ _ _ _ q42 q40 :) :);
                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q43 :)
              exact Transfer.doneClose _ _ q45); clear p a P Q view_not h; intro p Q P h); intro i; rw [h]; tauto)
      (by (suffices q0 : ∀ {p : Stage} {Q P : Scope p}, (∀ (i : Slot p), Q i ↔ ¬P i) → ∀ (i : Slot p), P i → ¬Q i from (by
              set_option backward.isDefEq.respectTransparency false in
              let q7 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
              have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q27 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Scope (q2 (q4.run i)))
                (q6 : Rep q4.stage Q q5) => have q24 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q8.run i)))) (q10 : Rep q8.stage P q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                (fixed Stage) _ p _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q7 _ Q _ (fun i => q5
                (q8.run i)) q11 (Rep.reidx q6 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q7 _ P _ q9 q12 q10 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                ∀ (i : Slot ρ.1.1.2), ρ.1.2 i ↔ ¬ρ.2 i) _ _ q13 :); have q23 := (fun (q15 : Reidx q8.stage) (q16 : ∀ (i : ShelfModel.Sample) (i_1 : Slot (q2 (q4.run (q8.run (q15.run i))))), q5 (q8.run (q15.run i)) i_1 ↔ ¬q9
                (q15.run i) i_1) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q8.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx
                (Rep.reidx q3 q4) q8) q15) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q7 _ P _ (fun i => q9 (q15.run i)) q17 (Rep.reidx q10 q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                Scope ρ.1.2) q7 _ Q _ (fun i => q5 (q8.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q6 q8) q15) :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.1.2), ρ.1.2 i → ¬ρ.2 i) _ _ q19 :);
                have q22 := (Transfer.finish _ _ q20 (fun (q21 : ShelfModel.Sample) => q0 (q16 q21)) :); (Transfer.doneBase q15.stage _ q22 :) :); (Transfer.dischargeProof _ _ _ h _ q14 q23 :) :); have q25 := (Transfer.Prog.models_push _
                (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q25 :);
                (Transfer.discharge _ _ _ _ _ q26 q24 :) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ =>
                Scope ρ.2) _ _ q28 :); (Transfer.discharge _ _ _ _ _ q29 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q30 :)
              exact Transfer.doneClose _ _ q32); clear p a P Q view_not h; intro p Q P h); intro i; rw [h]; tauto)]
    exact a.proj_top (by (suffices q0 : ∀ {p : Stage} (i : Slot p), (fun x => True) i from (by
                             set_option backward.isDefEq.respectTransparency false in
                             let q9 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                             let q10 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q9
                             have q14 := fun (q5 : ShelfModel.Stage) => have q12 := (fun (q6 : ShelfModel.Sample → Stage) (q7 : Rep q5 p q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q6
                               (@Transfer.Prog.models_empty q5) q7 :); have q11 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.2 → Prop) (fun ρ x => True) _ q10 _ q8 (@Transfer.Prog.rep_readType q5 _ _ _ _ q8) :);
                               (Transfer.doneBase q5 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Stage) q12 :)
                             have q16 := Transfer.doneClose _ _ q14
                             have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                               (@Transfer.Prog.models_empty q1) q3 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q14) _ q4 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q10 _
                               (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Slot ρ.2 → Prop) (fun ρ x => True) q9 q10 q16) _ (fun i x => True) q4 q15 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                               ∀ (i : Slot ρ.1.2), ρ.2 i) _ _ q17 :); have q20 := (Transfer.finish _ _ q18 (fun (q19 : ShelfModel.Sample) => @q0 (q2 q19)) :); (Transfer.doneBase q1 _ q20 :) :);
                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q21 :)
                             exact Transfer.doneClose _ _ q23); clear p a P Q view_not h; intro p); simp)
  ext x
  have g : a.proj P x + a.proj Q x = x := by simpa using Hom.congr e x
  rw [a.mem_view,Hom.mem_ker]
  exact ⟨fun k => add_eq_right.mp (by simpa only [k] using g),fun k => by simpa [k] using g⟩

theorem mem_not (h : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) (fun ρ => ∀ (i : Slot (delta% (delta% (delta% ρ.1).1).2)), (delta% (delta% ρ.1).2) i ↔ ¬(delta% ρ.2) i)
  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => Scope (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) Q) P))) : x ∈ₕ a.view Q ↔ a.proj P x = 0 := by
  rw [a.view_not h,Hom.mem_ker]

end Console
end OAI.NumberTheory.EllipticRank.Geo
