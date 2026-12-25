-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Geo.Wiring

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

/-- Partial permutation matrix acting in HX. -/
def liftS (S : Ferries p) := a.chip (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Switch (delta% ρ.2)) (fun ρ => ChipScalar (delta% (delta% ρ.1).2)) (fun ρ => Switch.op (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage)
  (fun ρ => Switch (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  Stage) (fixed Stage) Transfer.Prog.empty p) S) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                                        (set_option backward.isDefEq.respectTransparency false in
                                         have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Switch (q2
                                           (q4.run i))) (q6 : Rep q4.stage S q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                           (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Switch ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                           Stage) (fixed Stage) Transfer.Prog.empty p)) _ S _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q7 :); have q10 := (@Transfer.Prog.fits q4.stage
                                           ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => Switch.op ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) (Transfer.Prog.readType
                                           ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                                           (fixed Stage) Transfer.Prog.empty p) S) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                                           (fixed Stage) Transfer.Prog.empty p)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 q9 :); (Transfer.doneBase q4.stage _ q10 :) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                           (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Switch ρ.2) _ _ q12 :); (Transfer.discharge _ _ _ _ _ q13 q11 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q14 :)
                                         exact Transfer.doneClose _ _ q16)))
def backS (S : Ferries p) := a.chip (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Switch (delta% ρ.2)) (fun ρ => ChipScalar (delta% (delta% ρ.1).2)) (fun ρ => Switch.op (Switch.rev (delta% ρ.2))) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Stage) (fun ρ => Switch (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) S) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p)) (by
                                        (set_option backward.isDefEq.respectTransparency false in
                                         have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Switch (q2
                                           (q4.run i))) (q6 : Rep q4.stage S q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                           (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Switch ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                           Stage) (fixed Stage) Transfer.Prog.empty p)) _ S _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q7 :); have q10 := (@Transfer.Prog.fits q4.stage
                                           ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => Switch.op (Switch.rev ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2)
                                           (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                           Stage) (fixed Stage) Transfer.Prog.empty p) S) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                                           (fixed Stage) Transfer.Prog.empty p)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 q9 :); (Transfer.doneBase q4.stage _ q10 :) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                           (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Switch ρ.2) _ _ q12 :); (Transfer.discharge _ _ _ _ _ q13 q11 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q14 :)
                                         exact Transfer.doneClose _ _ q16)))

theorem legal_liftS : Legal a.liftS := by unfold liftS; exact fun I => plot_fun fun J r x a_1 => Plot.app (legal_chip a J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ =>
  Switch.op ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) J) ‹Plot x›))
theorem legal_backS : Legal a.backS := by unfold backS; exact fun I => plot_fun fun J r x a_1 => Plot.app (legal_chip a J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => Switch.op
  (Switch.rev ρ.2)) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) J) ‹Plot x›))

variable (S : Ferries p) {P Q : Window p}

theorem lift_range (h : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Switch (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) (fun ρ => ∀ (i : Slot (delta% (delta% (delta% ρ.1).1).2)), Switch.dst
  (delta% (delta% ρ.1).2) i → (delta% ρ.2) i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Switch (delta% ρ.2)) (fun ρ => Scope (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Switch (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch
  (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) S) Q))) : (a.liftS S).range ≤ a.view Q := by
  rw [←Hom.image_top,←a.view_top (P:=Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Slot (delta% ρ.2) → Prop) (fun ρ x => True) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
    (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.2 → Prop) (fun ρ x => True) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2)
                                            (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q4 (@Transfer.Prog.rep_readType q1 _ _ _ _ q4) :); (Transfer.doneBase q1 _ q5 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                          exact Transfer.doneClose _ _ q8))) (by (suffices q0 : ∀ {p : Stage} (i : Slot p), (fun x => True) i from (by
                                                                                     set_option backward.isDefEq.respectTransparency false in
                                                                                     let q9 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                                                                                     let q10 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q9
                                                                                     have q14 := fun (q5 : ShelfModel.Stage) => have q12 := (fun (q6 : ShelfModel.Sample → Stage) (q7 : Rep q5 p q6) => have q8 := (Transfer.Prog.models_push _
                                                                                       (fun ρ => Stage) (fixed Stage) _ p _ q6 (@Transfer.Prog.models_empty q5) q7 :); have q11 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.2 → Prop) (fun ρ x =>
                                                                                       True) _ q10 _ q8 (@Transfer.Prog.rep_readType q5 _ _ _ _ q8) :); (Transfer.doneBase q5 _ q11 :) :);
                                                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Stage) q12 :)
                                                                                     have q16 := Transfer.doneClose _ _ q14
                                                                                     have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _
                                                                                       (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                       (Transfer.doneClose _ _ q14) _ q4 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q10 _ (Transfer.Prog.read ((_ : PUnit.{1}) × Stage)
                                                                                       (fun ρ => Slot ρ.2 → Prop) (fun ρ x => True) q9 q10 q16) _ (fun i x => True) q4 q15 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                                       ∀ (i : Slot ρ.1.2), ρ.2 i) _ _ q17 :); have q20 := (Transfer.finish _ _ q18 (fun (q19 : ShelfModel.Sample) => @q0 (q2 q19)) :);
                                                                                       (Transfer.doneBase q1 _ q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q21 :)
                                                                                     exact Transfer.doneClose _ _ q23); clear p a S Q lift_range h; intro p); simp)]
  apply a.chip_sends
  (suffices q0 : ∀ {p : Stage} (S : Switch p) {Q : Scope p}, (∀ (i : Slot p), Switch.dst S i → Q i) → Scalar (Stage.stock p) (Switch.op S) ∧ ∀ (j i : (Stage.stock p).slot), Switch.op S j i ≠ OfNat.ofNat (nat_lit 0) → (fun (x : Slot p) =>
     True) i → Q j from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Stage
      let q8 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p
      let q9 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) q8
      let q15 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q8
      let q34 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8
      let q35 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) q9 q8 S
      have q40 := fun (q23 : ShelfModel.Stage) => have q38 := (fun (q24 : ShelfModel.Sample → Stage) (q25 : Rep q23 p q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q24 (@Transfer.Prog.models_empty q23) q25 :);
        have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Switch ρ.2) _ _ q26 :); have q37 := (fun (q28 : Reidx q23) (q29 : (i : ShelfModel.Sample) → Switch (q24 (q28.run i))) (q30 : Rep q28.stage S q29) =>
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q24 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q25 q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
        Switch ρ.2) q9 _ S _ q29 q31 q30 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q31 :); have q36 := (@Transfer.Prog.fits q28.stage ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => ChipScalar ρ.1.2)
        (fun ρ => Switch.op ρ.2) q35 q34 (fun i => ⟨⟨PUnit.unit, q24 (q28.run i)⟩, q29 i⟩) q32 q33 :); (Transfer.doneBase q28.stage _ q36 :) :); (Transfer.discharge _ _ _ _ _ q27 q37 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 Type Stage) q38 :)
      have q42 := Transfer.doneClose _ _ q40
      have q52 := fun (q44 : ShelfModel.Stage) => have q50 := (fun (q45 : ShelfModel.Sample → Stage) (q46 : Rep q44 p q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q45 (@Transfer.Prog.models_empty q44) q46 :);
        have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.2 → Prop) (fun ρ x => True) _ q15 _ q47 q48 :); (Transfer.doneBase q44 _ q49 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 Type Stage) q50 :)
      have q54 := Transfer.doneClose _ _ q52
      have q67 := fun (q1 : ShelfModel.Stage) => have q65 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q62 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Switch (q2 (q5.run i))) (q7 : Rep q5.stage S q6) =>
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q10 :);
        have q61 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → Scope (q2 (q5.run (q12.run i)))) (q14 : Rep q12.stage Q q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run
        (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Switch ρ.2) q9 _ S _ (fun i => q6 (q12.run i)) q16 (Rep.reidx q7 q12) :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q15 _ Q _ q13 q17 q14 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.1.2), Switch.dst ρ.1.2 i → ρ.2 i) _ _ q18 :); have q60 := (fun
        (q20 : Reidx q12.stage) (q21 : ∀ (i : ShelfModel.Sample) (i_1 : Slot (q2 (q5.run (q12.run (q20.run i))))), Switch.dst (q6 (q12.run (q20.run i))) i_1 → q13 (q20.run i) i_1) => have q22 := (Transfer.Prog.models_push _ (fun ρ =>
        Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q20) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q40) _
        (@Transfer.Prog.models_push _ _ _ q9 q8 S _ _ q22 (@Rep.reidx _ q9 _ S _ (Rep.reidx q7 q12) q20)) :); have q43 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q34 q8 (Transfer.Prog.read
        ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => Switch.op ρ.2) q35 q34 q42) (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q20.run i)))⟩) (fun i => Switch.op (q6 (q12.run (q20.run i)))) q22 q41 :);
        have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q52) _ q22 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q15 _ (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Slot ρ.2 → Prop)
        (fun ρ x => True) q8 q15 q54) _ (fun i x => True) q43 q53 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q15 _ Q _ (fun i => q13 (q20.run i)) q55 (Rep.reidx q14 q20) :);
        have q57 := (Transfer.Prog.tr_readProp _ (fun ρ => Scalar (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ ∀ (j i : (Stage.stock ρ.1.1.1.2).slot), ρ.1.1.2 j i ≠ 0 → ρ.1.2 i → ρ.2 j) _ _ q56 :); have q59 := (Transfer.finish _ _ q57 (fun
        (q58 : ShelfModel.Sample) => q0 _ (q21 q58)) :); (Transfer.doneBase q20.stage _ q59 :) :); (Transfer.dischargeProof _ _ _ h _ q19 q60 :) :); (Transfer.discharge _ _ _ _ _ q11 q61 :) :); have q63 := (Transfer.Prog.models_push _
        (fun ρ => Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Switch ρ.2) _ _ q63 :); (Transfer.discharge _ _ _ _ _ q64 q62 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q65 :)
      exact Transfer.doneClose _ _ q67); clear p a S Q lift_range h; intro p S Q h)
  exact ⟨S.scalar,fun j _ e _ => h j (S.op_ne'.mp e).1⟩

theorem back_range (h : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Switch (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) (fun ρ => ∀ (i : Slot (delta% (delta% (delta% ρ.1).1).2)), Switch.src
  (delta% (delta% ρ.1).2) i → (delta% ρ.2) i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Switch (delta% ρ.2)) (fun ρ => Scope (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Switch (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch
  (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) S) P))) : (a.backS S).range ≤ a.view P := by
  have eq : a.backS S = a.liftS (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Switch (delta% ρ.2)) (fun ρ => Switch (delta% (delta% ρ.1).2)) (fun ρ => Switch.rev (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ =>
    Switch (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
    (fixed Stage) Transfer.Prog.empty p) S) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                                    (set_option backward.isDefEq.respectTransparency false in
                                     have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Switch (q2 (q4.run i)))
                                       (q6 : Rep q4.stage S q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                       have q8 := (Transfer.Prog.models_push _ (fun ρ => Switch ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                                       (fixed Stage) Transfer.Prog.empty p)) _ S _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Switch ρ.2) _ _ q7 :); have q10 := (Transfer.Prog.fits _ (fun ρ => Switch ρ.1.2) (fun ρ =>
                                       Switch.rev ρ.2) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q8 q9 :);
                                       (Transfer.doneBase q4.stage _ q10 :) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                       have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Switch ρ.2) _ _ q12 :); (Transfer.discharge _ _ _ _ _ q13 q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q14 :)
                                     exact Transfer.doneClose _ _ q16))) := by
    unfold backS liftS; congr 1; (suffices q0 : ∀ {p : Stage} (S : Switch p), Switch.op (Switch.rev S) = Switch.op (Switch.rev S) from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                                     let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) q7
                                     let q20 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7
                                     let q21 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) q8 q7 S
                                     have q26 := fun (q9 : ShelfModel.Stage) => have q24 := (fun (q10 : ShelfModel.Sample → Stage) (q11 : Rep q9 p q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q10
                                       (@Transfer.Prog.models_empty q9) q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Switch ρ.2) _ _ q12 :); have q23 := (fun (q14 : Reidx q9) (q15 : (i : ShelfModel.Sample) → Switch (q10
                                       (q14.run i))) (q16 : Rep q14.stage S q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q10 (q14.run i)) (@Transfer.Prog.models_empty q14.stage)
                                       (Rep.reidx q11 q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Switch ρ.2) q8 _ S _ q15 q17 q16 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q17 :);
                                       have q22 := (@Transfer.Prog.fits q14.stage ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => Switch.op (Switch.rev ρ.2)) q21 q20 (fun i => ⟨⟨PUnit.unit, q10
                                       (q14.run i)⟩, q15 i⟩) q18 q19 :); (Transfer.doneBase q14.stage _ q22 :) :); (Transfer.discharge _ _ _ _ _ q13 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type Stage) q24 :)
                                     have q53 := fun (q38 : ShelfModel.Stage) => have q51 := (fun (q39 : ShelfModel.Sample → Stage) (q40 : Rep q38 p q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q39
                                       (@Transfer.Prog.models_empty q38) q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Switch ρ.2) _ _ q41 :); have q50 := (fun (q43 : Reidx q38) (q44 : (i : ShelfModel.Sample) → Switch (q39
                                       (q43.run i))) (q45 : Rep q43.stage S q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q39 (q43.run i)) (@Transfer.Prog.models_empty q43.stage)
                                       (Rep.reidx q40 q43) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Switch ρ.2) q8 _ S _ q44 q46 q45 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Switch ρ.2) _ _ q46 :);
                                       have q49 := (Transfer.Prog.fits _ (fun ρ => Switch ρ.1.2) (fun ρ => Switch.rev ρ.2) _ q8 _ q47 q48 :); (Transfer.doneBase q43.stage _ q49 :) :); (Transfer.discharge _ _ _ _ _ q42 q50 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 Type Stage) q51 :)
                                     have q54 := Transfer.doneClose _ _ q53
                                     let q55 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => Switch ρ.1.2) (fun ρ => Switch.rev ρ.2) q21 q8 q54
                                     have q63 := fun (q30 : ShelfModel.Stage) => have q61 := (fun (q31 : ShelfModel.Sample → Stage) (q32 : Rep q30 p q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q31
                                       (@Transfer.Prog.models_empty q30) q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Switch ρ.2) _ _ q33 :); have q60 := (fun (q35 : Reidx q30) (q36 : (i : ShelfModel.Sample) → Switch (q31
                                       (q35.run i))) (q37 : Rep q35.stage q55 q36) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q31 (q35.run i)) (@Transfer.Prog.models_empty q35.stage)
                                       (Rep.reidx q32 q35) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Switch ρ.2) q8 _ q55 _ q36 q56 q37 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q56 :);
                                       have q59 := (@Transfer.Prog.fits q35.stage ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => Switch.op ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ =>
                                       Switch ρ.2) q8 q7 q55) q20 (fun i => ⟨⟨PUnit.unit, q31 (q35.run i)⟩, q36 i⟩) q57 q58 :); (Transfer.doneBase q35.stage _ q59 :) :); (Transfer.discharge _ _ _ _ _ q34 q60 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 Type Stage) q61 :)
                                     have q74 := fun (q1 : ShelfModel.Stage) => have q72 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q69 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Switch (q2 (q4.run i)))
                                       (q6 : Rep q4.stage S q5) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                       have q28 := (Transfer.Prog.models_push _ (fun ρ => Switch ρ.2) q8 _ S _ q5 q27 q6 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q28 :);
                                       have q64 := (Transfer.Prog.models_push _ (fun ρ => Switch ρ.2) q8 _ q55 _ (fun i => Switch.rev (q5 i)) q27 (@Transfer.Prog.rep_read _ _ _ _ q21 q8 q54 _ q28) :);
                                       have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q63) _ q64 :); have q67 := (fun (q66 : ShelfModel.Sample) => @q0 (q2 (q4.run q66)) (q5 q66) :); have q68 := (Transfer.finish _ _
                                       (Transfer.tr_eq _ _ _ _ _ _ q29 q65) q67 :); (Transfer.doneBase q4.stage _ q68 :) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                       (@Transfer.Prog.models_empty q1) q3 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Switch ρ.2) _ _ q70 :); (Transfer.discharge _ _ _ _ _ q71 q69 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q72 :)
                                     exact Transfer.doneClose _ _ q74); clear p a S P back_range h; intro p S); rfl
  rw [eq]
  apply a.lift_range
  (suffices q0 : ∀ {p : Stage} (S : Switch p) {P : Scope p}, (∀ (i : Slot p), Switch.src S i → P i) → ∀ (i : Slot p), Switch.dst (Switch.rev S) i → P i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
      let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) q7
      let q14 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7
      have q37 := fun (q22 : ShelfModel.Stage) => have q35 := (fun (q23 : ShelfModel.Sample → Stage) (q24 : Rep q22 p q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q23
        (@Transfer.Prog.models_empty q22) q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Switch ρ.2) _ _ q25 :); have q34 := (fun (q27 : Reidx q22) (q28 : (i : ShelfModel.Sample) → Switch (q23 (q27.run i)))
        (q29 : Rep q27.stage S q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q23 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q24 q27) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Switch ρ.2) q8 _ S _ q28 q30 q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Switch ρ.2) _ _ q30 :); have q33 := (Transfer.Prog.fits _ (fun ρ => Switch ρ.1.2) (fun ρ =>
        Switch.rev ρ.2) _ q8 _ q31 q32 :); (Transfer.doneBase q27.stage _ q33 :) :); (Transfer.discharge _ _ _ _ _ q26 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type Stage) q35 :)
      let q39 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) q8 q7 S
      have q40 := Transfer.doneClose _ _ q37
      have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q48 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Switch (q2 (q4.run i))) (q6 : Rep q4.stage S q5) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Scope ρ.2) _ _ q9 :); have q47 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage P q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Stage)
        (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Switch ρ.2) q8 _ S _ (fun i => q5
        (q11.run i)) q15 (Rep.reidx q6 q11) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q14 _ P _ q12 q16 q13 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (i : Slot ρ.1.1.2), Switch.src ρ.1.2 i → ρ.2 i) _ _ q17 :); have q46 := (fun (q19 : Reidx q11.stage) (q20 : ∀ (i : ShelfModel.Sample) (i_1 : Slot (q2 (q4.run (q11.run (q19.run i))))), Switch.src (q5 (q11.run
        (q19.run i))) i_1 → q12 (q19.run i) i_1) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q11) q19) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q37) _ (@Transfer.Prog.models_push _ _ _ q8 q7 S _ _ q21 (@Rep.reidx _ q8 _ S _ (Rep.reidx q6 q11) q19)) :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Switch ρ.2) q8 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => Switch ρ.1.2) (fun ρ => Switch.rev ρ.2) q39 q8 q40) _ (fun i => Switch.rev (q5 (q11.run
        (q19.run i)))) q21 q38 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q14 _ P _ (fun i => q12 (q19.run i)) q41 (Rep.reidx q13 q19) :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (i : Slot ρ.1.1.2), Switch.dst ρ.1.2 i → ρ.2 i) _ _ q42 :); have q45 := (Transfer.finish _ _ q43 (fun (q44 : ShelfModel.Sample) => q0 _ (q20 q44)) :); (Transfer.doneBase q19.stage _ q45 :) :);
        (Transfer.dischargeProof _ _ _ h _ q18 q46 :) :); (Transfer.discharge _ _ _ _ _ q10 q47 :) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Switch ρ.2) _ _ q49 :); (Transfer.discharge _ _ _ _ _ q50 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q51 :)
      exact Transfer.doneClose _ _ q53); clear p a S P back_range h eq; intro p S P h); exact h

theorem back_lift (h : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Switch (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) (fun ρ => Switch.src (delta% (delta% ρ.1).2) = (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Stage) × Switch (delta% ρ.2)) (fun ρ => Scope (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Switch (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) S) P))) :
    (a.backS S).comp (a.liftS S) = a.proj P := by
  symm
  apply a.chip_mul
  (suffices q0 : ∀ {p : Stage} (S : Switch p) {P : Scope p}, Switch.src S = P → Scalar (Stage.stock p) (Switch.op (Switch.rev S)) ∧ Scalar (Stage.stock p) (Switch.op S) ∧ diag P = Stock.mul (Stage.stock p) (Switch.op (Switch.rev S))
     (Switch.op S) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
      let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) q7
      let q14 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7
      let q33 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7
      let q34 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) q8 q7 S
      have q39 := fun (q22 : ShelfModel.Stage) => have q37 := (fun (q23 : ShelfModel.Sample → Stage) (q24 : Rep q22 p q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q23
        (@Transfer.Prog.models_empty q22) q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Switch ρ.2) _ _ q25 :); have q36 := (fun (q27 : Reidx q22) (q28 : (i : ShelfModel.Sample) → Switch (q23 (q27.run i)))
        (q29 : Rep q27.stage S q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q23 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q24 q27) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Switch ρ.2) q8 _ S _ q28 q30 q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q30 :); have q35 := (@Transfer.Prog.fits q27.stage
        ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => Switch.op (Switch.rev ρ.2)) q34 q33 (fun i => ⟨⟨PUnit.unit, q23 (q27.run i)⟩, q28 i⟩) q31 q32 :); (Transfer.doneBase q27.stage _ q35 :) :);
        (Transfer.discharge _ _ _ _ _ q26 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type Stage) q37 :)
      have q41 := Transfer.doneClose _ _ q39
      let q42 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => Switch.op (Switch.rev ρ.2)) q34 q33 q41
      have q59 := fun (q44 : ShelfModel.Stage) => have q57 := (fun (q45 : ShelfModel.Sample → Stage) (q46 : Rep q44 p q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q45
        (@Transfer.Prog.models_empty q44) q46 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Switch ρ.2) _ _ q47 :); have q56 := (fun (q49 : Reidx q44) (q50 : (i : ShelfModel.Sample) → Switch (q45 (q49.run i)))
        (q51 : Rep q49.stage S q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q45 (q49.run i)) (@Transfer.Prog.models_empty q49.stage) (Rep.reidx q46 q49) :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Switch ρ.2) q8 _ S _ q50 q52 q51 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q52 :); have q55 := (@Transfer.Prog.fits q49.stage
        ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => Switch.op ρ.2) q34 q33 (fun i => ⟨⟨PUnit.unit, q45 (q49.run i)⟩, q50 i⟩) q53 q54 :); (Transfer.doneBase q49.stage _ q55 :) :);
        (Transfer.discharge _ _ _ _ _ q48 q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 Type Stage) q57 :)
      let q61 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q33 q7 q42
      have q62 := Transfer.doneClose _ _ q59
      let q63 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => Switch.op ρ.2) q34 q33 q62
      have q66 := @proj._proof_1 p P
      have q78 := fun (q1 : ShelfModel.Stage) => have q76 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q73 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Switch (q2 (q4.run i))) (q6 : Rep q4.stage S q5) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Scope ρ.2) _ _ q9 :); have q72 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage P q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Stage)
        (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Switch ρ.2) q8 _ S _ (fun i => q5
        (q11.run i)) q15 (Rep.reidx q6 q11) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q14 _ P _ q12 q16 q13 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => Switch.src ρ.1.2 = ρ.2) _ _ q17 :);
        have q71 := (fun (q19 : Reidx q11.stage) (q20 : ∀ (i : ShelfModel.Sample), Switch.src (q5 (q11.run (q19.run i))) = q12 (q19.run i)) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2
        (q4.run (q11.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q19) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q39) _
        (@Transfer.Prog.models_push _ _ _ q8 q7 S _ _ q21 (@Rep.reidx _ q8 _ S _ (Rep.reidx q6 q11) q19)) :); have q43 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q33 q7 q42 (fun i =>
        ⟨PUnit.unit, q2 (q4.run (q11.run (q19.run i)))⟩) (fun i => Switch.op (Switch.rev (q5 (q11.run (q19.run i))))) q21 q40 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _
        (@Transfer.Prog.models_push _ _ _ q8 q7 S _ _ q21 (@Rep.reidx _ q8 _ S _ (Rep.reidx q6 q11) q19)) :); have q64 := (@Transfer.Prog.models_push q19.stage ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ =>
        ChipScalar ρ.1.2) q33 q61 q63 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q19.run i)))⟩, Switch.op (Switch.rev (q5 (q11.run (q19.run i))))⟩) (fun i => Switch.op (q5 (q11.run (q19.run i)))) q43 q60 :);
        have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@proj._proof_1 p P) _ (@Transfer.Prog.models_push _ _ _ q14 q7 P _ _ q21 (@Rep.reidx _ q14 _ P q12 q13 q19)) :); have q67 := (@Transfer.Prog.models_push q19.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q33 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q33 q61 q63)
        (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => diag ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q14 q7 P) q33 q66) (fun i => ⟨⟨⟨PUnit.unit, q2
        (q4.run (q11.run (q19.run i)))⟩, Switch.op (Switch.rev (q5 (q11.run (q19.run i))))⟩, Switch.op (q5 (q11.run (q19.run i)))⟩) (fun i => diag (q12 (q19.run i))) q64 q65 :); have q68 := (@Transfer.Prog.tr_readProp q19.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) × ChipScalar ρ.1.1.2) (fun ρ => Scalar (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ ρ.2 = Stock.mul
        (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ρ.1.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q33 (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q33 q61 q63) (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => diag ρ.2) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q14 q7 P) q33 q66)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q19.run i)))⟩, Switch.op (Switch.rev (q5 (q11.run (q19.run i))))⟩, Switch.op (q5 (q11.run (q19.run i)))⟩, diag (q12
        (q19.run i))⟩) q67 :); have q70 := (Transfer.finish _ _ q68 (fun (q69 : ShelfModel.Sample) => q0 _ (q20 q69)) :); (Transfer.doneBase q19.stage _ q70 :) :); (Transfer.dischargeProof _ _ _ h _ q18 q71 :) :);
        (Transfer.discharge _ _ _ _ _ q10 q72 :) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Switch ρ.2) _ _ q74 :); (Transfer.discharge _ _ _ _ _ q75 q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q76 :)
      exact Transfer.doneClose _ _ q78); clear p a S P back_lift h; intro p S P h)
  subst P
  exact ⟨S.rev.scalar,S.scalar,S.undo.symm⟩

theorem lift_back (h : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Switch (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) (fun ρ => Switch.dst (delta% (delta% ρ.1).2) = (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Stage) × Switch (delta% ρ.2)) (fun ρ => Scope (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Switch (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) S) Q))) :
    (a.liftS S).comp (a.backS S) = a.proj Q := by
  symm
  apply a.chip_mul
  (suffices q0 : ∀ {p : Stage} (S : Switch p) {Q : Scope p}, Switch.dst S = Q → Scalar (Stage.stock p) (Switch.op S) ∧ Scalar (Stage.stock p) (Switch.op (Switch.rev S)) ∧ diag Q = Stock.mul (Stage.stock p) (Switch.op S) (Switch.op
     (Switch.rev S)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
      let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) q7
      let q14 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7
      let q33 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7
      let q34 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) q8 q7 S
      have q39 := fun (q22 : ShelfModel.Stage) => have q37 := (fun (q23 : ShelfModel.Sample → Stage) (q24 : Rep q22 p q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q23
        (@Transfer.Prog.models_empty q22) q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Switch ρ.2) _ _ q25 :); have q36 := (fun (q27 : Reidx q22) (q28 : (i : ShelfModel.Sample) → Switch (q23 (q27.run i)))
        (q29 : Rep q27.stage S q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q23 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q24 q27) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Switch ρ.2) q8 _ S _ q28 q30 q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q30 :); have q35 := (@Transfer.Prog.fits q27.stage
        ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => Switch.op ρ.2) q34 q33 (fun i => ⟨⟨PUnit.unit, q23 (q27.run i)⟩, q28 i⟩) q31 q32 :); (Transfer.doneBase q27.stage _ q35 :) :);
        (Transfer.discharge _ _ _ _ _ q26 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type Stage) q37 :)
      have q41 := Transfer.doneClose _ _ q39
      let q42 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => Switch.op ρ.2) q34 q33 q41
      have q59 := fun (q44 : ShelfModel.Stage) => have q57 := (fun (q45 : ShelfModel.Sample → Stage) (q46 : Rep q44 p q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q45
        (@Transfer.Prog.models_empty q44) q46 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Switch ρ.2) _ _ q47 :); have q56 := (fun (q49 : Reidx q44) (q50 : (i : ShelfModel.Sample) → Switch (q45 (q49.run i)))
        (q51 : Rep q49.stage S q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q45 (q49.run i)) (@Transfer.Prog.models_empty q49.stage) (Rep.reidx q46 q49) :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Switch ρ.2) q8 _ S _ q50 q52 q51 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q52 :); have q55 := (@Transfer.Prog.fits q49.stage
        ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => Switch.op (Switch.rev ρ.2)) q34 q33 (fun i => ⟨⟨PUnit.unit, q45 (q49.run i)⟩, q50 i⟩) q53 q54 :); (Transfer.doneBase q49.stage _ q55 :) :);
        (Transfer.discharge _ _ _ _ _ q48 q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 Type Stage) q57 :)
      let q61 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q33 q7 q42
      have q62 := Transfer.doneClose _ _ q59
      let q63 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => Switch.op (Switch.rev ρ.2)) q34 q33 q62
      have q66 := @proj._proof_1 p Q
      have q78 := fun (q1 : ShelfModel.Stage) => have q76 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q73 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Switch (q2 (q4.run i))) (q6 : Rep q4.stage S q5) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Scope ρ.2) _ _ q9 :); have q72 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage Q q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Stage)
        (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Switch ρ.2) q8 _ S _ (fun i => q5
        (q11.run i)) q15 (Rep.reidx q6 q11) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q14 _ Q _ q12 q16 q13 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => Switch.dst ρ.1.2 = ρ.2) _ _ q17 :);
        have q71 := (fun (q19 : Reidx q11.stage) (q20 : ∀ (i : ShelfModel.Sample), Switch.dst (q5 (q11.run (q19.run i))) = q12 (q19.run i)) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2
        (q4.run (q11.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q19) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q39) _
        (@Transfer.Prog.models_push _ _ _ q8 q7 S _ _ q21 (@Rep.reidx _ q8 _ S _ (Rep.reidx q6 q11) q19)) :); have q43 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q33 q7 q42 (fun i =>
        ⟨PUnit.unit, q2 (q4.run (q11.run (q19.run i)))⟩) (fun i => Switch.op (q5 (q11.run (q19.run i)))) q21 q40 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _
        (@Transfer.Prog.models_push _ _ _ q8 q7 S _ _ q21 (@Rep.reidx _ q8 _ S _ (Rep.reidx q6 q11) q19)) :); have q64 := (@Transfer.Prog.models_push q19.stage ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ =>
        ChipScalar ρ.1.2) q33 q61 q63 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q19.run i)))⟩, Switch.op (q5 (q11.run (q19.run i)))⟩) (fun i => Switch.op (Switch.rev (q5 (q11.run (q19.run i))))) q43 q60 :);
        have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@proj._proof_1 p Q) _ (@Transfer.Prog.models_push _ _ _ q14 q7 Q _ _ q21 (@Rep.reidx _ q14 _ Q q12 q13 q19)) :); have q67 := (@Transfer.Prog.models_push q19.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q33 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q33 q61 q63)
        (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => diag ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q14 q7 Q) q33 q66) (fun i => ⟨⟨⟨PUnit.unit, q2
        (q4.run (q11.run (q19.run i)))⟩, Switch.op (q5 (q11.run (q19.run i)))⟩, Switch.op (Switch.rev (q5 (q11.run (q19.run i))))⟩) (fun i => diag (q12 (q19.run i))) q64 q65 :); have q68 := (@Transfer.Prog.tr_readProp q19.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) × ChipScalar ρ.1.1.2) (fun ρ => Scalar (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ ρ.2 = Stock.mul
        (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ρ.1.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q33 (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q33 q61 q63) (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => diag ρ.2) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q14 q7 Q) q33 q66)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q19.run i)))⟩, Switch.op (q5 (q11.run (q19.run i)))⟩, Switch.op (Switch.rev (q5 (q11.run (q19.run i))))⟩, diag (q12
        (q19.run i))⟩) q67 :); have q70 := (Transfer.finish _ _ q68 (fun (q69 : ShelfModel.Sample) => q0 _ (q20 q69)) :); (Transfer.doneBase q19.stage _ q70 :) :); (Transfer.dischargeProof _ _ _ h _ q18 q71 :) :);
        (Transfer.discharge _ _ _ _ _ q10 q72 :) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Switch ρ.2) _ _ q74 :); (Transfer.discharge _ _ _ _ _ q75 q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q76 :)
      exact Transfer.doneClose _ _ q78); clear p a S Q lift_back h; intro p S Q h)
  subst Q
  exact ⟨S.scalar,S.rev.scalar,S.redo.symm⟩

theorem separates (T : Ferries p) (h : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Switch (delta% ρ.2)) × Switch (delta% (delta% ρ.1).2)) (fun ρ => ∀ (i : Slot (delta% (delta% (delta% ρ.1).1).2)), Switch.dst
  (delta% (delta% ρ.1).2) i → Switch.dst (delta% ρ.2) i → False) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Switch (delta% ρ.2)) (fun ρ => Switch (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ =>
  Switch (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Switch (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage)
  (fun ρ => Switch (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) S) T))) :
    (a.backS S).comp (a.liftS T) = 0 := by
  rw [← a.chip_zero (u:=Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (fun ρ => 0) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                            (set_option backward.isDefEq.respectTransparency false in
                             have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                               (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q4 :); have q6 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2)
                               (fun ρ => 0) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2)
                               (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q5 :); (Transfer.doneBase q1 _ q6 :) :);
                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q7 :)
                             exact Transfer.doneClose _ _ q9))) (by (suffices q0 : ∀ {x10 : Stage}, @Eq (ChipScalar x10) 0 0 from (by
                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                        let q9 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                                                                        let q10 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q9
                                                                        have q15 := fun (q5 : ShelfModel.Stage) => have q13 := (fun (q6 : ShelfModel.Sample → Stage) (q7 : Rep q5 p q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          Stage) (fixed Stage) _ p _ q6 (@Transfer.Prog.models_empty q5) q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q8 :);
                                                                          have q12 := (@Transfer.Prog.fits q5 ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) (fun ρ => 0) q9 q10 (fun i => ⟨PUnit.unit, q6 i⟩) q8 q11 :);
                                                                          (Transfer.doneBase q5 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Stage) q13 :)
                                                                        have q17 := Transfer.doneClose _ _ q15
                                                                        have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q15) _ q4 :);
                                                                          have q18 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q10 q9 (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ =>
                                                                          ChipScalar ρ.2) (fun ρ => 0) q9 q10 q17) (fun i => ⟨PUnit.unit, q2 i⟩) (fun i => 0) q4 q16 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 = 0) _ _ q18 :);
                                                                          have q21 := (Transfer.finish _ _ q19 (fun (q20 : ShelfModel.Sample) => @q0 (q2 q20)) :); (Transfer.doneBase q1 _ q21 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q22 :)
                                                                        exact Transfer.doneClose _ _ q24); clear p a S separates T h; intro p); rfl)]
  symm
  apply a.chip_mul
  (suffices q0 : ∀ {x10 : Stage}, ∀ (x11 : Switch x10), ∀ (x12 : Switch x10), (∀ (i : Slot x10), Switch.dst x11 i → Switch.dst x12 i → False) → @And (Scalar (Stage.stock x10) (Switch.op (Switch.rev x11))) (@And (Scalar (Stage.stock x10)
     (Switch.op x12)) (@Eq (ChipScalar x10) 0 (Stock.mul (Stage.stock x10) (Switch.op (Switch.rev x11)) (Switch.op x12)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
      let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) q7
      let q32 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7
      let q33 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) q8 q7 S
      have q38 := fun (q21 : ShelfModel.Stage) => have q36 := (fun (q22 : ShelfModel.Sample → Stage) (q23 : Rep q21 p q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q22
        (@Transfer.Prog.models_empty q21) q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Switch ρ.2) _ _ q24 :); have q35 := (fun (q26 : Reidx q21) (q27 : (i : ShelfModel.Sample) → Switch (q22 (q26.run i)))
        (q28 : Rep q26.stage S q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q22 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q23 q26) :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Switch ρ.2) q8 _ S _ q27 q29 q28 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q29 :); have q34 := (@Transfer.Prog.fits q26.stage
        ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => Switch.op (Switch.rev ρ.2)) q33 q32 (fun i => ⟨⟨PUnit.unit, q22 (q26.run i)⟩, q27 i⟩) q30 q31 :); (Transfer.doneBase q26.stage _ q34 :) :);
        (Transfer.discharge _ _ _ _ _ q25 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 Type Stage) q36 :)
      have q40 := Transfer.doneClose _ _ q38
      let q41 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => Switch.op (Switch.rev ρ.2)) q33 q32 q40
      let q54 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) q8 q7 T
      have q59 := fun (q43 : ShelfModel.Stage) => have q57 := (fun (q44 : ShelfModel.Sample → Stage) (q45 : Rep q43 p q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q44
        (@Transfer.Prog.models_empty q43) q45 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Switch ρ.2) _ _ q46 :); have q56 := (fun (q48 : Reidx q43) (q49 : (i : ShelfModel.Sample) → Switch (q44 (q48.run i)))
        (q50 : Rep q48.stage T q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q44 (q48.run i)) (@Transfer.Prog.models_empty q48.stage) (Rep.reidx q45 q48) :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => Switch ρ.2) q8 _ T _ q49 q51 q50 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q51 :); have q55 := (@Transfer.Prog.fits q48.stage
        ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => Switch.op ρ.2) q54 q32 (fun i => ⟨⟨PUnit.unit, q44 (q48.run i)⟩, q49 i⟩) q52 q53 :); (Transfer.doneBase q48.stage _ q55 :) :);
        (Transfer.discharge _ _ _ _ _ q47 q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 Type Stage) q57 :)
      let q61 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q32 q7 q41
      have q62 := Transfer.doneClose _ _ q59
      let q63 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => Switch.op ρ.2) q54 q32 q62
      have q73 := fun (q65 : ShelfModel.Stage) => have q71 := (fun (q66 : ShelfModel.Sample → Stage) (q67 : Rep q65 p q66) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q66
        (@Transfer.Prog.models_empty q65) q67 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q68 :); have q70 := (@Transfer.Prog.fits q65 ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) (fun ρ => 0) q7 q32
        (fun i => ⟨PUnit.unit, q66 i⟩) q68 q69 :); (Transfer.doneBase q65 _ q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 Type Stage) q71 :)
      have q75 := Transfer.doneClose _ _ q73
      have q88 := fun (q1 : ShelfModel.Stage) => have q86 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q83 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Switch (q2 (q4.run i))) (q6 : Rep q4.stage S q5) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Switch ρ.2) _ _ q9 :); have q82 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Switch (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage T q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Stage)
        (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Switch ρ.2) q8 _ S _ (fun i => q5
        (q11.run i)) q14 (Rep.reidx q6 q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Switch ρ.1.2) q8 _ T _ q12 q15 q13 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (i : Slot ρ.1.1.2), Switch.dst ρ.1.2 i → Switch.dst ρ.2 i → False) _ _ q16 :); have q81 := (fun (q18 : Reidx q11.stage) (q19 : ∀ (i : ShelfModel.Sample) (i_1 : Slot (q2 (q4.run (q11.run (q18.run i))))), Switch.dst (q5 (q11.run
        (q18.run i))) i_1 → Switch.dst (q12 (q18.run i)) i_1 → False) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage)
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q18) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ (@Transfer.Prog.models_push _ _ _ q8 q7 S _ _ q20 (@Rep.reidx _ q8 _ S _ (Rep.reidx q6 q11) q18)) :);
        have q42 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q32 q7 q41 (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q18.run i)))⟩) (fun i => Switch.op (Switch.rev (q5 (q11.run
        (q18.run i))))) q20 q39 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ (@Transfer.Prog.models_push _ _ _ q8 q7 T _ _ q20 (@Rep.reidx _ q8 _ T q12 q13 q18)) :);
        have q64 := (@Transfer.Prog.models_push q18.stage ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q32 q61 q63 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q18.run i)))⟩, Switch.op (Switch.rev (q5
        (q11.run (q18.run i))))⟩) (fun i => Switch.op (q12 (q18.run i))) q42 q60 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q73) _ q20 :); have q76 := (@Transfer.Prog.models_push q18.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q32 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q32 q61 q63)
        (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) (fun ρ => 0) q7 q32 q75) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q18.run i)))⟩, Switch.op (Switch.rev (q5 (q11.run (q18.run i))))⟩, Switch.op (q12
        (q18.run i))⟩) (fun i => 0) q64 q74 :); have q77 := (@Transfer.Prog.tr_readProp q18.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) × ChipScalar ρ.1.1.2) (fun ρ => Scalar
        (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ ρ.2 = Stock.mul (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ρ.1.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) (fun ρ =>
        ChipScalar ρ.1.1.2) q32 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q32 q61 q63) (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) (fun ρ => 0) q7 q32 q75))
        (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q18.run i)))⟩, Switch.op (Switch.rev (q5 (q11.run (q18.run i))))⟩, Switch.op (q12 (q18.run i))⟩, 0⟩) q76 :); have q79 := (fun (q78 : ShelfModel.Sample) => q0 _ _ (q19 q78) :);
        (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q77 q79) :) :); (Transfer.dischargeProof _ _ _ h _ q17 q81 :) :); (Transfer.discharge _ _ _ _ _ q10 q82 :) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Stage)
        (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => Switch ρ.2) _ _ q84 :); (Transfer.discharge _ _ _ _ _ q85 q83 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q86 :)
      exact Transfer.doneClose _ _ q88); clear p a S separates T h; intro p S T h)
  refine ⟨S.rev.scalar,T.scalar,?_⟩
  symm
  funext z x
  change _ = (0:ℤ)
  by_contra e
  obtain ⟨i,g,k⟩ := Stock.edge_mul e
  exact h i (S.rev.op_ne.mp g).1 (T.op_ne'.mp k).1

/-- Mask length invariant under switch. -/
theorem trade (h : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) (fun ρ => ∃ S, Switch.src S = (delta% (delta% ρ.1).2) ∧ Switch.dst S = (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => Scope (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) P) Q))) :
    (a.view P).dim = (a.view Q).dim := by
  obtain ⟨T,h,g⟩ : ∃ T : Ferries p, (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Switch (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) (fun ρ => Switch.src (delta% (delta% ρ.1).2) = (delta% ρ.2)) (Transfer.Prog.push
    ((ρ : (_ : PUnit.{1}) × Stage) × Switch (delta% ρ.2)) (fun ρ => Scope (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
    (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Switch (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
    Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) T) P)) ∧ 
                                                   (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Switch (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) (fun ρ => Switch.dst (delta% (delta% ρ.1).2) = (delta% ρ.2))
                                                      (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Switch (delta% ρ.2)) (fun ρ => Scope (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope
                                                     (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Switch (delta% ρ.2))
                                                     (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p))
                                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) T) Q)) := by
    (suffices q0 : ∀ {p : Stage} {P Q : Scope p}, (∃ S, Switch.src S = P ∧ Switch.dst S = Q) → ∃ T, Switch.src T = P ∧ Switch.dst T = Q from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
        have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q36 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Scope (q2 (q4.run i))) (q6 : Rep q4.stage P q5) =>
          have q33 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q8.run i)))) (q10 : Rep q8.stage Q q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run
          (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q7 _ P _ (fun i => q5 (q8.run i)) q11 (Rep.reidx q6 q8) :);
          have q13 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q7 _ Q _ q9 q12 q10 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ∃ S, Switch.src S = ρ.1.2 ∧ Switch.dst S = ρ.2) _ _ q13 :); have q32 := (fun
          (q15 : Reidx q8.stage) (q16 : ∀ (i : ShelfModel.Sample), ∃ S, Switch.src S = q5 (q8.run (q15.run i)) ∧ Switch.dst S = q9 (q15.run i)) => have q28 := (fun (q17 : Ferries p) (q18 : Reidx q15.stage)
          (q19 : (i : ShelfModel.Sample) → Switch (q2 (q4.run (q8.run (q15.run (q18.run i)))))) (q20 : Rep q18.stage q17 q19) => have q21 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q15) q18 :);
          have q22 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q8.run (q15.run (q18.run i))))) (@Transfer.Prog.models_empty q18.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
          Switch ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q17 _ q19 q22 q20 :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q7 _ P _ (fun i => q5 (q8.run (q15.run (q18.run i)))) q23 (@Rep.reidx _ q7 _ P _ (@Rep.reidx _ q7 _ P _ (Rep.reidx q6 q8) q15) q18) :);
          have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => Switch.src ρ.1.2 = ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q7 _ Q _ (fun i => q9 (q15.run (q18.run i))) q23 (@Rep.reidx _ q7 _ Q _
          (@Rep.reidx _ q7 _ Q q9 q10 q15) q18) :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => Switch.dst ρ.1.2 = ρ.2) _ _ q26 :); (Transfer.tr_and _ _ _ _ q25 q27 :) :); have q29 := (Transfer.tr_ex _ _ (fun T =>
          Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) × Scope ρ.1.2) (fun ρ => Switch.src ρ.1.2 = ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => Scope ρ.1.2) q7
          (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p))
          (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) T) P) ∧ Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) × Scope ρ.1.2) (fun ρ => Switch.dst ρ.1.2 = ρ.2)
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => Scope ρ.1.2) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) T) Q)) (fun i T => Switch.src T = q5 (q8.run
          (q15.run i)) ∧ Switch.dst T = q9 (q15.run i)) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx
          (Rep.reidx q3 q4) q8) q15))) q28 :); have q31 := (Transfer.finish _ _ q29 (fun (q30 : ShelfModel.Sample) => q0 (q16 q30)) :); (Transfer.doneBase q15.stage _ q31 :) :); (Transfer.dischargeProof _ _ _ h _ q14 q32 :) :);
          have q34 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Scope ρ.2) _ _ q34 :); (Transfer.discharge _ _ _ _ _ q35 q33 :) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q38 := (Transfer.Prog.rep_readType _
          (fun ρ => Scope ρ.2) _ _ q37 :); (Transfer.discharge _ _ _ _ _ q38 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q39 :)
        exact Transfer.doneClose _ _ q41); clear p a P Q trade h; intro p P Q h); exact h
  apply le_antisymm
  · rw [view,← a.back_lift T h, ← Hom.image_top, Hom.image_comp,Hom.image_top]
    exact (Hom.dim_image_le ..).trans (Sub.dim_mono (a.lift_range T
      (by (suffices q0 : ∀ {p : Stage} (T : Switch p) {Q : Scope p}, Switch.dst T = Q → ∀ (i : Slot p), Switch.dst T i → Q i from (by
              set_option backward.isDefEq.respectTransparency false in
              let q10 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
              have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q27 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Switch (q2 (q4.run i)))
                (q6 : Rep q4.stage T q5) => have q24 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage Q q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                (fixed Stage) _ p _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Switch ρ.2) (Transfer.Prog.readType
                ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ T _ (fun i => q5 (q7.run i)) q11 (@Rep.reidx _ _ _ T q5 q6 q7) :);
                have q13 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q10 _ Q _ q8 q12 q9 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => Switch.dst ρ.1.2 = ρ.2) _ _ q13 :); have q23 := (fun (q15 : Reidx q7.stage)
                (q16 : ∀ (i : ShelfModel.Sample), Switch.dst (q5 (q7.run (q15.run i))) = q8 (q15.run i)) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q7.run (q15.run i))))
                (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q15) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Switch ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ =>
                Switch ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ T _ (fun i => q5 (q7.run (q15.run i))) q17 (@Rep.reidx _ _ _ T _ (@Rep.reidx _ _ _ T q5 q6 q7) q15) :);
                have q19 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q10 _ Q _ (fun i => q8 (q15.run i)) q18 (Rep.reidx q9 q15) :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                ∀ (i : Slot ρ.1.1.2), Switch.dst ρ.1.2 i → ρ.2 i) _ _ q19 :); have q22 := (Transfer.finish _ _ q20 (fun (q21 : ShelfModel.Sample) => q0 _ (q16 q21)) :); (Transfer.doneBase q15.stage _ q22 :) :);
                (Transfer.dischargeProof _ _ _ g _ q14 q23 :) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q25 :); (Transfer.discharge _ _ _ _ _ q26 q24 :) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                (@Transfer.Prog.models_empty q1) q3 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Switch ρ.2) _ _ q28 :); (Transfer.discharge _ _ _ _ _ q29 q27 :) :);
                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q30 :)
              exact Transfer.doneClose _ _ q32); rename_i qc0; clear p a P Q trade qc0 T h g; intro p T Q g); rw [g]; simp)))
  · rw [view,← a.lift_back T g, ← Hom.image_top, Hom.image_comp,Hom.image_top]
    exact (Hom.dim_image_le ..).trans (Sub.dim_mono (a.back_range T
      (by (suffices q0 : ∀ {p : Stage} (T : Switch p) {P : Scope p}, Switch.src T = P → ∀ (i : Slot p), Switch.src T i → P i from (by
              set_option backward.isDefEq.respectTransparency false in
              let q10 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
              have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q27 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Switch (q2 (q4.run i)))
                (q6 : Rep q4.stage T q5) => have q24 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage P q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                (fixed Stage) _ p _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Switch ρ.2) (Transfer.Prog.readType
                ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ T _ (fun i => q5 (q7.run i)) q11 (@Rep.reidx _ _ _ T q5 q6 q7) :);
                have q13 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q10 _ P _ q8 q12 q9 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => Switch.src ρ.1.2 = ρ.2) _ _ q13 :); have q23 := (fun (q15 : Reidx q7.stage)
                (q16 : ∀ (i : ShelfModel.Sample), Switch.src (q5 (q7.run (q15.run i))) = q8 (q15.run i)) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q7.run (q15.run i))))
                (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q15) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Switch ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ =>
                Switch ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ T _ (fun i => q5 (q7.run (q15.run i))) q17 (@Rep.reidx _ _ _ T _ (@Rep.reidx _ _ _ T q5 q6 q7) q15) :);
                have q19 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q10 _ P _ (fun i => q8 (q15.run i)) q18 (Rep.reidx q9 q15) :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                ∀ (i : Slot ρ.1.1.2), Switch.src ρ.1.2 i → ρ.2 i) _ _ q19 :); have q22 := (Transfer.finish _ _ q20 (fun (q21 : ShelfModel.Sample) => q0 _ (q16 q21)) :); (Transfer.doneBase q15.stage _ q22 :) :);
                (Transfer.dischargeProof _ _ _ h _ q14 q23 :) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q25 :); (Transfer.discharge _ _ _ _ _ q26 q24 :) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                (@Transfer.Prog.models_empty q1) q3 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Switch ρ.2) _ _ q28 :); (Transfer.discharge _ _ _ _ _ q29 q27 :) :);
                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q30 :)
              exact Transfer.doneClose _ _ q32); rename_i qc0; clear p a P Q trade qc0 T h g; intro p T P h); rw [h]; simp)))

end Console
end OAI.NumberTheory.EllipticRank.Geo
