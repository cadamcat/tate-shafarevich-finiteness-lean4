-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Geo.Kine
public import OAI.NumberTheory.EllipticRank.Geo.Mural
public import OAI.NumberTheory.RankCircuits.HX.DimPi

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

section
variable {p : (fixed Stage)}

def front (f : Steps p) : Window p := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) (fun ρ => Slot (delta% (delta% ρ.1).2) → Prop) (fun ρ => Seat (Step.head (delta% ρ.2))) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Stage) (fun ρ => Step (delta% ρ.2)) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2
                                             (q4.run i))) (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                             (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q7 :);
                                             have q10 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.1.2 → Prop) (fun ρ => Seat (Step.head ρ.2)) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2)
                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q8 q9 :); (Transfer.doneBase q4.stage _ q10 :) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                             (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q12 :); (Transfer.discharge _ _ _ _ _ q13 q11 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q14 :)
                                           exact Transfer.doneClose _ _ q16))
def sendX (f : Steps p) (j : HFin (cols f)) : Ferries p := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) × Fin (Rise.cols (Step.r (delta% ρ.2)))) (fun ρ => Switch (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
  Step.plugX (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) (fun ρ => Fin (Rise.cols (Step.r (delta% ρ.2)))) (HFin (cols f)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage)
  (fun ρ => Step (delta% ρ.2)) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) j) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch (delta% ρ.2))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                                                               (set_option backward.isDefEq.respectTransparency false in
                                                                have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q19 := (fun (q4 : Reidx q1)
                                                                  (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i))) (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2
                                                                  (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q5 q7 q6 :);
                                                                  have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@cols._proof_1 p f) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (cols f) _ (fun i => Rise.cols
                                                                  (Step.r (q5 i))) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q17 := (fun
                                                                  (q12 : Reidx q4.stage) (q13 : (i : ShelfModel.Sample) → Fin (Rise.cols (Step.r (q5 (q12.run i))))) (q14 : Rep q12.stage j q13) =>
                                                                  have q15 := (@Transfer.Prog.models_push q12.stage ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Fin (Rise.cols (Step.r ρ.2))) (HFin (cols f)) (Transfer.Prog.push
                                                                  ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) j (fun i => ⟨⟨PUnit.unit, q2
                                                                  (q4.run (q12.run i))⟩, q5 (q12.run i)⟩) q13 (@Transfer.Prog.models_push _ _ _ _ _ f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _)
                                                                  (@Rep.reidx _ _ _ p _ (Rep.reidx q3 q4) q12)) (@Rep.reidx _ _ _ f q5 q6 q12)) q14 :); have q16 := (Transfer.Prog.fits _ (fun ρ => Switch ρ.1.1.2) (fun ρ =>
                                                                  Step.plugX ρ.1.2 ρ.2) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                                                                  (fixed Stage) Transfer.Prog.empty p)) _ q15 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _)
                                                                  (@Rep.reidx _ _ _ p _ (Rep.reidx q3 q4) q12))) :); (Transfer.doneBase q12.stage _ q16 :) :); (Transfer.discharge _ _ (HFin (cols f)) _ _ q11 q17 :) :);
                                                                  have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                  Step ρ.2) _ _ q20 :); (Transfer.discharge _ _ _ _ _ q21 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q22 :)
                                                                exact Transfer.doneClose _ _ q24))
def sendZ (f : Steps p) (i : HFin (Rows p)) : Ferries p := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) × Fin (Stage.rows (delta% (delta% ρ.1).2))) (fun ρ => Switch (delta% (delta% (delta% ρ.1).1).2))
  (fun ρ => Step.plugZ (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) (fun ρ => Fin (Stage.rows (delta% (delta% ρ.1).2))) (HFin (Rows p)) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Stage) (fun ρ => Step (delta% ρ.2)) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) i) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch (delta% ρ.2))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                                                               (set_option backward.isDefEq.respectTransparency false in
                                                                have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q18 := (fun (q4 : Reidx q1)
                                                                  (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i))) (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2
                                                                  (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (Rows._proof_1 p) _ q7 :);
                                                                  have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Rows p) _ (fun i => Stage.rows (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q8 :);
                                                                  have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q16 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Fin (Stage.rows (q2 (q4.run
                                                                  (q11.run i))))) (q13 : Rep q11.stage i q12) => have q14 := (@Transfer.Prog.models_push q11.stage ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Fin (Stage.rows ρ.1.2))
                                                                  (HFin (Rows p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                                                                  (fixed Stage) Transfer.Prog.empty p) f) i (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run i))⟩, q5 (q11.run i)⟩) q12 (@Transfer.Prog.models_push _ _ _ _ _ f _ _
                                                                  (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx q3 q4) q11)) (@Rep.reidx _ _ _ f q5 q6 q11)) q13 :);
                                                                  have q15 := (Transfer.Prog.fits _ (fun ρ => Switch ρ.1.1.2) (fun ρ => Step.plugZ ρ.1.2 ρ.2) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2)
                                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q14 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                  (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx q3 q4) q11))) :); (Transfer.doneBase q11.stage _ q15 :) :); (Transfer.discharge _ _
                                                                  (HFin (Rows p)) _ _ q10 q16 :) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                  have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q19 :); (Transfer.discharge _ _ _ _ _ q20 q18 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q21 :)
                                                                exact Transfer.doneClose _ _ q23))
end

namespace Console

variable {p : (fixed Stage)} {V : C.Obj} (a : Console p V)

variable [track : Track p G]
open scoped Track SAM.Clock

variable (f : Steps p)

/-- Head subobject. -/
abbrev head := a.view (front f)

abbrev Columns := SAM.Stage (a.X f).obj (cols f)

/-- Insert copies of input palette in corresponding bands. -/
def harness : a.Columns f ⟶ₕ V :=
  Hom.copi fun j => (a.liftS (sendX f j)).comp (a.X f).inc

theorem harness_single (j) (x : (a.X f).obj.El ⊤) :
    a.harness f (Hom.single _ j x) = a.liftS (sendX f j) ((a.X f).inc x) := by
  rw [harness, Hom.copi_single (hA := by exact fun I => plot_fun fun J r x a_1 => legal_auto (Sub.obj (X a f)) J)
    (hf := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto (Sub.obj (X a f)) J)) (legal_auto V J)) (legal_auto V J)) (Plot.app (legal_liftS a J)
                (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) × Fin (Rise.cols (Step.r ρ.2))) (fun ρ => Switch ρ.1.1.2) (fun ρ => Step.plugX ρ.1.2 ρ.2) (Transfer.Prog.plot_push
                ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Fin (Rise.cols (Step.r ρ.2))) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                (fixed Stage) Transfer.Prog.empty p) f) J) ‹Plot x›)))) (legal_auto (Sub.inc (X a f)) J)),Hom.comp_apply]

theorem harness_eval (i : HFin (cols f)) :
    (a.backS (sendX f i)).comp (a.harness f) = (a.X f).inc.comp (Hom.eval _ i) := by
  refine Hom.pi_left_ext (hA := by exact fun I => plot_fun fun J r x a_1 => legal_auto (Sub.obj (X a f)) J) ?_
  intro j
  ext x
  simp only [Hom.comp_apply, a.harness_single, Hom.eval_apply]
  rw [←Hom.comp_apply]
  by_cases e : i = j
  · subst j
    rw [a.back_lift (P:=mouth f) _ (by (suffices q0 : ∀ {p : Stage} (f : Step p) (i : Fin (Rise.cols (Step.r f))), Switch.src (Step.plugX f i) = Seat (Step.input f) from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           let q30 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                                           let q32 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) q30
                                           have q41 := fun (q16 : ShelfModel.Stage) => have q39 := (fun (q17 : ShelfModel.Sample → Stage) (q18 : Rep q16 p q17) => have q36 := (fun (q19 : Reidx q16) (q20 : (i : ShelfModel.Sample) → Step (q17
                                             (q19.run i))) (q21 : Rep q19.stage f q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q17 (q19.run i)) (@Transfer.Prog.models_empty q19.stage)
                                             (Rep.reidx q18 q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q20 q22 q21 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@cols._proof_1 p f) _ q23 :);
                                             have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (cols f) _ (fun i => Rise.cols (Step.r (q20 i))) (@Transfer.Prog.models_empty q19.stage) q24 :);
                                             have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q25 :); have q34 := (fun (q27 : Reidx q19.stage) (q28 : (i : ShelfModel.Sample) → Fin (Rise.cols (Step.r (q20 (q27.run i)))))
                                             (q29 : Rep q27.stage i q28) => have q31 := (@Transfer.Prog.models_push q27.stage ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Fin (Rise.cols (Step.r ρ.2))) (HFin (cols f))
                                             (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) q30 f) i (fun i => ⟨⟨PUnit.unit, q17 (q19.run (q27.run i))⟩, q20 (q27.run i)⟩) q28
                                             (@Transfer.Prog.models_push _ _ _ _ _ f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx q18 q19) q27))
                                             (@Rep.reidx _ _ _ f q20 q21 q27)) q29 :); have q33 := (Transfer.Prog.fits _ (fun ρ => Switch ρ.1.1.2) (fun ρ => Step.plugX ρ.1.2 ρ.2) _ q32 _ q31 (@Transfer.Prog.rep_readType _ _ _ q30 _
                                             (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx q18 q19) q27))) :); (Transfer.doneBase q27.stage _ q33 :) :);
                                             (Transfer.discharge _ _ (HFin (cols f)) _ _ q26 q34 :) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q17 (@Transfer.Prog.models_empty q16) q18 :);
                                             have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q37 :); (Transfer.discharge _ _ _ _ _ q38 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type Stage) q39 :)
                                           have q59 := fun (q1 : ShelfModel.Stage) => have q57 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q54 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2
                                             (q4.run i))) (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                             (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@cols._proof_1 p f) _ q8 :);
                                             have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (cols f) _ (fun i => Rise.cols (Step.r (q5 i))) (@Transfer.Prog.models_empty q4.stage) q9 :);
                                             have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q52 := (fun (q12 : Reidx q4.stage) (q13 : (i : ShelfModel.Sample) → Fin (Rise.cols (Step.r (q5 (q12.run i)))))
                                             (q14 : Rep q12.stage i q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx
                                             (Rep.reidx q3 q4) q12) :); have q42 := (@Transfer.Prog.models_push q12.stage ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Fin (Rise.cols (Step.r ρ.2))) (HFin (cols f)) (Transfer.Prog.push
                                             ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) q30 f) i (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q12.run i))⟩, q5 (q12.run i)⟩) q13 (@Transfer.Prog.models_push _ _ _ _ q30 f _ _ q15
                                             (@Rep.reidx _ _ _ f q5 q6 q12)) q14 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q42 :); have q44 := (@Transfer.Prog.models_push q12.stage
                                             ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) q32 q30 (sendX f i) (fun i => ⟨PUnit.unit, q2 (q4.run (q12.run i))⟩) (fun i => Step.plugX (q5 (q12.run i)) (q13 i)) q15 q43 :);
                                             have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@mouth._proof_1 p f) _ (@Transfer.Prog.models_push _ _ _ _ q30 f _ _ q15 (@Rep.reidx _ _ _ f q5 q6 q12)) :);
                                             have q46 := (@Transfer.Prog.models_push q12.stage ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => Scope ρ.1.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q30)
                                             (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) q32 q30 (sendX f i)) (mouth f) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q12.run i))⟩, Step.plugX (q5 (q12.run i)) (q13 i)⟩)
                                             (fun i => Seat (Step.input (q5 (q12.run i)))) q44 q45 :); have q47 := (Transfer.Prog.tr_readProp _ (fun ρ => Switch.src ρ.1.2 = ρ.2) _ _ q46 :); have q50 := (fun (q48 : ShelfModel.Sample) => @q0
                                             (q2 (q4.run (q12.run q48))) (q5 (q12.run q48)) (q13 q48) :); (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q47 q50) :) :); (Transfer.discharge _ _ (HFin (cols f)) _ _ q11 q52 :) :);
                                             have q55 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q55 :);
                                             (Transfer.discharge _ _ _ _ _ q56 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q57 :)
                                           exact Transfer.doneClose _ _ q59); clear p a track f harness_eval i x; intro p f i); exact f.plugX_src _), Hom.eval_single_self (hA := by exact fun I => plot_fun fun J r x a_1 => legal_auto (Sub.obj (X a f)) J)]
    exact a.mem_view.mp ((a.X f).inc_mem x)
  · rw [a.separates _ _ (by
          (suffices q0 : ∀ {p : Stage} (f : Step p) (i j : Fin (Rise.cols (Step.r f))), ¬i = j → ∀ (i_1 : Slot p), Switch.dst (Step.plugX f i) i_1 → Switch.dst (Step.plugX f j) i_1 → False from (by
              set_option backward.isDefEq.respectTransparency false in
              let q15 := HFin (cols f)
              let q41 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f
              let q43 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
              have q51 := fun (q27 : ShelfModel.Stage) => have q49 := (fun (q28 : ShelfModel.Sample → Stage) (q29 : Rep q27 p q28) => have q46 := (fun (q30 : Reidx q27) (q31 : (i : ShelfModel.Sample) → Step (q28 (q30.run i)))
                (q32 : Rep q30.stage f q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q28 (q30.run i)) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q29 q30) :);
                have q34 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q31 q33 q32 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@cols._proof_1 p f) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                (fixed ℕ) _ (cols f) _ (fun i => Rise.cols (Step.r (q31 i))) (@Transfer.Prog.models_empty q30.stage) q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q36 :); have q45 := (fun (q38 : Reidx q30.stage)
                (q39 : (i : ShelfModel.Sample) → Fin (Rise.cols (Step.r (q31 (q38.run i))))) (q40 : Rep q38.stage i q39) => have q42 := (@Transfer.Prog.models_push q38.stage ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Fin
                (Rise.cols (Step.r ρ.2))) q15 q41 i (fun i => ⟨⟨PUnit.unit, q28 (q30.run (q38.run i))⟩, q31 (q38.run i)⟩) q39 (@Transfer.Prog.models_push _ _ _ _ _ f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _
                (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx q29 q30) q38)) (@Rep.reidx _ _ _ f q31 q32 q38)) q40 :); have q44 := (Transfer.Prog.fits _ (fun ρ => Switch ρ.1.1.2) (fun ρ =>
                Step.plugX ρ.1.2 ρ.2) _ q43 _ q42 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx q29 q30) q38))) :);
                (Transfer.doneBase q38.stage _ q44 :) :); (Transfer.discharge _ _ q15 _ _ q37 q45 :) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q28 (@Transfer.Prog.models_empty q27) q29 :);
                have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q47 :); (Transfer.discharge _ _ _ _ _ q48 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 Type Stage) q49 :)
              have q78 := fun (q56 : ShelfModel.Stage) => have q76 := (fun (q57 : ShelfModel.Sample → Stage) (q58 : Rep q56 p q57) => have q73 := (fun (q59 : Reidx q56) (q60 : (i : ShelfModel.Sample) → Step (q57 (q59.run i)))
                (q61 : Rep q59.stage f q60) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q57 (q59.run i)) (@Transfer.Prog.models_empty q59.stage) (Rep.reidx q58 q59) :);
                have q63 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q60 q62 q61 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@cols._proof_1 p f) _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                (fixed ℕ) _ (cols f) _ (fun i => Rise.cols (Step.r (q60 i))) (@Transfer.Prog.models_empty q59.stage) q64 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q65 :); have q72 := (fun (q67 : Reidx q59.stage)
                (q68 : (i : ShelfModel.Sample) → Fin (Rise.cols (Step.r (q60 (q67.run i))))) (q69 : Rep q67.stage j q68) => have q70 := (@Transfer.Prog.models_push q67.stage ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Fin
                (Rise.cols (Step.r ρ.2))) q15 q41 j (fun i => ⟨⟨PUnit.unit, q57 (q59.run (q67.run i))⟩, q60 (q67.run i)⟩) q68 (@Transfer.Prog.models_push _ _ _ _ _ f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _
                (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx q58 q59) q67)) (@Rep.reidx _ _ _ f q60 q61 q67)) q69 :); have q71 := (Transfer.Prog.fits _ (fun ρ => Switch ρ.1.1.2) (fun ρ =>
                Step.plugX ρ.1.2 ρ.2) _ q43 _ q70 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx q58 q59) q67))) :);
                (Transfer.doneBase q67.stage _ q71 :) :); (Transfer.discharge _ _ q15 _ _ q66 q72 :) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q57 (@Transfer.Prog.models_empty q56) q58 :);
                have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q74 :); (Transfer.discharge _ _ _ _ _ q75 q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 Type Stage) q76 :)
              have q93 := fun (q1 : ShelfModel.Stage) => have q91 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q88 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i)))
                (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                have q8 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@cols._proof_1 p f) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                (fixed ℕ) _ (cols f) _ (fun i => Rise.cols (Step.r (q5 i))) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q87 := (fun (q12 : Reidx q4.stage)
                (q13 : (i : ShelfModel.Sample) → Fin (Rise.cols (Step.r (q5 (q12.run i))))) (q14 : Rep q12.stage i q13) => have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@cols._proof_1 p f) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _
                (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx q3 q4) q12)) (@Rep.reidx _ _ _ f q5 q6 q12)) :); have q17 := (Transfer.Prog.models_push _
                (fun ρ => ℕ) (fixed ℕ) _ (cols f) _ (fun i => Rise.cols (Step.r (q5 (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :); have q86 := (fun
                (q19 : Reidx q12.stage) (q20 : (i : ShelfModel.Sample) → Fin (Rise.cols (Step.r (q5 (q12.run (q19.run i)))))) (q21 : Rep q19.stage j q20) => have q22 := (Transfer.tr_not _ _ (@Transfer.tr_eq _ q15 _ i j _ q20
                (@Rep.reidx _ q15 _ i q13 q14 q19) q21) :); have q85 := (fun (q23 : Reidx q19.stage) (q24 : ∀ (i : ShelfModel.Sample), ¬q13 (q19.run (q23.run i)) = q20 (q23.run i)) => have q25 := (Rep.reidx (Rep.reidx (Rep.reidx
                (Rep.reidx q3 q4) q12) q19) q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q12.run (q19.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q25 :);
                have q52 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ (fun i => q5 (q12.run (q19.run (q23.run i)))) q26 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q5 q6 q12) q19) q23) :);
                have q53 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Fin (Rise.cols (Step.r ρ.2))) q15 q41 i (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q12.run (q19.run (q23.run i))))⟩, q5 (q12.run
                (q19.run (q23.run i)))⟩) (fun i => q13 (q19.run (q23.run i))) q52 (@Rep.reidx _ q15 _ i _ (@Rep.reidx _ q15 _ i q13 q14 q19) q23) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q51) _ q53 :);
                have q55 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) q43 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (sendX f i) (fun i => ⟨PUnit.unit, q2
                (q4.run (q12.run (q19.run (q23.run i))))⟩) (fun i => Step.plugX (q5 (q12.run (q19.run (q23.run i)))) (q13 (q19.run (q23.run i)))) q26 q54 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q78) _
                (@Transfer.Prog.models_push _ _ _ q15 q41 j _ _ q52 (@Rep.reidx _ q15 _ j q20 q21 q23)) :); have q80 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => Switch ρ.1.2) q43
                (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) q43 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (sendX f i)) (sendX f j) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q12.run
                (q19.run (q23.run i))))⟩, Step.plugX (q5 (q12.run (q19.run (q23.run i)))) (q13 (q19.run (q23.run i)))⟩) (fun i => Step.plugX (q5 (q12.run (q19.run (q23.run i)))) (q20 (q23.run i))) q55 q79 :);
                have q81 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.1.2), Switch.dst ρ.1.2 i → Switch.dst ρ.2 i → False) _ _ q80 :); have q83 := (fun (q82 : ShelfModel.Sample) => q0 _ _ _ (q24 q82) :);
                (Transfer.doneBase q23.stage _ (Transfer.finish _ _ q81 q83) :) :); (Transfer.dischargeProof _ _ _ e _ q22 q85 :) :); (Transfer.discharge _ _ q15 _ _ q18 q86 :) :); (Transfer.discharge _ _ q15 _ _ q11 q87 :) :);
                have q89 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q89 :);
                (Transfer.discharge _ _ _ _ _ q90 q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q91 :)
              exact Transfer.doneClose _ _ q93); clear p a track f harness_eval i j x e; intro p f i j e)
          exact fun _ h g => e (f.plugX_unique _ _ _ h g)), Hom.eval_single_of_ne (hA := by exact fun I => plot_fun fun J r x a_1 => legal_auto (Sub.obj (X a f)) J) e]
    simp

theorem harness_inj : (a.harness f).Injective := by
  rw [Hom.injective_iff]
  intro x hx
  ext i
  have e := Hom.congr (a.harness_eval f i).symm x
  simpa [hx] using e

theorem harness_sub : (a.harness f).range ≤ a.head f := by
  suffices h : (a.proj (front f)).comp (a.harness f) = a.harness f by
    rw [←Hom.image_top,Hom.image_le_iff]; intro x _
    exact a.mem_view.mpr (by simpa using Hom.congr h x)
  refine Hom.pi_left_ext (hA := by exact fun I => plot_fun fun J r x a_1 => legal_auto (Sub.obj (X a f)) J) ?_
  intro j
  ext x
  simp only [Hom.comp_apply,a.harness_single]
  apply a.mem_view.mp
  have sub : (a.liftS (sendX f j)).range ≤ a.head f :=
    a.lift_range _ (by (suffices q0 : ∀ {p : Stage} (f : Step p) (j : Fin (Rise.cols (Step.r f))) (i : Slot p), Switch.dst (Step.plugX f j) i → Seat (Step.head f) i from (by
                           set_option backward.isDefEq.respectTransparency false in
                           let q30 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                           let q32 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) q30
                           have q41 := fun (q16 : ShelfModel.Stage) => have q39 := (fun (q17 : ShelfModel.Sample → Stage) (q18 : Rep q16 p q17) => have q36 := (fun (q19 : Reidx q16) (q20 : (i : ShelfModel.Sample) → Step (q17 (q19.run i)))
                             (q21 : Rep q19.stage f q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q17 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q18 q19) :);
                             have q23 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q20 q22 q21 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@cols._proof_1 p f) _ q23 :); have q25 := (Transfer.Prog.models_push _
                             (fun ρ => ℕ) (fixed ℕ) _ (cols f) _ (fun i => Rise.cols (Step.r (q20 i))) (@Transfer.Prog.models_empty q19.stage) q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q25 :); have q34 := (fun
                             (q27 : Reidx q19.stage) (q28 : (i : ShelfModel.Sample) → Fin (Rise.cols (Step.r (q20 (q27.run i))))) (q29 : Rep q27.stage j q28) => have q31 := (@Transfer.Prog.models_push q27.stage
                             ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Fin (Rise.cols (Step.r ρ.2))) (HFin (cols f)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) q30 f) j (fun i => ⟨⟨PUnit.unit, q17
                             (q19.run (q27.run i))⟩, q20 (q27.run i)⟩) q28 (@Transfer.Prog.models_push _ _ _ _ _ f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _
                             (Rep.reidx q18 q19) q27)) (@Rep.reidx _ _ _ f q20 q21 q27)) q29 :); have q33 := (Transfer.Prog.fits _ (fun ρ => Switch ρ.1.1.2) (fun ρ => Step.plugX ρ.1.2 ρ.2) _ q32 _ q31
                             (@Transfer.Prog.rep_readType _ _ _ q30 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx q18 q19) q27))) :);
                             (Transfer.doneBase q27.stage _ q33 :) :); (Transfer.discharge _ _ (HFin (cols f)) _ _ q26 q34 :) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q17
                             (@Transfer.Prog.models_empty q16) q18 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q37 :); (Transfer.discharge _ _ _ _ _ q38 q36 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type Stage) q39 :)
                           let q56 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q30
                           have q61 := fun (q45 : ShelfModel.Stage) => have q59 := (fun (q46 : ShelfModel.Sample → Stage) (q47 : Rep q45 p q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q46
                             (@Transfer.Prog.models_empty q45) q47 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q48 :); have q58 := (fun (q50 : Reidx q45) (q51 : (i : ShelfModel.Sample) → Step (q46 (q50.run i)))
                             (q52 : Rep q50.stage f q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q46 (q50.run i)) (@Transfer.Prog.models_empty q50.stage) (Rep.reidx q47 q50) :);
                             have q54 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q51 q53 q52 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q53 :); have q57 := (Transfer.Prog.fits _ (fun ρ =>
                             Slot ρ.1.2 → Prop) (fun ρ => Seat (Step.head ρ.2)) _ q56 _ q54 q55 :); (Transfer.doneBase q50.stage _ q57 :) :); (Transfer.discharge _ _ _ _ _ q49 q58 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q45 Type Stage) q59 :)
                           have q76 := fun (q1 : ShelfModel.Stage) => have q74 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q71 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i)))
                             (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                             have q8 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@cols._proof_1 p f) _ q8 :); have q10 := (Transfer.Prog.models_push _
                             (fun ρ => ℕ) (fixed ℕ) _ (cols f) _ (fun i => Rise.cols (Step.r (q5 i))) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q69 := (fun
                             (q12 : Reidx q4.stage) (q13 : (i : ShelfModel.Sample) → Fin (Rise.cols (Step.r (q5 (q12.run i))))) (q14 : Rep q12.stage j q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _
                             (fun i => q2 (q4.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q4) q12) :); have q42 := (@Transfer.Prog.models_push q12.stage ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2)
                             (fun ρ => Fin (Rise.cols (Step.r ρ.2))) (HFin (cols f)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) q30 f) j (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q12.run i))⟩, q5 (q12.run i)⟩) q13
                             (@Transfer.Prog.models_push _ _ _ _ q30 f _ _ q15 (@Rep.reidx _ _ _ f q5 q6 q12)) q14 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q42 :);
                             have q44 := (@Transfer.Prog.models_push q12.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) q32 q30 (sendX f j) (fun i => ⟨PUnit.unit, q2 (q4.run (q12.run i))⟩) (fun i => Step.plugX (q5 (q12.run i))
                             (q13 i)) q15 q43 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q61) _ (@Transfer.Prog.models_push _ _ _ _ q30 f _ _ q15 (@Rep.reidx _ _ _ f q5 q6 q12)) :);
                             have q63 := (@Transfer.Prog.models_push q12.stage ((ρ : (_ : PUnit.{1}) × Stage) × Switch ρ.2) (fun ρ => Scope ρ.1.2) q56 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Switch ρ.2) q32 q30 (sendX f j))
                             (front f) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q12.run i))⟩, Step.plugX (q5 (q12.run i)) (q13 i)⟩) (fun i => Seat (Step.head (q5 (q12.run i)))) q44 q62 :); have q64 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                             ∀ (i : Slot ρ.1.1.2), Switch.dst ρ.1.2 i → ρ.2 i) _ _ q63 :); have q67 := (fun (q65 : ShelfModel.Sample) => @q0 (q2 (q4.run (q12.run q65))) (q5 (q12.run q65)) (q13 q65) :); (Transfer.doneBase q12.stage _
                             (Transfer.finish _ _ q64 q67) :) :); (Transfer.discharge _ _ (HFin (cols f)) _ _ q11 q69 :) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                             (@Transfer.Prog.models_empty q1) q3 :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q72 :); (Transfer.discharge _ _ _ _ _ q73 q71 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q74 :)
                           exact Transfer.doneClose _ _ q76); clear p a track f harness_sub j x; intro p f j); exact f.plugX_head _)
  exact Sub.le_iff.mp sub (Hom.apply_mem_range ..)

/-- Range is the whole head (via lengths). -/
theorem harness_range : (a.harness f).range = a.head f := by
  apply Sub.eq_of_le_of_dim_ge (a.harness_sub f)
  rw [← Hom.rank, (a.harness_inj f).rank]
  unfold Columns SAM.Stage head X
  rw [Obj.dim_pi (hA := by exact fun I => plot_fun fun J r x a_1 => legal_auto (Sub.obj (X a f)) J) (fun _ : HFin (cols f) => (a.X f).obj),Scale.sum_const,hcard_hFin,Sub.dim_obj]
  let m : Masks p := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) (fun ρ => Mask (delta% (delta% ρ.1).2)) (fun ρ => Step.input (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step
    (delta% ρ.2)) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
    (fixed Stage) Transfer.Prog.empty p)) (by
                         (set_option backward.isDefEq.respectTransparency false in
                          have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i)))
                            (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                            have q8 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q7 :); have q10 := (Transfer.Prog.fits _ (fun ρ =>
                            Mask ρ.1.2) (fun ρ => Step.input ρ.2) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q8 q9 :);
                            (Transfer.doneBase q4.stage _ q10 :) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_readType _
                            (fun ρ => Step ρ.2) _ _ q12 :); (Transfer.discharge _ _ _ _ _ q13 q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q14 :)
                          exact Transfer.doneClose _ _ q16))
  let k : Masks p := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) (fun ρ => Mask (delta% (delta% ρ.1).2)) (fun ρ => Step.head (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step (delta% ρ.2))
    (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
    (fixed Stage) Transfer.Prog.empty p)) (by
                         (set_option backward.isDefEq.respectTransparency false in
                          have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i)))
                            (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                            have q8 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q7 :); have q10 := (Transfer.Prog.fits _ (fun ρ =>
                            Mask ρ.1.2) (fun ρ => Step.head ρ.2) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q8 q9 :);
                            (Transfer.doneBase q4.stage _ q10 :) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_readType _
                            (fun ρ => Step ρ.2) _ _ q12 :); (Transfer.discharge _ _ _ _ _ q13 q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q14 :)
                          exact Transfer.doneClose _ _ q16))
  have e : weight k = cols f * weight m := by
    unfold k m; (suffices q0 : ∀ {p : Stage} (f : Step p), stake (Step.head f) = Nat.cast (Rise.cols (Step.r f)) * stake (Step.input f) from (by
                    set_option backward.isDefEq.respectTransparency false in
                    let q7 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f
                    let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
                    have q24 := fun (q9 : ShelfModel.Stage) => have q22 := (fun (q10 : ShelfModel.Sample → Stage) (q11 : Rep q9 p q10) => have q19 := (fun (q12 : Reidx q9) (q13 : (i : ShelfModel.Sample) → Step (q10 (q12.run i)))
                      (q14 : Rep q12.stage f q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q10 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q11 q12) :);
                      have q16 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q13 q15 q14 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q15 :); have q18 := (Transfer.Prog.fits _ (fun ρ =>
                      Mask ρ.1.2) (fun ρ => Step.head ρ.2) _ q8 _ q16 q17 :); (Transfer.doneBase q12.stage _ q18 :) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q10
                      (@Transfer.Prog.models_empty q9) q11 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q20 :); (Transfer.discharge _ _ _ _ _ q21 q19 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type Stage) q22 :)
                    have q25 := Transfer.doneClose _ _ q24
                    let q26 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Mask ρ.1.2) (fun ρ => Step.head ρ.2) q7 q8 q25
                    have q46 := fun (q31 : ShelfModel.Stage) => have q44 := (fun (q32 : ShelfModel.Sample → Stage) (q33 : Rep q31 p q32) => have q41 := (fun (q34 : Reidx q31) (q35 : (i : ShelfModel.Sample) → Step (q32 (q34.run i)))
                      (q36 : Rep q34.stage f q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q32 (q34.run i)) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx q33 q34) :);
                      have q38 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q35 q37 q36 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q37 :); have q40 := (Transfer.Prog.fits _ (fun ρ =>
                      Mask ρ.1.2) (fun ρ => Step.input ρ.2) _ q8 _ q38 q39 :); (Transfer.doneBase q34.stage _ q40 :) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q32
                      (@Transfer.Prog.models_empty q31) q33 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q42 :); (Transfer.discharge _ _ _ _ _ q43 q41 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type Stage) q44 :)
                    have q47 := Transfer.doneClose _ _ q46
                    let q48 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Mask ρ.1.2) (fun ρ => Step.input ρ.2) q7 q8 q47
                    let q49 := weight q48
                    have q50 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (cols f)) q49
                    have q66 := fun (q1 : ShelfModel.Stage) => have q64 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q61 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i)))
                      (q6 : Rep q4.stage f q5) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                      have q28 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q5 q27 q6 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.2) q8 _ q26 _ (fun i => Step.head (q5 i)) q27
                      (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q28) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@weight._proof_1 p q26) _ q29 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@cols._proof_1 p f) _ q28 :);
                      have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (cols f) _ (fun i => Rise.cols (Step.r (q5 i))) (@Transfer.Prog.models_empty q4.stage) q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _
                      (@hnatCast._proof_1 ℝ Real.instNatCast (cols f)) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (cols f)) _ (fun i => Nat.cast (Rise.cols (Step.r (q5 i))))
                      (@Transfer.Prog.models_empty q4.stage) q53 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@weight._proof_1 p q48) _ (@Transfer.Prog.models_push _ _ _ q8 _ q48 _ _ q27
                      (@Transfer.Prog.rep_read _ _ _ _ q7 q8 q47 _ q28)) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q49 _ (fun i => stake (Step.input (q5 i))) q54 q55 :); have q57 := (Transfer.tr_eq _ _
                      (weight q26) _ _ _ q30 (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q56) :); have q59 := (fun (q58 : ShelfModel.Sample) => @q0 (q2 (q4.run q58)) (q5 q58) :); (Transfer.doneBase q4.stage _
                      (Transfer.finish _ _ q57 q59) :) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ =>
                      Step ρ.2) _ _ q62 :); (Transfer.discharge _ _ _ _ _ q63 q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q64 :)
                    exact Transfer.doneClose _ _ q66); clear p a track f harness_range m k; intro p f); exact f.head_mul
  rw [a.view_dim k (by unfold k;(suffices q0 : ∀ {x12 : Stage}, ∀ (x13 : Step x12), @Eq (Scope x12) (Seat (Step.head x13)) (Seat (Step.head x13)) from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    let q14 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                                    let q15 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q14
                                    have q25 := fun (q8 : ShelfModel.Stage) => have q23 := (fun (q9 : ShelfModel.Sample → Stage) (q10 : Rep q8 p q9) => have q20 := (fun (q11 : Reidx q8) (q12 : (i : ShelfModel.Sample) → Step (q9
                                      (q11.run i))) (q13 : Rep q11.stage f q12) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q9 (q11.run i)) (@Transfer.Prog.models_empty q11.stage)
                                      (Rep.reidx q10 q11) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q12 q16 q13 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q16 :);
                                      have q19 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.1.2 → Prop) (fun ρ => Seat (Step.head ρ.2)) _ q15 _ q17 q18 :); (Transfer.doneBase q11.stage _ q19 :) :); have q21 := (Transfer.Prog.models_push _
                                      (fun ρ => Stage) (fixed Stage) _ p _ q9 (@Transfer.Prog.models_empty q8) q10 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q21 :); (Transfer.discharge _ _ _ _ _ q22 q20 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type Stage) q23 :)
                                    let q40 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) q14
                                    have q45 := fun (q29 : ShelfModel.Stage) => have q43 := (fun (q30 : ShelfModel.Sample → Stage) (q31 : Rep q29 p q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q30
                                      (@Transfer.Prog.models_empty q29) q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q32 :); have q42 := (fun (q34 : Reidx q29) (q35 : (i : ShelfModel.Sample) → Step (q30
                                      (q34.run i))) (q36 : Rep q34.stage f q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q30 (q34.run i)) (@Transfer.Prog.models_empty q34.stage)
                                      (Rep.reidx q31 q34) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q35 q37 q36 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q37 :);
                                      have q41 := (Transfer.Prog.fits _ (fun ρ => Mask ρ.1.2) (fun ρ => Step.head ρ.2) _ q40 _ q38 q39 :); (Transfer.doneBase q34.stage _ q41 :) :); (Transfer.discharge _ _ _ _ _ q33 q42 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 Type Stage) q43 :)
                                    let q47 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) q14 f
                                    have q48 := Transfer.doneClose _ _ q45
                                    have q59 := fun (q1 : ShelfModel.Stage) => have q57 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q54 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i)))
                                      (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                      have q26 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q5 q7 q6 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q25) _ q26 :);
                                      have q28 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q15 q14 (front f) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Seat (Step.head (q5 i))) q7 q27 :);
                                      have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ q26 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.1.2) q40 _ (Transfer.Prog.read
                                      ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Mask ρ.1.2) (fun ρ => Step.head ρ.2) q47 q40 q48) _ (fun i => Step.head (q5 i)) q28 q46 :); have q50 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                      ρ.1.2 = Seat ρ.2) _ _ q49 :); have q52 := (fun (q51 : ShelfModel.Sample) => @q0 (q2 (q4.run q51)) (q5 q51) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q50 q52) :) :);
                                      have q55 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q55 :);
                                      (Transfer.discharge _ _ _ _ _ q56 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q57 :)
                                    exact Transfer.doneClose _ _ q59); clear p a track f harness_range m k e; intro p f);rfl),a.view_dim m (by
                                                                  unfold m;(suffices q0 : ∀ {x12 : Stage}, ∀ (x13 : Step x12), @Eq (Scope x12) (Seat (Step.input x13)) (Seat (Step.input x13)) from (by
                                                                               set_option backward.isDefEq.respectTransparency false in
                                                                               let q10 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                                                                               let q23 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) q10
                                                                               have q28 := fun (q12 : ShelfModel.Stage) => have q26 := (fun (q13 : ShelfModel.Sample → Stage) (q14 : Rep q12 p q13) => have q15 := (Transfer.Prog.models_push _
                                                                                 (fun ρ => Stage) (fixed Stage) _ p _ q13 (@Transfer.Prog.models_empty q12) q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q15 :);
                                                                                 have q25 := (fun (q17 : Reidx q12) (q18 : (i : ShelfModel.Sample) → Step (q13 (q17.run i))) (q19 : Rep q17.stage f q18) =>
                                                                                 have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q13 (q17.run i)) (@Transfer.Prog.models_empty q17.stage)
                                                                                 (Rep.reidx q14 q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q18 q20 q19 :); have q22 := (Transfer.Prog.rep_readType _
                                                                                 (fun ρ => Mask ρ.2) _ _ q20 :); have q24 := (Transfer.Prog.fits _ (fun ρ => Mask ρ.1.2) (fun ρ => Step.input ρ.2) _ q23 _ q21 q22 :);
                                                                                 (Transfer.doneBase q17.stage _ q24 :) :); (Transfer.discharge _ _ _ _ _ q16 q25 :) :);
                                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type Stage) q26 :)
                                                                               let q30 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) q10 f
                                                                               have q31 := Transfer.doneClose _ _ q28
                                                                               have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q37 := (fun (q4 : Reidx q1)
                                                                                 (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i))) (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _
                                                                                 (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2)
                                                                                 (Steps p) _ f _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@mouth._proof_1 p f) _ q8 :); have q11 := (@Transfer.Prog.models_push q4.stage
                                                                                 ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q10) q10 (mouth f) (fun i =>
                                                                                 ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Seat (Step.input (q5 i))) q7 q9 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q8 :);
                                                                                 have q32 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.1.2) q23 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Mask ρ.1.2)
                                                                                 (fun ρ => Step.input ρ.2) q30 q23 q31) _ (fun i => Step.input (q5 i)) q11 q29 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                                 ρ.1.2 = Seat ρ.2) _ _ q32 :); have q35 := (fun (q34 : ShelfModel.Sample) => @q0 (q2 (q4.run q34)) (q5 q34) :); (Transfer.doneBase q4.stage _
                                                                                 (Transfer.finish _ _ q33 q35) :) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                 have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q38 :); (Transfer.discharge _ _ _ _ _ q39 q37 :) :);
                                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q40 :)
                                                                               exact Transfer.doneClose _ _ q42); clear p a track f harness_range m k e; intro p f);rfl),
    e,Scale.res_mul (by (set_option backward.isDefEq.respectTransparency false in
                         let q2 : (Hy ℝ) := hnatCast (cols f)
                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                         let q6 := Tropic.Step.one q5
                         have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                         let q9 := Tropic.Step.two q5
                         have q10 := @Iff.mp _ (¬Tropic.Cmp q5 q9 (hnatCast (SAM.Clock.q (meter p G))) q6) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
                         let q11 : (Tropic.Basis q5) := { base := 16512263, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (SAM.Clock.q
                                                            (meter p G))) fun h => hnatCast (SAM.Clock.q (meter p G)) ^ 128)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (hnatCast (SAM.Clock.q (meter p G)))) fun h =>
                                                            Abar p) (Tropic.fork q5 6 (fun h => Abar p ^ 64) fun h => Nbar p))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Nbar p ^ 500) fun h => Scale.v G)
                           (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v G)) fun h => Tropic.Op.sub q5 q2 (hnatCast (Rows p)))) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => hnatCast (Rows p)) fun h => Tropic.Op.sub q5
                           (hnatCast (Rows p)) (Abar p ^ 64)) (Tropic.fork q5 14 (fun h => Tropic.Op.sub q5 (Abar p) (Nbar p ^ 500)) fun h => Tropic.Op.sub q5 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128)))) }
                         have q12 := Tropic.spot_intro q5 q11 2 (hnatCast (SAM.Clock.q (meter p G))) 16512263 rfl rfl
                         have q13 := Tropic.spot_intro q5 q11 3 ((hnatCast (SAM.Clock.q (meter p G)) ^ 128 : (NSA.Obj.El (fixed ℝ))) :) 16512263 rfl rfl
                         have q14 := @Eq.refl (NSA.Obj.El (fixed ℝ)) ((hnatCast (SAM.Clock.q (meter p G)) ^ 128 : (NSA.Obj.El (fixed ℝ))) :)
                         have q15 := Tropic.Mag.ofPow _ _ _ _ q12 _ _ q13 _ q14 (Tropic.Step.cmp_z _ _ _ _ q10)
                         let q16 := Tropic.Mag.join q5 (Scale.v G) (hnatCast (SAM.Clock.q (meter p G)))
                         have q17 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q15) 32000
                         have q18 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 16512263 rfl rfl))) _ q17
                         have q19 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q16)
                         have q20 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q11 4 _ 16512263 rfl rfl) q19
                         have q21 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q20 4096000) _ (@Tropic.Mag.times q5 q11 q16 _ (@Tropic.Mag.weak q5 q11 q16 q9 _ _ q12 _ _ (@Tropic.spot_intro q5 q11 4 _ 16512263 rfl rfl)
                           (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.twoMark q5 q16)) 4096000)
                         have q22 := Tropic.spot_intro q5 q11 5 (Abar p) 16512263 rfl rfl
                         have q23 := Tropic.spot_intro q5 q11 6 (Abar p ^ 64 :) 16512263 rfl rfl
                         have q26 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 11 _ 16512263 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 12 _ 16512263 rfl rfl) q2 _
                           (Tropic.spot_intro q5 q11 1 q2 16512263 rfl rfl) (@Tropic.Op.subRow q5 q2 _)) _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 13 _ 16512263 rfl rfl) _ _ q23 _ _
                           (@Tropic.spot_intro q5 q11 12 _ 16512263 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                         have q27 := Tropic.spot_intro q5 q11 11 (Tropic.Op.sub q5 q2 (hnatCast (Rows p))) 16512263 rfl rfl
                         have q28 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hnatCast (Rows p)))) (Tropic.Op.leSub q5 q2 (hnatCast (Rows p))) (@Track.cols_rule p f)
                         have q29 := Tropic.Lin.plus _ _ _ _ _ q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 11))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q27 q28)
                         have q30 := Tropic.spot_intro q5 q11 13 (Tropic.Op.sub q5 (hnatCast (Rows p)) (Abar p ^ 64) :) 16512263 rfl rfl
                         have q31 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ _) (@Track.rows_rule p))
                         have q41 := Tropic.spot_intro q5 q11 7 (Nbar p) 16512263 rfl rfl
                         have q42 := Tropic.spot_intro q5 q11 8 (Nbar p ^ 500 :) 16512263 rfl rfl
                         have q45 := Tropic.Lin.ofZero _ _ false (Abar p) _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 14 _ 16512263 rfl rfl) _ _ q42 _ _ q22 (@Tropic.Op.subRow q5 _ _)))
                         have q46 := Tropic.spot_intro q5 q11 14 (Tropic.Op.sub q5 (Abar p) (Nbar p ^ 500) :) 16512263 rfl rfl
                         have q47 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Abar p) (Nbar p ^ 500)) :) (Tropic.Op.eqSub q5 (Abar p) (Nbar p ^ 500 :)) (Track.A_rule p)
                         have q57 := Tropic.Lin.ofZero _ _ false (Nbar p) _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 15 _ 16512263 rfl rfl) _ _ q13 _ _ q41 (@Tropic.Op.subRow q5 _ _)))
                         have q58 := Tropic.spot_intro q5 q11 15 (Tropic.Op.sub q5 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128) :) 16512263 rfl rfl
                         have q59 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128)) :) (@Tropic.Op.eqSub q5 _ _) (@Track.link p G track)
                         have q67 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 0)) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16512263 2)) 128) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 16512263 3)))) 32000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 4))) 4096000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 4))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 2)))) 4096000))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16512263 5)) 64) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 16512263 6)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16512263 7)) 500) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 8)))) 64))
                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 16512263 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 5)))) 64) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 16512263 7)))) 32000)))))) 16512263 rfl rfl
                         have q69 := Tropic.spot_intro q5 q11 9 (Scale.v G) 16512263 rfl rfl
                         have q70 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q11 0 q6 16512263 rfl rfl)
                         have q71 := Tropic.spot_intro q5 q11 10 (Tropic.Step.cost q5 (Scale.v G)) 16512263 rfl rfl
                         have q72 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q16)
                         have q73 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (SAM.Clock.q (meter p G))) (Scale.v G) q6) (@Iff.refl _) (@And.left _ _ (@SAM.Clock.q_trigger G _))
                         have q74 := Tropic.Mag.weak _ _ _ q9 _ _ q69 _ _ q71 (Tropic.Step.cost_lb q5 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q73) (Tropic.Mag.twoMark q5 q16)
                         have q75 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q71 q72) _ q74
                         have q76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q70) _ q75
                         have q77 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 16512263 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 10)) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 16512263 9))))))) 16512263 rfl rfl
                         have q78 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 16512263 rfl rfl) _ _ q69 q73 q8 _ q76 q77
                         have q80 := fun (q1 : ¬Scale.Mod G q2) => have q35 := (fun (q33 : Tropic.Good q5 true true q2) => have q34 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (cols f)) q33 :); (Tropic.Step.cmp_z q5
                           (Scale.v G) q2 q6 q1 q34 :) :); have q37 := (fun (q25 : (¬Tropic.Cmp q5 q9 q2 (Abar p ^ 64) :)) => have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 6)))
                           (Tropic.Lin.ofSmall _ _ true _ true _ _ q23 q25) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 13))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q30 q31) :); (Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot
                           (Nat.pow 16512263 1)) (Tropic.spot_intro q5 q11 1 q2 16512263 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 11))
                           (Tropic.Pack.spot (Nat.pow 16512263 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 13)) (Tropic.Pack.spot
                           (Nat.pow 16512263 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 12))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 16512263 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 13))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q32) 0 (@Tropic.checked q5 q11 _ 16512263 rfl rfl) q35 :) :); have q39 := (fun
                           (q24 : Tropic.Good q5 false false (Abar p)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (@Iff.mpr _ _
                           (@Tropic.Step.pow_zero_link q5 _ _ 63 rfl) q24) :); have q40 := (Tropic.Mag.ofUnit _ _ q16 _ (Tropic.Mag.ofPow _ _ _ _ q22 _ _ q23 _ rfl q39) :); have q50 := (fun (q44 : (¬Tropic.Cmp q5 q9 (Abar p)
                           (Nbar p ^ 500) :)) => have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 16512263 8)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q42 q44) (Tropic.Pack.spot (Nat.pow 16512263 14))
                           (Tropic.Lin.ofGood _ _ _ (Abar p) _ _ _ q46 q47) :); (Tropic.Lin.finish q5 q11 false (Abar p) false (Tropic.Pack.spot (Nat.pow 16512263 5)) q22 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 14)) (Tropic.Pack.spot (Nat.pow 16512263 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 5))))) (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 16512263 8)) (Tropic.Pack.spot (Nat.pow 16512263 14)))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q48) 0 (@Tropic.checked q5 q11 _ 16512263 rfl rfl) q39 :) :); have q52 := (fun (q43 : Tropic.Good q5 false false
                           (Nbar p)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q39 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 _ _ 499 rfl) q43) :); have q53 := (Tropic.Mag.ofUnit _ _ q16 _
                           (Tropic.Mag.ofPow _ _ _ _ q41 _ _ q42 _ rfl q52) :); have q54 := (Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.times _ _ _ _ q53 64) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _
                           (Tropic.spot_intro q5 q11 1 q2 16512263 rfl rfl) _ _ q23 (Classical.byContradiction q37) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 q16) :); have q62 := (fun (q56 : (¬Tropic.Cmp q5 q9
                           (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128) :)) => have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 16512263 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q56) (Tropic.Pack.spot
                           (Nat.pow 16512263 15)) (Tropic.Lin.ofGood _ _ _ (Nbar p) _ _ _ q58 q59) :); (Tropic.Lin.finish q5 q11 false (Nbar p) false (Tropic.Pack.spot (Nat.pow 16512263 7)) q41 (Tropic.Pack.plus (Tropic.Pack.swap
                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 15)) (Tropic.Pack.spot (Nat.pow 16512263 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 7))))) (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 16512263 3)) (Tropic.Pack.spot (Nat.pow 16512263 15)))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q60) 0 (@Tropic.checked q5 q11 _ 16512263 rfl rfl) q52 :) :);
                           have q63 := (Tropic.Mag.weak _ _ _ _ _ _ q41 _ _ q13 (Classical.byContradiction q62) q52 (Tropic.Mag.twoMark q5 q16) :); have q64 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q11 q16 _
                           (@Tropic.Mag.weak q5 q11 q16 q9 _ _ q22 _ _ q42 (Classical.byContradiction q50) q39 (Tropic.Mag.twoMark q5 q16)) 64) _ (Tropic.Mag.times _ _ _ _ q63 32000) :); have q65 := (Tropic.Mag.plus _ _ _ _ q54 _
                           (Tropic.Mag.plus _ _ _ _ q55 _ q64) :); have q66 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q18 _ q21) _ q65 :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _
                           (Tropic.spot_intro q5 q11 0 q6 16512263 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 16512263 rfl rfl) q1 q8 _ q66 q67 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q68 q78) :)
                         exact Classical.byContradiction q80)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                    let q2 := weight m
                                                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                    let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                    let q6 := Tropic.Step.one q5
                                                                    have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                                    have q10 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
                                                                    have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                    have q12 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Op.inv q5 2)
                                                                      (Tropic.fork q5 3 (fun h => 1 / 2) fun h => Tropic.Op.sub q5 q2 (1 / 2))) }) 2 (Tropic.Op.inv q5 2) 19 rfl rfl
                                                                    have q13 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Op.inv q5 2)
                                                                      (Tropic.fork q5 3 (fun h => 1 / 2) fun h => Tropic.Op.sub q5 q2 (1 / 2))) }) 0 q6 19 rfl rfl
                                                                    have q14 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q12 _ _ q13 _ _ q10)
                                                                    have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 19 rfl rfl) _ _ q12 1 1 (@Tropic.Op.scaleMul q5 q6 _ _ 1 1
                                                                      (@Tropic.Op.divRow q5 q6 _) (@Tropic.Op.oneRow q5)))
                                                                    have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q15 2) _ (@Tropic.Lin.rzTimes q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 19 rfl rfl) _ _
                                                                      (@Tropic.spot_intro q5 _ 3 _ 19 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 19 rfl rfl) (@Tropic.Op.subRow q5 q2 _)) 2)
                                                                    have q17 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q16)
                                                                    have q18 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Op.inv q5 2)
                                                                      (Tropic.fork q5 3 (fun h => 1 / 2) fun h => Tropic.Op.sub q5 q2 (1 / 2))) }) 4 (Tropic.Op.sub q5 q2 (1 / 2)) 19 rfl rfl
                                                                    have q19 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (1 / 2))) (Tropic.Op.leSub q5 q2 (1 / 2)) (And.right (@Track.weight_bd p m))
                                                                    have q20 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q18 q19) 2
                                                                    have q27 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Op.inv q5 2)
                                                                      (Tropic.fork q5 3 (fun h => 1 / 2) fun h => Tropic.Op.sub q5 q2 (1 / 2))) }) 1 q2 19 rfl rfl
                                                                    have q29 := Tropic.checked q5 ({ base := 19, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Op.inv q5 2)
                                                                      (Tropic.fork q5 3 (fun h => 1 / 2) fun h => Tropic.Op.sub q5 q2 (1 / 2))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) 19 rfl rfl
                                                                    have q31 := fun (q1 : ¬Scale.Mod G q2) => have q24 := (fun (q22 : Tropic.Good q5 true true q2) => have q23 := (Tropic.Step.sign_zero q5 q2 (And.left
                                                                      (@Track.weight_bd p m)) q22 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1 q23 :) :); have q26 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q6) =>
                                                                      have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q9) _ q20 :); (Tropic.Lin.finish q5
                                                                      ({ base := 19, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Op.inv q5 2) (Tropic.fork q5 3 (fun h => 1 / 2)
                                                                      fun h => Tropic.Op.sub q5 q2 (1 / 2))) }) true q2 true (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro q5 _ 1 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 1))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                      (Tropic.Pack.spot (Nat.pow 19 2)) 1)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 3)))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.times (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 19 4))) 2))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q21) 1 (@Tropic.checked q5 _ _ 19 rfl rfl) q24 :) :);
                                                                      have q28 := (Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ q13 (Classical.byContradiction q26) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                                                                      have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q27 q1 q8 _ q28 q29 :); (Tropic.Mag.finish _ _ q30 :)
                                                                    exact Classical.byContradiction q31))]

end Console
end OAI.NumberTheory.EllipticRank.Geo
