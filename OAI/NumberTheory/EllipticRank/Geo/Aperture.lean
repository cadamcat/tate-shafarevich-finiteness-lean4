-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Geo.Lens
public import OAI.NumberTheory.EllipticRank.Geo.Strobe
public import OAI.NumberTheory.EllipticRank.SAM.Rig
public import OAI.NumberTheory.RankCircuits.HX.Quotient

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

abbrev Points (p : (fixed Stage)) : NSA.Obj := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Node (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
abbrev Fuels (p : (fixed Stage)) : NSA.Obj := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Flash (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)

/-- Zoom by a mask of nodes (reading node with phase set to zero). -/
def aperture {p : (fixed Stage)} (P : Window p) (l : IPred (Points p)) :
    Window p := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) × (Node (delta% (delta% ρ.1).2) → Prop)) (fun ρ => Scope (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => focus (delta% (delta% ρ.1).2) (delta% ρ.2))
      (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => Node (delta% (delta% ρ.1).2) → Prop) (IPred (Points p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2))
      (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
      (fixed Stage) Transfer.Prog.empty p) P) l) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                    (set_option backward.isDefEq.respectTransparency false in
                     let q7 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
                     have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q20 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Scope (q2 (q4.run i)))
                       (q6 : Rep q4.stage P q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Points p) _ (fun i => Node (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage)
                       (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ p q2 q3 q4))) :); have q9 := (Transfer.Prog.models_push _
                       (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q8 (@Transfer.tr_std q4.stage Type Prop) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q18 := (fun
                       (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Node (q2 (q4.run (q11.run i))) → Prop) (q13 : Rep q11.stage l q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2
                       (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q7 _ P _ (fun i => q5 (q11.run i)) q14
                       (Rep.reidx q6 q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Node ρ.1.2 → Prop) (IPred (Points p)) _ l _ q12 q15 q13 :); have q17 := (Transfer.Prog.fits _ (fun ρ => Scope ρ.1.1.2) (fun ρ =>
                       focus ρ.1.2 ρ.2) _ q7 _ q16 (@Transfer.Prog.rep_readType _ _ _ _ _ q14) :); (Transfer.doneBase q11.stage _ q17 :) :); (Transfer.discharge _ _ (IPred (Points p)) _ _ q10 q18 :) :);
                       have q21 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q21 :);
                       (Transfer.discharge _ _ _ _ _ q22 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q23 :)
                     exact Transfer.doneClose _ _ q25))

namespace Console

variable {p : (fixed Stage)} {V : C.Obj} (a : Console p V)

variable (P : Window p)

def zoom (l : IPred (Points p)) :=
  (a.view P).inc.preimage (a.view (aperture P l))

theorem legal_zoom : Legal (a.zoom P) := by unfold zoom; exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J) (legal_auto (Sub.obj (view a P)) J)) (legal_auto V J)) (legal_auto (Sub.inc
                                              (view a P)) J)) (Plot.app (legal_view a J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) × (Node ρ.1.2 → Prop)) (fun ρ => Scope ρ.1.1.2) (fun ρ => focus ρ.1.2 ρ.2)
  (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Node ρ.1.2 → Prop) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ =>
  Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) P) J) a_1)))

theorem zoom_image (l) :
    (a.view P).inc.image (a.zoom P l) = a.view (aperture P l) := by
  rw [zoom,Hom.image_preimage,Sub.inc_range]
  exact inf_eq_right.mpr (a.view_mono (by (suffices q0 : ∀ {p : Stage} (P : Scope p) (l : Node p → Prop) (i : Slot p), focus P l i → P i from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              let q7 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
                                              have q38 := fun (q15 : ShelfModel.Stage) => have q36 := (fun (q16 : ShelfModel.Sample → Stage) (q17 : Rep q15 p q16) => have q33 := (fun (q18 : Reidx q15) (q19 : (i : ShelfModel.Sample) → Scope
                                                (q16 (q18.run i))) (q20 : Rep q18.stage P q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Points p) _ (fun i => Node (q16 (q18.run i)))
                                                (@Transfer.Prog.models_empty q18.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q18.stage)
                                                (@Rep.reidx q15 _ _ p q16 q17 q18))) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q21
                                                (@Transfer.tr_std q18.stage Type Prop) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q31 := (fun (q24 : Reidx q18.stage)
                                                (q25 : (i : ShelfModel.Sample) → Node (q16 (q18.run (q24.run i))) → Prop) (q26 : Rep q24.stage l q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i =>
                                                q16 (q18.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q17 q18) q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q7 _ P _ (fun i => q19
                                                (q24.run i)) q27 (Rep.reidx q20 q24) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Node ρ.1.2 → Prop) (IPred (Points p)) _ l _ q25 q28 q26 :); have q30 := (Transfer.Prog.fits _
                                                (fun ρ => Scope ρ.1.1.2) (fun ρ => focus ρ.1.2 ρ.2) _ q7 _ q29 (@Transfer.Prog.rep_readType _ _ _ _ _ q27) :); (Transfer.doneBase q24.stage _ q30 :) :); (Transfer.discharge _ _ (IPred
                                                (Points p)) _ _ q23 q31 :) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q16 (@Transfer.Prog.models_empty q15) q17 :);
                                                have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q34 :); (Transfer.discharge _ _ _ _ _ q35 q33 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type Stage) q36 :)
                                              have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q49 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Scope (q2
                                                (q4.run i))) (q6 : Rep q4.stage P q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Points p) _ (fun i => Node (q2 (q4.run i)))
                                                (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q4.stage)
                                                (@Rep.reidx q1 _ _ p q2 q3 q4))) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q8
                                                (@Transfer.tr_std q4.stage Type Prop) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q47 := (fun (q11 : Reidx q4.stage)
                                                (q12 : (i : ShelfModel.Sample) → Node (q2 (q4.run (q11.run i))) → Prop) (q13 : Rep q11.stage l q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i =>
                                                q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _
                                                (@Transfer.Prog.models_push _ _ _ _ _ l _ q12 (@Transfer.Prog.models_push _ _ _ q7 _ P _ _ q14 (@Rep.reidx _ q7 _ P q5 q6 q11)) q13) :); have q40 := (@Transfer.Prog.models_push q11.stage
                                                ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (aperture P l) (fun i => ⟨PUnit.unit, q2 (q4.run
                                                (q11.run i))⟩) (fun i => focus (q5 (q11.run i)) (q12 i)) q14 q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q7 _ P _ (fun i => q5 (q11.run i)) q40
                                                (Rep.reidx q6 q11) :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.1.2), ρ.1.2 i → ρ.2 i) _ _ q41 :); have q45 := (fun (q43 : ShelfModel.Sample) => @q0 (q2 (q4.run
                                                (q11.run q43))) (q5 (q11.run q43)) (q12 q43) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q42 q45) :) :); (Transfer.discharge _ _ (IPred (Points p)) _ _ q10 q47 :) :);
                                                have q50 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                Scope ρ.2) _ _ q50 :); (Transfer.discharge _ _ _ _ _ q51 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q52 :)
                                              exact Transfer.doneClose _ _ q54); clear p a P zoom_image l; intro p P l); exact fun _ => And.left))

theorem zoom_dim (l) : (a.zoom P l).dim = (a.view (aperture P l)).dim := by
  rw [← zoom_image,(a.view P).inc_injective.dim_image]

open IPred

/-- Screen within window, using nodes as points. -/
def screen : SAM.Screen (Points p) (a.view P).obj where
  atSet := a.zoom P
  legal_atSet := a.legal_zoom _
  full := by
    have e : aperture P fullP = P := by
      (suffices q0 : ∀ {p : Stage} (P : Scope p), (focus P fun x => True) = P from (by
          set_option backward.isDefEq.respectTransparency false in
          let q7 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
          have q31 := fun (q8 : ShelfModel.Stage) => have q29 := (fun (q9 : ShelfModel.Sample → Stage) (q10 : Rep q8 p q9) => have q26 := (fun (q11 : Reidx q8) (q12 : (i : ShelfModel.Sample) → Scope (q9 (q11.run i)))
            (q13 : Rep q11.stage P q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Points p) _ (fun i => Node (q9 (q11.run i))) (@Transfer.Prog.models_empty q11.stage)
            (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q11.stage) (@Rep.reidx q8 _ _ p q9 q10 q11))) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
            (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q14 (@Transfer.tr_std q11.stage Type Prop) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q24 := (fun (q17 : Reidx q11.stage)
            (q18 : (i : ShelfModel.Sample) → Node (q9 (q11.run (q17.run i))) → Prop) (q19 : Rep q17.stage (I := IPred (Points p)) (α := fun (i : ShelfModel.Sample) => Node (q9 (q11.run (q17.run i))) → Prop) fullP q18) =>
            have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q9 (q11.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q10 q11) q17) :);
            have q21 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q7 _ P _ (fun i => q12 (q17.run i)) q20 (Rep.reidx q13 q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Node ρ.1.2 → Prop) (IPred
            (Points p)) _ fullP _ q18 q21 q19 :); have q23 := (Transfer.Prog.fits _ (fun ρ => Scope ρ.1.1.2) (fun ρ => focus ρ.1.2 ρ.2) _ q7 _ q22 (@Transfer.Prog.rep_readType _ _ _ _ _ q20) :); (Transfer.doneBase q17.stage _ q23 :) :);
            (Transfer.discharge _ _ (IPred (Points p)) _ _ q16 q24 :) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q9 (@Transfer.Prog.models_empty q8) q10 :); have q28 := (Transfer.Prog.rep_readType _
            (fun ρ => Scope ρ.2) _ _ q27 :); (Transfer.discharge _ _ _ _ _ q28 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type Stage) q29 :)
          have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q42 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Scope (q2 (q4.run i))) (q6 : Rep q4.stage P q5) =>
            have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Points p) _ (fun i => Node (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ p q2 q3 q4))) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@fullP._proof_1 (Points p)) _ q32 :);
            have q34 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
            Scope ρ.2) q7 _ P _ q5 q34 q6 :); have q36 := (@Transfer.Prog.models_push q4.stage ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Node ρ.1.2 → Prop) (IPred (Points p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage)
            (fun ρ => Scope ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) P) fullP (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) (fun i x => True) q35 q33 :);
            have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q31) _ q36 :); have q38 := (Transfer.tr_eq _ _ (aperture P fullP) _ _ _ q37 q6 :); have q40 := (fun (q39 : ShelfModel.Sample) => @q0 (q2 (q4.run q39))
            (q5 q39) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q38 q40) :) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q43 :); (Transfer.discharge _ _ _ _ _ q44 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q45 :)
          exact Transfer.doneClose _ _ q47); clear p a P screen; intro p P); funext; exact propext (and_iff_left trivial)
    rw [zoom,e]
    ext; simp
  empty := by
    have k : a.view (aperture P emptyP) = ⊥ :=
      a.view_bot (by (suffices q0 : ∀ {p : Stage} (P : Scope p) (i : Slot p), ¬focus P (fun x => False) i from (by
                         set_option backward.isDefEq.respectTransparency false in
                         let q7 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
                         have q32 := fun (q9 : ShelfModel.Stage) => have q30 := (fun (q10 : ShelfModel.Sample → Stage) (q11 : Rep q9 p q10) => have q27 := (fun (q12 : Reidx q9) (q13 : (i : ShelfModel.Sample) → Scope (q10 (q12.run i)))
                           (q14 : Rep q12.stage P q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Points p) _ (fun i => Node (q10 (q12.run i))) (@Transfer.Prog.models_empty q12.stage)
                           (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx q9 _ _ p q10 q11 q12))) :); have q16 := (Transfer.Prog.models_push _
                           (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q15 (@Transfer.tr_std q12.stage Type Prop) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :);
                           have q25 := (fun (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → Node (q10 (q12.run (q18.run i))) → Prop) (q20 : Rep q18.stage (I := IPred (Points p)) (α := fun (i : ShelfModel.Sample) => Node (q10
                           (q12.run (q18.run i))) → Prop) emptyP q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q10 (q12.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx
                           (Rep.reidx q11 q12) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q7 _ P _ (fun i => q13 (q18.run i)) q21 (Rep.reidx q14 q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
                           Node ρ.1.2 → Prop) (IPred (Points p)) _ emptyP _ q19 q22 q20 :); have q24 := (Transfer.Prog.fits _ (fun ρ => Scope ρ.1.1.2) (fun ρ => focus ρ.1.2 ρ.2) _ q7 _ q23 (@Transfer.Prog.rep_readType _ _ _ _ _ q21) :);
                           (Transfer.doneBase q18.stage _ q24 :) :); (Transfer.discharge _ _ (IPred (Points p)) _ _ q17 q25 :) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q10
                           (@Transfer.Prog.models_empty q9) q11 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q28 :); (Transfer.discharge _ _ _ _ _ q29 q27 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type Stage) q30 :)
                         have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q43 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Scope (q2 (q4.run i)))
                           (q6 : Rep q4.stage P q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                           have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Points p) _ (fun i => Node (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage)
                           (@Transfer.Prog.rep_readType _ _ _ _ _ q8) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@emptyP._proof_1 (Points p)) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
                           Scope ρ.2) q7 _ P _ q5 q8 q6 :); have q36 := (@Transfer.Prog.models_push q4.stage ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Node ρ.1.2 → Prop) (IPred (Points p)) (Transfer.Prog.push
                           ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) P) emptyP (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) (fun i x =>
                           False) q35 q34 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q36 :); have q38 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7
                           (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (aperture P emptyP) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => focus (q5 i) fun x => False) q8 q37 :);
                           have q39 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.2), ¬ρ.2 i) _ _ q38 :); have q41 := (fun (q40 : ShelfModel.Sample) => @q0 (q2 (q4.run q40)) (q5 q40) :); (Transfer.doneBase q4.stage _
                           (Transfer.finish _ _ q39 q41) :) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ =>
                           Scope ρ.2) _ _ q44 :); (Transfer.discharge _ _ _ _ _ q45 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q46 :)
                         exact Transfer.doneClose _ _ q48); clear p a P screen; intro p P); exact fun _ => And.right)
    rw [←Sub.dim_eq_zero, a.zoom_dim,k,Sub.dim_bot]
  cap {u v t} h := by
    have e : a.view (aperture P t) = a.view (aperture P u) ⊓ a.view (aperture P v) := by
      apply a.view_inf; (suffices q0 : ∀ {p : Stage} {t u v : Node p → Prop}, (∀ (i : Node p), t i ↔ u i ∧ v i) → ∀ (P : Scope p) (i : Slot p), focus P t i ↔ focus P u i ∧ focus P v i from (by
                            set_option backward.isDefEq.respectTransparency false in
                            let q4 := fixed Stage
                            let q5 := GermKit.U.standard Type
                            let q6 := Points p
                            let q10 := fixed Prop
                            let q16 := IPred q6
                            let q63 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p)
                            have q86 := fun (q64 : ShelfModel.Stage) => have q84 := (fun (q65 : ShelfModel.Sample → Stage) (q66 : Rep q64 p q65) => have q81 := (fun (q67 : Reidx q64) (q68 : (i : ShelfModel.Sample) → Scope (q65 (q67.run i)))
                              (q69 : Rep q67.stage P q68) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q6 _ (fun i => Node (q65 (q67.run i))) (@Transfer.Prog.models_empty q67.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                              (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q67.stage) (@Rep.reidx q64 q4 _ p q65 q66 q67))) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q10 _
                              (fun i => Prop) q70 (@Transfer.tr_std q67.stage Type Prop) :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q71 :); have q80 := (fun (q73 : Reidx q67.stage)
                              (q74 : (i : ShelfModel.Sample) → Node (q65 (q67.run (q73.run i))) → Prop) (q75 : Rep q73.stage t q74) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q65 (q67.run (q73.run i)))
                              (@Transfer.Prog.models_empty q73.stage) (Rep.reidx (Rep.reidx q66 q67) q73) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q63 _ P _ (fun i => q68 (q73.run i)) q76 (Rep.reidx q69 q73) :);
                              have q78 := (Transfer.Prog.models_push _ (fun ρ => Node ρ.1.2 → Prop) q16 _ t _ q74 q77 q75 :); have q79 := (Transfer.Prog.fits _ (fun ρ => Scope ρ.1.1.2) (fun ρ => focus ρ.1.2 ρ.2) _ q63 _ q78
                              (@Transfer.Prog.rep_readType _ _ _ _ _ q76) :); (Transfer.doneBase q73.stage _ q79 :) :); (Transfer.discharge _ _ q16 _ _ q72 q80 :) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q65
                              (@Transfer.Prog.models_empty q64) q66 :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q82 :); (Transfer.discharge _ _ _ _ _ q83 q81 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64 Type Stage) q84 :)
                            have q115 := fun (q93 : ShelfModel.Stage) => have q113 := (fun (q94 : ShelfModel.Sample → Stage) (q95 : Rep q93 p q94) => have q110 := (fun (q96 : Reidx q93) (q97 : (i : ShelfModel.Sample) → Scope (q94
                              (q96.run i))) (q98 : Rep q96.stage P q97) => have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q6 _ (fun i => Node (q94 (q96.run i))) (@Transfer.Prog.models_empty q96.stage)
                              (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q96.stage) (@Rep.reidx q93 q4 _ p q94 q95 q96))) :);
                              have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q10 _ (fun i => Prop) q99 (@Transfer.tr_std q96.stage Type Prop) :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q100 :);
                              have q109 := (fun (q102 : Reidx q96.stage) (q103 : (i : ShelfModel.Sample) → Node (q94 (q96.run (q102.run i))) → Prop) (q104 : Rep q102.stage u q103) => have q105 := (Transfer.Prog.models_push _ (fun ρ =>
                              Stage) q4 _ p _ (fun i => q94 (q96.run (q102.run i))) (@Transfer.Prog.models_empty q102.stage) (Rep.reidx (Rep.reidx q95 q96) q102) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q63 _ P _
                              (fun i => q97 (q102.run i)) q105 (Rep.reidx q98 q102) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Node ρ.1.2 → Prop) q16 _ u _ q103 q106 q104 :); have q108 := (Transfer.Prog.fits _ (fun ρ =>
                              Scope ρ.1.1.2) (fun ρ => focus ρ.1.2 ρ.2) _ q63 _ q107 (@Transfer.Prog.rep_readType _ _ _ _ _ q105) :); (Transfer.doneBase q102.stage _ q108 :) :); (Transfer.discharge _ _ q16 _ _ q101 q109 :) :);
                              have q111 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q94 (@Transfer.Prog.models_empty q93) q95 :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q111 :);
                              (Transfer.discharge _ _ _ _ _ q112 q110 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q93 Type Stage) q113 :)
                            have q141 := fun (q119 : ShelfModel.Stage) => have q139 := (fun (q120 : ShelfModel.Sample → Stage) (q121 : Rep q119 p q120) => have q136 := (fun (q122 : Reidx q119) (q123 : (i : ShelfModel.Sample) → Scope (q120
                              (q122.run i))) (q124 : Rep q122.stage P q123) => have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q6 _ (fun i => Node (q120 (q122.run i))) (@Transfer.Prog.models_empty q122.stage)
                              (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q122.stage) (@Rep.reidx q119 q4 _ p q120 q121 q122))) :);
                              have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q10 _ (fun i => Prop) q125 (@Transfer.tr_std q122.stage Type Prop) :); have q127 := (Transfer.Prog.rep_readType _ (fun ρ =>
                              ρ.1.2 → ρ.2) _ _ q126 :); have q135 := (fun (q128 : Reidx q122.stage) (q129 : (i : ShelfModel.Sample) → Node (q120 (q122.run (q128.run i))) → Prop) (q130 : Rep q128.stage v q129) =>
                              have q131 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q120 (q122.run (q128.run i))) (@Transfer.Prog.models_empty q128.stage) (Rep.reidx (Rep.reidx q121 q122) q128) :);
                              have q132 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q63 _ P _ (fun i => q123 (q128.run i)) q131 (Rep.reidx q124 q128) :); have q133 := (Transfer.Prog.models_push _ (fun ρ =>
                              Node ρ.1.2 → Prop) q16 _ v _ q129 q132 q130 :); have q134 := (Transfer.Prog.fits _ (fun ρ => Scope ρ.1.1.2) (fun ρ => focus ρ.1.2 ρ.2) _ q63 _ q133 (@Transfer.Prog.rep_readType _ _ _ _ _ q131) :);
                              (Transfer.doneBase q128.stage _ q134 :) :); (Transfer.discharge _ _ q16 _ _ q127 q135 :) :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q120 (@Transfer.Prog.models_empty q119) q121 :);
                              have q138 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q137 :); (Transfer.discharge _ _ _ _ _ q138 q136 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q119 Type Stage) q139 :)
                            have q158 := fun (q1 : ShelfModel.Stage) => have q156 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2
                              (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Node ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q6 _ (fun i => Node (q2 i))
                              (@Transfer.Prog.models_empty q1) q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q10 _ (fun i => Prop) q9 (@Transfer.tr_std q1 Type Prop) :); have q12 := (Transfer.Prog.rep_readType _
                              (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q155 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Node (q2 (q13.run i)) → Prop) (q15 : Rep q13.stage t q14) => have q17 := (Transfer.Prog.models_push _
                              (fun ρ => Type) q5 _ q6 _ (fun i => Node (q2 (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _
                              (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 q4 _ p q2 q3 q13))) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q10 _ (fun i => Prop) q17 (@Transfer.tr_std q13.stage Type Prop) :);
                              have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q154 := (fun (q20 : Reidx q13.stage) (q21 : (i : ShelfModel.Sample) → Node (q2 (q13.run (q20.run i))) → Prop)
                              (q22 : Rep q20.stage u q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q13.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx
                              (Rep.reidx q3 q13) q20) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Node ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q6 _ (fun i => Node (q2 (q13.run
                              (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q10 _ (fun i => Prop) q25 (@Transfer.tr_std q20.stage Type Prop) :);
                              have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q153 := (fun (q28 : Reidx q20.stage) (q29 : (i : ShelfModel.Sample) → Node (q2 (q13.run (q20.run (q28.run i)))) → Prop)
                              (q30 : Rep q28.stage v q29) => have q56 := (fun (q31 : NSA.Obj.El q6) (q32 : Reidx q28.stage) (q33 : (i : ShelfModel.Sample) → Node (q2 (q13.run (q20.run (q28.run (q32.run i))))))
                              (q34 : Rep q32.stage q31 q33) => have q35 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q20) q28) q32 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q13.run
                              (q20.run (q28.run (q32.run i))))) (@Transfer.Prog.models_empty q32.stage) q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Node ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
                              Type) q5 _ q6 _ (fun i => Node (q2 (q13.run (q20.run (q28.run (q32.run i)))))) (@Transfer.Prog.models_empty q32.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q10 _ (fun i =>
                              Prop) q38 (@Transfer.tr_std q32.stage Type Prop) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q6 q10) _ t _ (fun i => q14 (q20.run (q28.run (q32.run i)))) q39 (@Rep.reidx _ q16 _ t _
                              (@Rep.reidx _ q16 _ t _ (@Rep.reidx _ q16 _ t q14 q15 q20) q28) q32) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q6 _ q31 _ q33 q40 q34 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _
                              (@ieval._proof_1 q6 q10 t q31) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Prop) q10 _ (ieval t q31) _ (fun i => q14 (q20.run (q28.run (q32.run i))) (q33 i))
                              (@Transfer.Prog.models_empty q32.stage) q42 :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q6 q10) _ u _ (fun i =>
                              q21 (q28.run (q32.run i))) q39 (@Rep.reidx _ q16 _ u _ (@Rep.reidx _ q16 _ u q21 q22 q28) q32) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q6 _ q31 _ q33 q45 q34 :);
                              have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 q10 u q31) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Prop) q10 _ (ieval u q31) _ (fun i => q21 (q28.run (q32.run i)) (q33 i))
                              (@Transfer.Prog.models_empty q32.stage) q47 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q6 q10) _ v _ (fun i =>
                              q29 (q32.run i)) q39 (@Rep.reidx _ q16 _ v q29 q30 q32) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q6 _ q31 _ q33 q50 q34 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _
                              (@ieval._proof_1 q6 q10 v q31) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Prop) q10 _ (ieval v q31) _ (fun i => q29 (q32.run i) (q33 i)) (@Transfer.Prog.models_empty q32.stage) q52 :);
                              have q54 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q53 :); (Transfer.tr_iff (q31 ∈ t) _ _ _ q44 (Transfer.tr_and (q31 ∈ u) (q31 ∈ v) _ _ q49 q54) :) :); have q57 := (Transfer.tr_all _ _ (fun i =>
                              i ∈ t ↔ i ∈ u ∧ i ∈ v) (fun i i_1 => q14 (q20.run (q28.run i)) i_1 ↔ q21 (q28.run i) i_1 ∧ q29 i i_1) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _
                              (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx q3 q13) q20) q28))) q56 :); have q152 := (fun (q58 : Reidx q28.stage) (q59 : ∀ (i : ShelfModel.Sample) (i_1 : Node (q2 (q13.run
                              (q20.run (q28.run (q58.run i)))))), q14 (q20.run (q28.run (q58.run i))) i_1 ↔ q21 (q28.run (q58.run i)) i_1 ∧ q29 (q58.run i) i_1) => have q148 := (fun (q60 : Reidx q58.stage)
                              (q61 : (i : ShelfModel.Sample) → Scope (q2 (q13.run (q20.run (q28.run (q58.run (q60.run i))))))) (q62 : Rep q60.stage P q61) => have q87 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2
                              (q13.run (q20.run (q28.run (q58.run (q60.run i)))))) (@Transfer.Prog.models_empty q60.stage) (@Rep.reidx _ q4 _ p _ (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q20) q28) q58) q60) :);
                              have q88 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q63 _ P _ q61 q87 q62 :); have q89 := (Rep.reidx (@Rep.reidx _ q16 _ t _ (@Rep.reidx _ q16 _ t _
                              (@Rep.reidx _ q16 _ t q14 q15 q20) q28) q58) q60 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Node ρ.1.2 → Prop) q16 _ t _ (fun i => q14 (q20.run (q28.run (q58.run (q60.run i))))) q88 q89 :);
                              have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q86) _ q90 :); have q92 := (@Transfer.Prog.models_push q60.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q63
                              (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) (aperture P t) (fun i => ⟨PUnit.unit, q2 (q13.run (q20.run (q28.run (q58.run (q60.run i)))))⟩) (fun i => focus (q61 i) (q14 (q20.run
                              (q28.run (q58.run (q60.run i)))))) q87 q91 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Node ρ.1.2 → Prop) q16 _ u _ (fun i => q21 (q28.run (q58.run (q60.run i)))) q88 (@Rep.reidx _ q16 _ u _
                              (@Rep.reidx _ q16 _ u _ (@Rep.reidx _ q16 _ u q21 q22 q28) q58) q60) :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q115) _ q116 :);
                              have q118 := (@Transfer.Prog.models_push q60.stage ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Scope ρ.1.2) q63 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q63
                              (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) (aperture P t)) (aperture P u) (fun i => ⟨⟨PUnit.unit, q2 (q13.run (q20.run (q28.run (q58.run (q60.run i)))))⟩, focus (q61 i) (q14
                              (q20.run (q28.run (q58.run (q60.run i)))))⟩) (fun i => focus (q61 i) (q21 (q28.run (q58.run (q60.run i))))) q92 q117 :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q141) _
                              (@Transfer.Prog.models_push _ _ _ q16 _ v _ _ q88 (@Rep.reidx _ q16 _ v _ (@Rep.reidx _ q16 _ v q29 q30 q58) q60)) :); have q143 := (@Transfer.Prog.models_push q60.stage
                              ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) × Scope ρ.1.2) (fun ρ => Scope ρ.1.1.2) q63 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Scope ρ.1.2) q63 (Transfer.Prog.push
                              ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q63 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) (aperture P t)) (aperture P u)) (aperture P v) (fun i => ⟨⟨⟨PUnit.unit, q2 (q13.run
                              (q20.run (q28.run (q58.run (q60.run i)))))⟩, focus (q61 i) (q14 (q20.run (q28.run (q58.run (q60.run i)))))⟩, focus (q61 i) (q21 (q28.run (q58.run (q60.run i))))⟩) (fun i => focus (q61 i) (q29 (q58.run
                              (q60.run i)))) q118 q142 :); have q144 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.1.1.2), ρ.1.1.2 i ↔ ρ.1.2 i ∧ ρ.2 i) _ _ q143 :); have q146 := (fun (q145 : ShelfModel.Sample) => q0 (q59
                              (q60.run q145)) (q61 q145) :); (Transfer.doneBase q60.stage _ (Transfer.finish _ _ q144 q146) :) :); have q149 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q20) q28) q58 :);
                              have q150 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q13.run (q20.run (q28.run (q58.run i))))) (@Transfer.Prog.models_empty q58.stage) q149 :);
                              have q151 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q150 :); (Transfer.discharge _ _ _ _ _ q151 q148 :) :); (Transfer.dischargeProof _ _ _ h _ q57 q152 :) :);
                              (Transfer.discharge _ _ q16 _ _ q27 q153 :) :); (Transfer.discharge _ _ q16 _ _ q19 q154 :) :); (Transfer.discharge _ _ q16 _ _ q12 q155 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q156 :)
                            exact Transfer.doneClose _ _ q158); clear p a P screen u v t h; intro p t u v h P)
      intro i
      simp only [focus,h]
      tauto
    rw [zoom,e,Hom.preimage_inf]
    rfl
  cup {u v t} h := by
    have e : a.view (aperture P t) = a.view (aperture P u) ⊔ a.view (aperture P v) := by
      apply a.view_sup; (suffices q0 : ∀ {p : Stage} {t u v : Node p → Prop}, (∀ (i : Node p), t i ↔ u i ∨ v i) → ∀ (P : Scope p) (i : Slot p), focus P t i ↔ focus P u i ∨ focus P v i from (by
                            set_option backward.isDefEq.respectTransparency false in
                            let q4 := fixed Stage
                            let q5 := GermKit.U.standard Type
                            let q6 := Points p
                            let q10 := fixed Prop
                            let q16 := IPred q6
                            let q63 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p)
                            have q86 := fun (q64 : ShelfModel.Stage) => have q84 := (fun (q65 : ShelfModel.Sample → Stage) (q66 : Rep q64 p q65) => have q81 := (fun (q67 : Reidx q64) (q68 : (i : ShelfModel.Sample) → Scope (q65 (q67.run i)))
                              (q69 : Rep q67.stage P q68) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q6 _ (fun i => Node (q65 (q67.run i))) (@Transfer.Prog.models_empty q67.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                              (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q67.stage) (@Rep.reidx q64 q4 _ p q65 q66 q67))) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q10 _
                              (fun i => Prop) q70 (@Transfer.tr_std q67.stage Type Prop) :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q71 :); have q80 := (fun (q73 : Reidx q67.stage)
                              (q74 : (i : ShelfModel.Sample) → Node (q65 (q67.run (q73.run i))) → Prop) (q75 : Rep q73.stage t q74) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q65 (q67.run (q73.run i)))
                              (@Transfer.Prog.models_empty q73.stage) (Rep.reidx (Rep.reidx q66 q67) q73) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q63 _ P _ (fun i => q68 (q73.run i)) q76 (Rep.reidx q69 q73) :);
                              have q78 := (Transfer.Prog.models_push _ (fun ρ => Node ρ.1.2 → Prop) q16 _ t _ q74 q77 q75 :); have q79 := (Transfer.Prog.fits _ (fun ρ => Scope ρ.1.1.2) (fun ρ => focus ρ.1.2 ρ.2) _ q63 _ q78
                              (@Transfer.Prog.rep_readType _ _ _ _ _ q76) :); (Transfer.doneBase q73.stage _ q79 :) :); (Transfer.discharge _ _ q16 _ _ q72 q80 :) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q65
                              (@Transfer.Prog.models_empty q64) q66 :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q82 :); (Transfer.discharge _ _ _ _ _ q83 q81 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64 Type Stage) q84 :)
                            have q115 := fun (q93 : ShelfModel.Stage) => have q113 := (fun (q94 : ShelfModel.Sample → Stage) (q95 : Rep q93 p q94) => have q110 := (fun (q96 : Reidx q93) (q97 : (i : ShelfModel.Sample) → Scope (q94
                              (q96.run i))) (q98 : Rep q96.stage P q97) => have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q6 _ (fun i => Node (q94 (q96.run i))) (@Transfer.Prog.models_empty q96.stage)
                              (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q96.stage) (@Rep.reidx q93 q4 _ p q94 q95 q96))) :);
                              have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q10 _ (fun i => Prop) q99 (@Transfer.tr_std q96.stage Type Prop) :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q100 :);
                              have q109 := (fun (q102 : Reidx q96.stage) (q103 : (i : ShelfModel.Sample) → Node (q94 (q96.run (q102.run i))) → Prop) (q104 : Rep q102.stage u q103) => have q105 := (Transfer.Prog.models_push _ (fun ρ =>
                              Stage) q4 _ p _ (fun i => q94 (q96.run (q102.run i))) (@Transfer.Prog.models_empty q102.stage) (Rep.reidx (Rep.reidx q95 q96) q102) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q63 _ P _
                              (fun i => q97 (q102.run i)) q105 (Rep.reidx q98 q102) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Node ρ.1.2 → Prop) q16 _ u _ q103 q106 q104 :); have q108 := (Transfer.Prog.fits _ (fun ρ =>
                              Scope ρ.1.1.2) (fun ρ => focus ρ.1.2 ρ.2) _ q63 _ q107 (@Transfer.Prog.rep_readType _ _ _ _ _ q105) :); (Transfer.doneBase q102.stage _ q108 :) :); (Transfer.discharge _ _ q16 _ _ q101 q109 :) :);
                              have q111 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q94 (@Transfer.Prog.models_empty q93) q95 :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q111 :);
                              (Transfer.discharge _ _ _ _ _ q112 q110 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q93 Type Stage) q113 :)
                            have q141 := fun (q119 : ShelfModel.Stage) => have q139 := (fun (q120 : ShelfModel.Sample → Stage) (q121 : Rep q119 p q120) => have q136 := (fun (q122 : Reidx q119) (q123 : (i : ShelfModel.Sample) → Scope (q120
                              (q122.run i))) (q124 : Rep q122.stage P q123) => have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q6 _ (fun i => Node (q120 (q122.run i))) (@Transfer.Prog.models_empty q122.stage)
                              (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q122.stage) (@Rep.reidx q119 q4 _ p q120 q121 q122))) :);
                              have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q10 _ (fun i => Prop) q125 (@Transfer.tr_std q122.stage Type Prop) :); have q127 := (Transfer.Prog.rep_readType _ (fun ρ =>
                              ρ.1.2 → ρ.2) _ _ q126 :); have q135 := (fun (q128 : Reidx q122.stage) (q129 : (i : ShelfModel.Sample) → Node (q120 (q122.run (q128.run i))) → Prop) (q130 : Rep q128.stage v q129) =>
                              have q131 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q120 (q122.run (q128.run i))) (@Transfer.Prog.models_empty q128.stage) (Rep.reidx (Rep.reidx q121 q122) q128) :);
                              have q132 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q63 _ P _ (fun i => q123 (q128.run i)) q131 (Rep.reidx q124 q128) :); have q133 := (Transfer.Prog.models_push _ (fun ρ =>
                              Node ρ.1.2 → Prop) q16 _ v _ q129 q132 q130 :); have q134 := (Transfer.Prog.fits _ (fun ρ => Scope ρ.1.1.2) (fun ρ => focus ρ.1.2 ρ.2) _ q63 _ q133 (@Transfer.Prog.rep_readType _ _ _ _ _ q131) :);
                              (Transfer.doneBase q128.stage _ q134 :) :); (Transfer.discharge _ _ q16 _ _ q127 q135 :) :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q120 (@Transfer.Prog.models_empty q119) q121 :);
                              have q138 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q137 :); (Transfer.discharge _ _ _ _ _ q138 q136 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q119 Type Stage) q139 :)
                            have q158 := fun (q1 : ShelfModel.Stage) => have q156 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2
                              (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Node ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q6 _ (fun i => Node (q2 i))
                              (@Transfer.Prog.models_empty q1) q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q10 _ (fun i => Prop) q9 (@Transfer.tr_std q1 Type Prop) :); have q12 := (Transfer.Prog.rep_readType _
                              (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q155 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Node (q2 (q13.run i)) → Prop) (q15 : Rep q13.stage t q14) => have q17 := (Transfer.Prog.models_push _
                              (fun ρ => Type) q5 _ q6 _ (fun i => Node (q2 (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _
                              (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 q4 _ p q2 q3 q13))) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q10 _ (fun i => Prop) q17 (@Transfer.tr_std q13.stage Type Prop) :);
                              have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q154 := (fun (q20 : Reidx q13.stage) (q21 : (i : ShelfModel.Sample) → Node (q2 (q13.run (q20.run i))) → Prop)
                              (q22 : Rep q20.stage u q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q13.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx
                              (Rep.reidx q3 q13) q20) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Node ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q6 _ (fun i => Node (q2 (q13.run
                              (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q10 _ (fun i => Prop) q25 (@Transfer.tr_std q20.stage Type Prop) :);
                              have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q153 := (fun (q28 : Reidx q20.stage) (q29 : (i : ShelfModel.Sample) → Node (q2 (q13.run (q20.run (q28.run i)))) → Prop)
                              (q30 : Rep q28.stage v q29) => have q56 := (fun (q31 : NSA.Obj.El q6) (q32 : Reidx q28.stage) (q33 : (i : ShelfModel.Sample) → Node (q2 (q13.run (q20.run (q28.run (q32.run i))))))
                              (q34 : Rep q32.stage q31 q33) => have q35 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q20) q28) q32 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q13.run
                              (q20.run (q28.run (q32.run i))))) (@Transfer.Prog.models_empty q32.stage) q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Node ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
                              Type) q5 _ q6 _ (fun i => Node (q2 (q13.run (q20.run (q28.run (q32.run i)))))) (@Transfer.Prog.models_empty q32.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q10 _ (fun i =>
                              Prop) q38 (@Transfer.tr_std q32.stage Type Prop) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q6 q10) _ t _ (fun i => q14 (q20.run (q28.run (q32.run i)))) q39 (@Rep.reidx _ q16 _ t _
                              (@Rep.reidx _ q16 _ t _ (@Rep.reidx _ q16 _ t q14 q15 q20) q28) q32) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q6 _ q31 _ q33 q40 q34 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _
                              (@ieval._proof_1 q6 q10 t q31) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Prop) q10 _ (ieval t q31) _ (fun i => q14 (q20.run (q28.run (q32.run i))) (q33 i))
                              (@Transfer.Prog.models_empty q32.stage) q42 :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q6 q10) _ u _ (fun i =>
                              q21 (q28.run (q32.run i))) q39 (@Rep.reidx _ q16 _ u _ (@Rep.reidx _ q16 _ u q21 q22 q28) q32) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q6 _ q31 _ q33 q45 q34 :);
                              have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 q10 u q31) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Prop) q10 _ (ieval u q31) _ (fun i => q21 (q28.run (q32.run i)) (q33 i))
                              (@Transfer.Prog.models_empty q32.stage) q47 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q6 q10) _ v _ (fun i =>
                              q29 (q32.run i)) q39 (@Rep.reidx _ q16 _ v q29 q30 q32) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q6 _ q31 _ q33 q50 q34 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _
                              (@ieval._proof_1 q6 q10 v q31) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Prop) q10 _ (ieval v q31) _ (fun i => q29 (q32.run i) (q33 i)) (@Transfer.Prog.models_empty q32.stage) q52 :);
                              have q54 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q53 :); (Transfer.tr_iff (q31 ∈ t) _ _ _ q44 (Transfer.tr_or (q31 ∈ u) (q31 ∈ v) _ _ q49 q54) :) :); have q57 := (Transfer.tr_all _ _ (fun i =>
                              i ∈ t ↔ i ∈ u ∨ i ∈ v) (fun i i_1 => q14 (q20.run (q28.run i)) i_1 ↔ q21 (q28.run i) i_1 ∨ q29 i i_1) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _
                              (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx q3 q13) q20) q28))) q56 :); have q152 := (fun (q58 : Reidx q28.stage) (q59 : ∀ (i : ShelfModel.Sample) (i_1 : Node (q2 (q13.run
                              (q20.run (q28.run (q58.run i)))))), q14 (q20.run (q28.run (q58.run i))) i_1 ↔ q21 (q28.run (q58.run i)) i_1 ∨ q29 (q58.run i) i_1) => have q148 := (fun (q60 : Reidx q58.stage)
                              (q61 : (i : ShelfModel.Sample) → Scope (q2 (q13.run (q20.run (q28.run (q58.run (q60.run i))))))) (q62 : Rep q60.stage P q61) => have q87 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2
                              (q13.run (q20.run (q28.run (q58.run (q60.run i)))))) (@Transfer.Prog.models_empty q60.stage) (@Rep.reidx _ q4 _ p _ (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q20) q28) q58) q60) :);
                              have q88 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q63 _ P _ q61 q87 q62 :); have q89 := (Rep.reidx (@Rep.reidx _ q16 _ t _ (@Rep.reidx _ q16 _ t _
                              (@Rep.reidx _ q16 _ t q14 q15 q20) q28) q58) q60 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Node ρ.1.2 → Prop) q16 _ t _ (fun i => q14 (q20.run (q28.run (q58.run (q60.run i))))) q88 q89 :);
                              have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q86) _ q90 :); have q92 := (@Transfer.Prog.models_push q60.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q63
                              (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) (aperture P t) (fun i => ⟨PUnit.unit, q2 (q13.run (q20.run (q28.run (q58.run (q60.run i)))))⟩) (fun i => focus (q61 i) (q14 (q20.run
                              (q28.run (q58.run (q60.run i)))))) q87 q91 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Node ρ.1.2 → Prop) q16 _ u _ (fun i => q21 (q28.run (q58.run (q60.run i)))) q88 (@Rep.reidx _ q16 _ u _
                              (@Rep.reidx _ q16 _ u _ (@Rep.reidx _ q16 _ u q21 q22 q28) q58) q60) :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q115) _ q116 :);
                              have q118 := (@Transfer.Prog.models_push q60.stage ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Scope ρ.1.2) q63 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q63
                              (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) (aperture P t)) (aperture P u) (fun i => ⟨⟨PUnit.unit, q2 (q13.run (q20.run (q28.run (q58.run (q60.run i)))))⟩, focus (q61 i) (q14
                              (q20.run (q28.run (q58.run (q60.run i)))))⟩) (fun i => focus (q61 i) (q21 (q28.run (q58.run (q60.run i))))) q92 q117 :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q141) _
                              (@Transfer.Prog.models_push _ _ _ q16 _ v _ _ q88 (@Rep.reidx _ q16 _ v _ (@Rep.reidx _ q16 _ v q29 q30 q58) q60)) :); have q143 := (@Transfer.Prog.models_push q60.stage
                              ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) × Scope ρ.1.2) (fun ρ => Scope ρ.1.1.2) q63 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Scope ρ.1.2) q63 (Transfer.Prog.push
                              ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q63 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) (aperture P t)) (aperture P u)) (aperture P v) (fun i => ⟨⟨⟨PUnit.unit, q2 (q13.run
                              (q20.run (q28.run (q58.run (q60.run i)))))⟩, focus (q61 i) (q14 (q20.run (q28.run (q58.run (q60.run i)))))⟩, focus (q61 i) (q21 (q28.run (q58.run (q60.run i))))⟩) (fun i => focus (q61 i) (q29 (q58.run
                              (q60.run i)))) q118 q142 :); have q144 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.1.1.2), ρ.1.1.2 i ↔ ρ.1.2 i ∨ ρ.2 i) _ _ q143 :); have q146 := (fun (q145 : ShelfModel.Sample) => q0 (q59
                              (q60.run q145)) (q61 q145) :); (Transfer.doneBase q60.stage _ (Transfer.finish _ _ q144 q146) :) :); have q149 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q20) q28) q58 :);
                              have q150 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q13.run (q20.run (q28.run (q58.run i))))) (@Transfer.Prog.models_empty q58.stage) q149 :);
                              have q151 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q150 :); (Transfer.discharge _ _ _ _ _ q151 q148 :) :); (Transfer.dischargeProof _ _ _ h _ q57 q152 :) :);
                              (Transfer.discharge _ _ q16 _ _ q27 q153 :) :); (Transfer.discharge _ _ q16 _ _ q19 q154 :) :); (Transfer.discharge _ _ q16 _ _ q12 q155 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q156 :)
                            exact Transfer.doneClose _ _ q158); clear p a P screen u v t h; intro p t u v h P)
      intro i
      simp only [focus,h]
      tauto
    rw [← (a.view P).inc_injective.preimage_image (a.zoom P u ⊔ a.zoom P v),
      Hom.image_sup, zoom_image,zoom_image,←e]
    rfl

variable [track : Track p G]
open scoped Track SAM.Clock

def beat : SAM.Beat (meter p G) V where
  w := a.wave
  legal_w := a.legal_wave
  zero := a.wave_zero
  add := a.wave_add
  half := a.wave_half
  period := a.wave_period
  two_ker := a.odd

/-- Phase action restricted to rotating window. -/
def subBeat (h : (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => Rotates (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.readType
  ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p) P))) : SAM.Beat (meter p G) (a.view P).obj where
  w n := (a.wave n).subMap _ _ (a.wave_stable h n)
  legal_w := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_subMap J) (legal_auto V J)) (legal_auto V J)) (Plot.app (legal_wave a J) a_1)) (legal_auto (view a P) J))
                  (legal_auto (view a P) J)) (plot_proof fun i => wave_stable a h (x i))
  zero := by
    ext; apply (a.view P).inc_injective
    simp [a.wave_zero]
  add m n := by
    ext; apply (a.view P).inc_injective
    simp [a.wave_add]
  period n := by
    ext; apply (a.view P).inc_injective
    simp [a.wave_period]
  half := by
    ext; apply (a.view P).inc_injective
    simp [a.wave_half]
  two_ker := by
    apply bot_unique; rw [Sub.le_iff]
    intro x hx
    rw [Sub.mem_bot, ← Sub.inc_eq_zero, ← Sub.mem_bot, ← a.odd]
    rw [Hom.mem_ker,Hom.add_apply,Hom.id_apply] at hx ⊢
    rw [← Hom.apply_add,hx,Hom.apply_zero]

@[simp] theorem subBeat_inc (h n) (x : (a.view P).obj.El ⊤) :
    (a.view P).inc ((a.subBeat P h).w n x) = a.wave n ((a.view P).inc x) :=
  Hom.inc_subMap _ _ _ (a.wave_stable h n) _

theorem subBeat_stable (h l) : (a.subBeat P h).Stable (a.zoom P l) := by
  intro n
  rw [Hom.image_le_iff,zoom]
  simp only [Hom.mem_preimage,subBeat_inc]
  exact fun _ hx => Hom.map_mem
    (a.wave_stable (P:=aperture P l) (by (suffices q0 : ∀ {p : Stage} (P : Scope p), Rotates P → ∀ (l : Node p → Prop), Rotates (focus P l) from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             let q7 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
                                             have q43 := fun (q20 : ShelfModel.Stage) => have q41 := (fun (q21 : ShelfModel.Sample → Stage) (q22 : Rep q20 p q21) => have q38 := (fun (q23 : Reidx q20) (q24 : (i : ShelfModel.Sample) → Scope
                                               (q21 (q23.run i))) (q25 : Rep q23.stage P q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Points p) _ (fun i => Node (q21 (q23.run i)))
                                               (@Transfer.Prog.models_empty q23.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q23.stage)
                                               (@Rep.reidx q20 _ _ p q21 q22 q23))) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q26
                                               (@Transfer.tr_std q23.stage Type Prop) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q36 := (fun (q29 : Reidx q23.stage)
                                               (q30 : (i : ShelfModel.Sample) → Node (q21 (q23.run (q29.run i))) → Prop) (q31 : Rep q29.stage l q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i =>
                                               q21 (q23.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx q22 q23) q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q7 _ P _ (fun i => q24
                                               (q29.run i)) q32 (Rep.reidx q25 q29) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Node ρ.1.2 → Prop) (IPred (Points p)) _ l _ q30 q33 q31 :); have q35 := (Transfer.Prog.fits _
                                               (fun ρ => Scope ρ.1.1.2) (fun ρ => focus ρ.1.2 ρ.2) _ q7 _ q34 (@Transfer.Prog.rep_readType _ _ _ _ _ q32) :); (Transfer.doneBase q29.stage _ q35 :) :); (Transfer.discharge _ _ (IPred
                                               (Points p)) _ _ q28 q36 :) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q21 (@Transfer.Prog.models_empty q20) q22 :);
                                               have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q39 :); (Transfer.discharge _ _ _ _ _ q40 q38 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type Stage) q41 :)
                                             have q60 := fun (q1 : ShelfModel.Stage) => have q58 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q55 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Scope (q2
                                               (q4.run i))) (q6 : Rep q4.stage P q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                               (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q7 _ P _ q5 q8 q6 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => Rotates ρ.2) _ _ q9 :);
                                               have q54 := (fun (q11 : Reidx q4.stage) (q12 : ∀ (i : ShelfModel.Sample), Rotates (q5 (q11.run i))) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                               (Points p) _ (fun i => Node (q2 (q4.run (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _
                                               (@Transfer.Prog.models_empty q11.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx q3 q4) q11))) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
                                               (fun i => Prop) q13 (@Transfer.tr_std q11.stage Type Prop) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q52 := (fun (q16 : Reidx q11.stage)
                                               (q17 : (i : ShelfModel.Sample) → Node (q2 (q4.run (q11.run (q16.run i)))) → Prop) (q18 : Rep q16.stage l q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _
                                               (fun i => q2 (q4.run (q11.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q16) :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
                                               Scope ρ.2) q7 _ P _ (fun i => q5 (q11.run (q16.run i))) q19 (Rep.reidx (Rep.reidx q6 q11) q16) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Node ρ.1.2 → Prop) (IPred
                                               (Points p)) _ l _ q17 q44 q18 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q43) _ q45 :); have q47 := (@Transfer.Prog.models_push q16.stage
                                               ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (aperture P l) (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run
                                               (q16.run i)))⟩) (fun i => focus (q5 (q11.run (q16.run i))) (q17 i)) q19 q46 :); have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => Rotates ρ.2) _ _ q47 :); have q50 := (fun
                                               (q49 : ShelfModel.Sample) => q0 _ (q12 (q16.run q49)) (q17 q49) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q48 q50) :) :); (Transfer.discharge _ _ (IPred
                                               (Points p)) _ _ q15 q52 :) :); (Transfer.dischargeProof _ _ _ h _ q10 q54 :) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                               (@Transfer.Prog.models_empty q1) q3 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q56 :); (Transfer.discharge _ _ _ _ _ q57 q55 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q58 :)
                                             exact Transfer.doneClose _ _ q60); rename_i qc0; clear p a P track subBeat_stable h l qc0 hx; intro p P h l); exact h.focus _) n) hx

end Console
end OAI.NumberTheory.EllipticRank.Geo
