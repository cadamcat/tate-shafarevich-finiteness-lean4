-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Geo.Select
public import OAI.NumberTheory.EllipticRank.SAM.Spec
public import OAI.NumberTheory.EllipticRank.HX.Tel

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

open IPred

def oneSlice (r : Stories p) (j : Steps p) : Stories p :=
  Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe (delta% ρ.2)) × Step (delta% (delta% ρ.1).2)) (fun ρ => Recipe (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Recipe.slice (delta% (delta% ρ.1).2) (delta% ρ.2))
    (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe (delta% ρ.2)) (fun ρ => Step (delta% (delta% ρ.1).2)) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe (delta% ρ.2)) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) r) j)
    (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q7 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
       have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q18 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Recipe (q2 (q4.run i))) (q6 : Rep q4.stage r q5) =>
         have q15 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Step (q2 (q4.run (q8.run i)))) (q10 : Rep q8.stage j q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run
         (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q7 _ r _ (fun i => q5 (q8.run i)) q11 (Rep.reidx q6 q8) :);
         have q13 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2) (Steps p) _ j _ q9 q12 q10 :); have q14 := (Transfer.Prog.fits _ (fun ρ => Recipe ρ.1.1.2) (fun ρ => Recipe.slice ρ.1.2 ρ.2) _ q7 _ q13
         (@Transfer.Prog.rep_readType _ _ _ _ _ q11) :); (Transfer.doneBase q8.stage _ q14 :) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
         (Rep.reidx q3 q4) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q16 :); (Transfer.discharge _ _ _ _ _ q17 q15 :) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q19 :); (Transfer.discharge _ _ _ _ _ q20 q18 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q21 :)
       exact Transfer.doneClose _ _ q23))

private def cut (r : Stories p) (s : IPred (Steps p)) : Stories p :=
  Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe (delta% ρ.2)) × (Step (delta% (delta% ρ.1).2) → Prop)) (fun ρ => Recipe (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Recipe.filter (delta% (delta% ρ.1).2) fun y =>
    (delta% ρ.2) (Flash.step y)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe (delta% ρ.2)) (fun ρ => Step (delta% (delta% ρ.1).2) → Prop) (IPred (Steps p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe
    (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
    (fixed Stage) Transfer.Prog.empty p) r) s) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q7 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
       have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q20 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Recipe (q2 (q4.run i))) (q6 : Rep q4.stage r q5) =>
         have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Steps p) _ (fun i => Step (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ p q2 q3 q4))) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
         (fun i => Prop) q8 (@Transfer.tr_std q4.stage Type Prop) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q18 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Step (q2 (q4.run
         (q11.run i))) → Prop) (q13 : Rep q11.stage s q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx
         (Rep.reidx q3 q4) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q7 _ r _ (fun i => q5 (q11.run i)) q14 (Rep.reidx q6 q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2 → Prop) (IPred
         (Steps p)) _ s _ q12 q15 q13 :); have q17 := (Transfer.Prog.fits _ (fun ρ => Recipe ρ.1.1.2) (fun ρ => Recipe.filter ρ.1.2 fun y => ρ.2 (Flash.step y)) _ q7 _ q16 (@Transfer.Prog.rep_readType _ _ _ _ _ q14) :);
         (Transfer.doneBase q11.stage _ q17 :) :); (Transfer.discharge _ _ (IPred (Steps p)) _ _ q10 q18 :) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q21 :); (Transfer.discharge _ _ _ _ _ q22 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q23 :)
       exact Transfer.doneClose _ _ q25))

/-- Sum of slices: contribution for step j comes from its labels,
here acting on f. -/
theorem split_run (r : Stories p) (f : Steps p) [G.Small (Steps p)] :
    a.run r f = ∑ₕ j, a.run (oneSlice r j) f := by
  have e := Hom.sum_of_steps (hu := by exact fun I => plot_fun fun J r_1 x a_1 => Plot.app (Plot.app (legal_run a J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × (Step ρ.1.2 → Prop)) (fun ρ => Recipe ρ.1.1.2)
                                         (fun ρ => Recipe.filter ρ.1.2 fun y => ρ.2 (Flash.step y)) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2 → Prop) (legal_auto (Transfer.Prog.push
                                         ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                                         (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) r) J) a_1))) (legal_auto f J))
    (hf := by exact fun I => plot_fun fun J r_1 x a_1 => Plot.app (Plot.app (legal_run a J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Recipe ρ.1.1.2) (fun ρ => Recipe.slice ρ.1.2 ρ.2)
                (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage)
                (fun ρ => Recipe ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) r) J) a_1))) (legal_auto f J))
    (fun s => a.run (cut r s) f)
    (fun j => a.run (oneSlice r j) f)
    (fun s j h => a.run_add f (by
      (suffices q0 : ∀ {p : Stage} (s : Step p → Prop) (j : Step p), ¬s j → ∀ (r : Recipe p) (f : Step p), Recipe.table (Recipe.filter r fun y => (fun j_1 => j_1 = j ∨ s j_1) (Flash.step y)) f = Recipe.table
         (Recipe.slice r j) f + Recipe.table (Recipe.filter r fun y => s (Flash.step y)) f from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := fixed Stage
          let q5 := GermKit.U.standard Type
          let q14 := IPred (Steps p)
          let q32 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p)
          have q61 := fun (q39 : ShelfModel.Stage) => have q59 := (fun (q40 : ShelfModel.Sample → Stage) (q41 : Rep q39 p q40) => have q56 := (fun (q42 : Reidx q39) (q43 : (i : ShelfModel.Sample) → Recipe (q40 (q42.run i)))
            (q44 : Rep q42.stage r q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Steps p) _ (fun i => Step (q40 (q42.run i))) (@Transfer.Prog.models_empty q42.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx q39 q4 _ p q40 q41 q42))) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed Prop) _ (fun i =>
            Prop) q45 (@Transfer.tr_std q42.stage Type Prop) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :); have q55 := (fun (q48 : Reidx q42.stage) (q49 : (i : ShelfModel.Sample) → Step (q40 (q42.run
            (q48.run i))) → Prop) (q50 : Rep q48.stage (plus j s) q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q40 (q42.run (q48.run i))) (@Transfer.Prog.models_empty q48.stage) (Rep.reidx
            (Rep.reidx q41 q42) q48) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q32 _ r _ (fun i => q43 (q48.run i)) q51 (Rep.reidx q44 q48) :); have q53 := (Transfer.Prog.models_push _ (fun ρ =>
            Step ρ.1.2 → Prop) q14 _ (plus j s) _ q49 q52 q50 :); have q54 := (Transfer.Prog.fits _ (fun ρ => Recipe ρ.1.1.2) (fun ρ => Recipe.filter ρ.1.2 fun y => ρ.2 (Flash.step y)) _ q32 _ q53
            (@Transfer.Prog.rep_readType _ _ _ _ _ q51) :); (Transfer.doneBase q48.stage _ q54 :) :); (Transfer.discharge _ _ q14 _ _ q47 q55 :) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q40
            (@Transfer.Prog.models_empty q39) q41 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q57 :); (Transfer.discharge _ _ _ _ _ q58 q56 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 Type Stage) q59 :)
          have q93 := fun (q72 : ShelfModel.Stage) => have q91 := (fun (q73 : ShelfModel.Sample → Stage) (q74 : Rep q72 p q73) => have q88 := (fun (q75 : Reidx q72) (q76 : (i : ShelfModel.Sample) → Recipe (q73 (q75.run i)))
            (q77 : Rep q75.stage r q76) => have q85 := (fun (q78 : Reidx q75.stage) (q79 : (i : ShelfModel.Sample) → Step (q73 (q75.run (q78.run i)))) (q80 : Rep q78.stage j q79) => have q81 := (Transfer.Prog.models_push _ (fun ρ =>
            Stage) q4 _ p _ (fun i => q73 (q75.run (q78.run i))) (@Transfer.Prog.models_empty q78.stage) (Rep.reidx (Rep.reidx q74 q75) q78) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q32 _ r _ (fun i => q76
            (q78.run i)) q81 (Rep.reidx q77 q78) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2) (Steps p) _ j _ q79 q82 q80 :); have q84 := (Transfer.Prog.fits _ (fun ρ => Recipe ρ.1.1.2) (fun ρ =>
            Recipe.slice ρ.1.2 ρ.2) _ q32 _ q83 (@Transfer.Prog.rep_readType _ _ _ _ _ q81) :); (Transfer.doneBase q78.stage _ q84 :) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q73 (q75.run i))
            (@Transfer.Prog.models_empty q75.stage) (Rep.reidx q74 q75) :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q86 :); (Transfer.discharge _ _ _ _ _ q87 q85 :) :); have q89 := (Transfer.Prog.models_push _
            (fun ρ => Stage) q4 _ p _ q73 (@Transfer.Prog.models_empty q72) q74 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q89 :); (Transfer.discharge _ _ _ _ _ q90 q88 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q72 Type Stage) q91 :)
          have q119 := fun (q97 : ShelfModel.Stage) => have q117 := (fun (q98 : ShelfModel.Sample → Stage) (q99 : Rep q97 p q98) => have q114 := (fun (q100 : Reidx q97) (q101 : (i : ShelfModel.Sample) → Recipe (q98 (q100.run i)))
            (q102 : Rep q100.stage r q101) => have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Steps p) _ (fun i => Step (q98 (q100.run i))) (@Transfer.Prog.models_empty q100.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q100.stage) (@Rep.reidx q97 q4 _ p q98 q99 q100))) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed Prop) _ (fun i =>
            Prop) q103 (@Transfer.tr_std q100.stage Type Prop) :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q104 :); have q113 := (fun (q106 : Reidx q100.stage) (q107 : (i : ShelfModel.Sample) → Step (q98
            (q100.run (q106.run i))) → Prop) (q108 : Rep q106.stage s q107) => have q109 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q98 (q100.run (q106.run i))) (@Transfer.Prog.models_empty q106.stage) (Rep.reidx
            (Rep.reidx q99 q100) q106) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q32 _ r _ (fun i => q101 (q106.run i)) q109 (Rep.reidx q102 q106) :); have q111 := (Transfer.Prog.models_push _ (fun ρ =>
            Step ρ.1.2 → Prop) q14 _ s _ q107 q110 q108 :); have q112 := (Transfer.Prog.fits _ (fun ρ => Recipe ρ.1.1.2) (fun ρ => Recipe.filter ρ.1.2 fun y => ρ.2 (Flash.step y)) _ q32 _ q111
            (@Transfer.Prog.rep_readType _ _ _ _ _ q109) :); (Transfer.doneBase q106.stage _ q112 :) :); (Transfer.discharge _ _ q14 _ _ q105 q113 :) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q98
            (@Transfer.Prog.models_empty q97) q99 :); have q116 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q115 :); (Transfer.discharge _ _ _ _ _ q116 q114 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q97 Type Stage) q117 :)
          have q140 := fun (q1 : ShelfModel.Stage) => have q138 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Steps p) _ (fun i => Step (q2 i)) (@Transfer.Prog.models_empty q1) q7 :);
            have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed Prop) _ (fun i => Prop) q8 (@Transfer.tr_std q1 Type Prop) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q137 := (fun
            (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Step (q2 (q11.run i)) → Prop) (q13 : Rep q11.stage s q12) => have q134 := (fun (q15 : Reidx q11.stage) (q16 : (i : ShelfModel.Sample) → Step (q2 (q11.run (q15.run i))))
            (q17 : Rep q15.stage j q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q11.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q11) q15) :);
            have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Steps p) _ (fun i => Step (q2 (q11.run (q15.run i))))
            (@Transfer.Prog.models_empty q15.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed Prop) _ (fun i => Prop) q20 (@Transfer.tr_std q15.stage Type Prop) :); have q22 := (Transfer.Prog.models_push _
            (fun ρ => ρ.1.2 → ρ.2) (Arr (Steps p) (fixed Prop)) _ s _ (fun i => q12 (q15.run i)) q21 (Rep.reidx q13 q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Steps p) _ j _ q16 q22 q17 :);
            have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Steps p) (fixed Prop) s j) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval s j) _ (fun i => q12 (q15.run i) (q16 i))
            (@Transfer.Prog.models_empty q15.stage) q24 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q25 :); have q132 := (fun (q27 : Reidx q15.stage) (q28 : ∀ (i : ShelfModel.Sample), ¬q12 (q15.run (q27.run i)) (q16
            (q27.run i))) => have q129 := (fun (q29 : Reidx q27.stage) (q30 : (i : ShelfModel.Sample) → Recipe (q2 (q11.run (q15.run (q27.run (q29.run i)))))) (q31 : Rep q29.stage r q30) => have q33 := (Rep.reidx (Rep.reidx (Rep.reidx
            (Rep.reidx q3 q11) q15) q27) q29 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q11.run (q15.run (q27.run (q29.run i))))) (@Transfer.Prog.models_empty q29.stage) q33 :);
            have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q34 :); have q128 := (fun (q36 : Reidx q29.stage) (q37 : (i : ShelfModel.Sample) → Step (q2 (q11.run (q15.run (q27.run (q29.run (q36.run i)))))))
            (q38 : Rep q36.stage f q37) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Steps p) _ (fun i => Step (q2 (q11.run (q15.run (q27.run (q29.run (q36.run i))))))) (@Transfer.Prog.models_empty q36.stage)
            (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ q4 _ p _ q33 q36))) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.2)
            (Steps p) _ j _ (fun i => q16 (q27.run (q29.run (q36.run i)))) q62 (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j q16 q17 q27) q29) q36) :); have q64 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.1.2 → Prop) q14 _ s _ (fun i => q12 (q15.run (q27.run (q29.run (q36.run i))))) q63 (@Rep.reidx _ q14 _ s _ (@Rep.reidx _ q14 _ s _ (@Rep.reidx _ q14 _ s _ (Rep.reidx q13 q15) q27) q29) q36) :);
            have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@plus._proof_1 (Steps p) j s) _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q11.run (q15.run (q27.run (q29.run (q36.run i))))))
            (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ q4 _ p _ q33 q36) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q32 _ r _ (fun i => q30 (q36.run i)) q66 (Rep.reidx q31 q36) :);
            have q68 := (@Transfer.Prog.models_push q36.stage ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2 → Prop) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q32
            (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) r) (plus j s) (fun i => ⟨⟨PUnit.unit, q2 (q11.run (q15.run (q27.run (q29.run (q36.run i)))))⟩, q30 (q36.run i)⟩) (fun i j => j = q16 (q27.run (q29.run
            (q36.run i))) ∨ q12 (q15.run (q27.run (q29.run (q36.run i)))) j) q67 q65 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q61) _ q68 :); have q70 := (@Transfer.Prog.models_push q36.stage
            ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q32 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) (cut r (plus j s)) (fun i => ⟨PUnit.unit, q2 (q11.run (q15.run (q27.run (q29.run (q36.run i)))))⟩)
            (fun i => Recipe.filter (q30 (q36.run i)) fun y => Flash.step y = q16 (q27.run (q29.run (q36.run i))) ∨ q12 (q15.run (q27.run (q29.run (q36.run i)))) (Flash.step y)) q66 q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ =>
            Step ρ.1.2) (Steps p) _ f _ q37 q70 q38 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2) (Steps p) _ j _ (fun i => q16 (q27.run (q29.run (q36.run i)))) q67 (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j _
            (@Rep.reidx _ _ _ j q16 q17 q27) q29) q36) :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q93) _ q94 :); have q96 := (@Transfer.Prog.models_push q36.stage
            ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Recipe ρ.1.1.2) q32 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push
            ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q32 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) (cut r (plus j s))) f) (oneSlice r j) (fun i => ⟨⟨⟨PUnit.unit, q2 (q11.run (q15.run (q27.run (q29.run
            (q36.run i)))))⟩, Recipe.filter (q30 (q36.run i)) fun y => Flash.step y = q16 (q27.run (q29.run (q36.run i))) ∨ q12 (q15.run (q27.run (q29.run (q36.run i)))) (Flash.step y)⟩, q37 i⟩) (fun i => Recipe.slice (q30 (q36.run i)) (q16
            (q27.run (q29.run (q36.run i))))) q71 q95 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2 → Prop) q14 _ s _ (fun i => q12 (q15.run (q27.run (q29.run (q36.run i))))) q67 (@Rep.reidx _ q14 _ s _
            (@Rep.reidx _ q14 _ s _ (@Rep.reidx _ q14 _ s _ (Rep.reidx q13 q15) q27) q29) q36) :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q119) _ q120 :); have q122 := (@Transfer.Prog.models_push q36.stage
            ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) × Recipe ρ.1.1.2) (fun ρ => Recipe ρ.1.1.1.2) q32 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ =>
            Recipe ρ.1.1.2) q32 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q32 (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Stage) q4 Transfer.Prog.empty p) (cut r (plus j s))) f) (oneSlice r j)) (cut r s) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q11.run (q15.run (q27.run (q29.run (q36.run i)))))⟩, Recipe.filter (q30 (q36.run i)) fun y => Flash.step y = q16
            (q27.run (q29.run (q36.run i))) ∨ q12 (q15.run (q27.run (q29.run (q36.run i)))) (Flash.step y)⟩, q37 i⟩, Recipe.slice (q30 (q36.run i)) (q16 (q27.run (q29.run (q36.run i))))⟩) (fun i => Recipe.filter (q30 (q36.run i)) fun y =>
            q12 (q15.run (q27.run (q29.run (q36.run i)))) (Flash.step y)) q96 q121 :); have q123 := (Transfer.Prog.tr_readProp _ (fun ρ => Recipe.table ρ.1.1.1.2 ρ.1.1.2 = Recipe.table ρ.1.2 ρ.1.1.2 + Recipe.table ρ.2 ρ.1.1.2) _ _ q122 :);
            have q126 := (fun (q124 : ShelfModel.Sample) => q0 _ _ (q28 (q29.run (q36.run q124))) (q30 (q36.run q124)) (q37 q124) :); (Transfer.doneBase q36.stage _ (Transfer.finish _ _ q123 q126) :) :);
            (Transfer.discharge _ _ _ _ _ q35 q128 :) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q11.run (q15.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx
            (Rep.reidx q3 q11) q15) q27) :); have q131 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q130 :); (Transfer.discharge _ _ _ _ _ q131 q129 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not
            (j ∈ s) _ q26) q132 :) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q136 := (Transfer.Prog.rep_readType _
            (fun ρ => Step ρ.2) _ _ q135 :); (Transfer.discharge _ _ _ _ _ q136 q134 :) :); (Transfer.discharge _ _ q14 _ _ q10 q137 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q138 :)
          exact Transfer.doneClose _ _ q140); rename_i qc0; clear p a split_run r f qc0 s j h; intro p s j h r f)
      unfold Recipe.slice
      apply Recipe.plus (e:=fun _ => Iff.rfl)
      intro y E
      exact E.symm ▸ h))
  have z : a.run (cut r emptyP) f = 0 :=
    a.play_zero (by (suffices q0 : ∀ {x11 : Stage}, ∀ (x12 : Recipe x11), ∀ (x13 : Step x11), @Eq (Gates x11) (Recipe.table (Recipe.filter x12 fun y => (fun x => False) (Flash.step y)) x13) 0 from (by
                        set_option backward.isDefEq.respectTransparency false in
                        let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                        let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q7
                        let q15 := cut r emptyP
                        have q41 := fun (q16 : ShelfModel.Stage) => have q39 := (fun (q17 : ShelfModel.Sample → Stage) (q18 : Rep q16 p q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q17
                          (@Transfer.Prog.models_empty q16) q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q19 :); have q38 := (fun (q21 : Reidx q16) (q22 : (i : ShelfModel.Sample) → Recipe (q17 (q21.run i)))
                          (q23 : Rep q21.stage r q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q17 (q21.run i)) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q18 q21) :);
                          have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Steps p) _ (fun i => Step (q17 (q21.run i)))
                          (@Transfer.Prog.models_empty q21.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q26 (@Transfer.tr_std q21.stage Type Prop) :);
                          have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q36 := (fun (q29 : Reidx q21.stage) (q30 : (i : ShelfModel.Sample) → Step (q17 (q21.run (q29.run i))) → Prop) (q31 : Rep q29.stage
                          (I := IPred (Steps p)) (α := fun (i : ShelfModel.Sample) => Step (q17 (q21.run (q29.run i))) → Prop) emptyP q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q17
                          (q21.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx q18 q21) q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q8 _ r _ (fun i => q22 (q29.run i)) q32
                          (Rep.reidx q23 q29) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2 → Prop) (IPred (Steps p)) _ emptyP _ q30 q33 q31 :); have q35 := (Transfer.Prog.fits _ (fun ρ => Recipe ρ.1.1.2) (fun ρ =>
                          Recipe.filter ρ.1.2 fun y => ρ.2 (Flash.step y)) _ q8 _ q34 (@Transfer.Prog.rep_readType _ _ _ q7 _ q32) :); (Transfer.doneBase q29.stage _ q35 :) :); (Transfer.discharge _ _ (IPred (Steps p)) _ _ q28 q36 :) :);
                          (Transfer.discharge _ _ _ _ _ q20 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type Stage) q39 :)
                        let q50 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
                        have q51 := @run._proof_1 p q15 f
                        have q64 := fun (q1 : ShelfModel.Stage) => have q62 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q59 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Recipe (q2 (q4.run i)))
                          (q6 : Rep q4.stage r q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                          have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q9 :); have q58 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Step (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage f q12) =>
                          have q14 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :);
                          have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Steps p) _ (fun i => Step (q2 (q4.run (q11.run i)))) (@Transfer.Prog.models_empty q11.stage)
                          (@Transfer.Prog.rep_readType _ _ _ q7 _ q14) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@emptyP._proof_1 (Steps p)) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q8 _ r _
                          (fun i => q5 (q11.run i)) q14 (Rep.reidx q6 q11) :); have q45 := (@Transfer.Prog.models_push q11.stage ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2 → Prop) (IPred (Steps p)) (Transfer.Prog.push
                          ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q8 q7 r) emptyP (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run i))⟩, q5 (q11.run i)⟩) (fun i x => False) q44 q43 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _
                          (Transfer.doneClose _ _ q41) _ q45 :); have q47 := (@Transfer.Prog.models_push q11.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q8 q7 q15 (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run i))⟩) (fun i =>
                          Recipe.filter (q5 (q11.run i)) fun y => False) q14 q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2) (Steps p) _ f _ q12 q47 q13 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _
                          (@run._proof_1 p q15 f) _ q48 :); have q52 := (@Transfer.Prog.models_push q11.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q50 q7 (Transfer.Prog.read
                          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2)
                          (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q8 q7 q15) f) q50 q51) (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run i))⟩) (fun i => Recipe.table (Recipe.filter (q5
                          (q11.run i)) fun y => False) (q12 i)) q14 q49 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 = 0) _ _ q52 :); have q56 := (fun (q54 : ShelfModel.Sample) => @q0 (q2 (q4.run (q11.run q54))) (q5
                          (q11.run q54)) (q12 q54) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q53 q56) :) :); (Transfer.discharge _ _ _ _ _ q10 q58 :) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                          (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q60 :); (Transfer.discharge _ _ _ _ _ q61 q59 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q62 :)
                        exact Transfer.doneClose _ _ q64); rename_i qc0; clear p a split_run r f qc0 e; intro p r f); exact Recipe.empty ..)
  rw [← a.run_congr f (r:=cut r fullP) (t:=r) (by (suffices q0 : ∀ {p : Stage} (r : Recipe p), (Recipe.filter r fun y => (fun x => True) (Flash.step y)) = r from (by
                                                      set_option backward.isDefEq.respectTransparency false in
                                                      let q7 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
                                                      have q32 := fun (q9 : ShelfModel.Stage) => have q30 := (fun (q10 : ShelfModel.Sample → Stage) (q11 : Rep q9 p q10) => have q27 := (fun (q12 : Reidx q9)
                                                        (q13 : (i : ShelfModel.Sample) → Recipe (q10 (q12.run i))) (q14 : Rep q12.stage r q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                        (Steps p) _ (fun i => Step (q10 (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _
                                                        (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx q9 _ _ p q10 q11 q12))) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
                                                        (fun i => Prop) q15 (@Transfer.tr_std q12.stage Type Prop) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q25 := (fun (q18 : Reidx q12.stage)
                                                        (q19 : (i : ShelfModel.Sample) → Step (q10 (q12.run (q18.run i))) → Prop) (q20 : Rep q18.stage (I := IPred (Steps p)) (α := fun (i : ShelfModel.Sample) => Step (q10 (q12.run
                                                        (q18.run i))) → Prop) fullP q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q10 (q12.run (q18.run i)))
                                                        (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q11 q12) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q7 _ r _ (fun i => q13 (q18.run i)) q21
                                                        (Rep.reidx q14 q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2 → Prop) (IPred (Steps p)) _ fullP _ q19 q22 q20 :); have q24 := (Transfer.Prog.fits _ (fun ρ =>
                                                        Recipe ρ.1.1.2) (fun ρ => Recipe.filter ρ.1.2 fun y => ρ.2 (Flash.step y)) _ q7 _ q23 (@Transfer.Prog.rep_readType _ _ _ _ _ q21) :); (Transfer.doneBase q18.stage _ q24 :) :);
                                                        (Transfer.discharge _ _ (IPred (Steps p)) _ _ q17 q25 :) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q10 (@Transfer.Prog.models_empty q9) q11 :);
                                                        have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q28 :); (Transfer.discharge _ _ _ _ _ q29 q27 :) :);
                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type Stage) q30 :)
                                                      have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q44 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Recipe
                                                        (q2 (q4.run i))) (q6 : Rep q4.stage r q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i))
                                                        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Steps p) _ (fun i => Step (q2
                                                        (q4.run i))) (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q8) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@fullP._proof_1 (Steps p)) _ q33 :);
                                                        have q35 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q7 _ r _ q5 q8 q6 :); have q36 := (@Transfer.Prog.models_push q4.stage ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2)
                                                        (fun ρ => Step ρ.1.2 → Prop) (IPred (Steps p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                                                        (fixed Stage) Transfer.Prog.empty p) r) fullP (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) (fun i x => True) q35 q34 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
                                                        (Transfer.doneClose _ _ q32) _ q36 :); have q38 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                        Stage) (fixed Stage) Transfer.Prog.empty p) (cut r fullP) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Recipe.filter (q5 i) fun y => True) q8 q37 :);
                                                        have q39 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.1.2) q7 _ r _ q5 q38 q6 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 = ρ.2) _ _ q39 :); have q42 := (fun
                                                        (q41 : ShelfModel.Sample) => @q0 (q2 (q4.run q41)) (q5 q41) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q40 q42) :) :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q45 :);
                                                        (Transfer.discharge _ _ _ _ _ q46 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q47 :)
                                                      exact Transfer.doneClose _ _ q49); rename_i qc0; clear p a split_run r f qc0 e z; intro p r); exact r.full),e,z,add_zero]

def num (p : (fixed Stage)) : Steps p ⟶ᵢ fixed ℕ :=
  Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Step (delta% ρ.2) → ℕ) (fun ρ f => (DFunLike.coe (Fintype.equivFin (Step (delta% ρ.2))) f).val) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
    (Arr (Steps p) (fixed ℕ)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q11 := fun (q1 : ShelfModel.Stage) => have q9 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Steps p) _ (fun i => Step (q2 i)) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ q4) :);
         have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q5 (@Transfer.tr_std q1 Type ℕ) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :);
         have q8 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2 → ℕ) (fun ρ f => (DFunLike.coe (Fintype.equivFin (Step ρ.2)) f).val) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
         (fixed Stage) Transfer.Prog.empty p) (Arr (Steps p) (fixed ℕ)) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q7 :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q9 :)
       exact Transfer.doneClose _ _ q11))

theorem num_inj (i j : Steps p) : num p i = num p j → i = j := by
  (suffices q0 : ∀ {p : Stage} (i j : Step p), (fun f => (DFunLike.coe (Fintype.equivFin (Step p)) f).val) i = (fun f => (DFunLike.coe (Fintype.equivFin (Step p)) f).val) j → i = j from (by
      set_option backward.isDefEq.respectTransparency false in
      have q24 := fun (q14 : ShelfModel.Stage) => have q22 := (fun (q15 : ShelfModel.Sample → Stage) (q16 : Rep q14 p q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q15
        (@Transfer.Prog.models_empty q14) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Steps p) _ (fun i => Step (q15 i)) (@Transfer.Prog.models_empty q14)
        (@Transfer.Prog.rep_readType q14 _ _ _ _ q17) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q18 (@Transfer.tr_std q14 Type ℕ) :);
        have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q21 := (@Transfer.Prog.fits q14 ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2 → ℕ) (fun ρ f => (DFunLike.coe (Fintype.equivFin (Step ρ.2)) f).val)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (Arr (Steps p) (fixed ℕ)) (fun i => ⟨PUnit.unit, q15 i⟩) q17 q20 :); (Transfer.doneBase q14 _ q21 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type Stage) q22 :)
      have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q40 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i))) (q6 : Rep q4.stage i q5) =>
        have q37 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Step (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage j q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run
        (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (Steps p) _ (fun i => Step (q2 (q4.run (q7.run i)))) (@Transfer.Prog.models_empty q7.stage) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _
        (fun i => ℕ) q12 (@Transfer.tr_std q7.stage Type ℕ) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q10 :); have q26 := (@Transfer.Prog.models_push q7.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 → ρ.2) (Arr (Steps p) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty
        (Steps p)) (fixed ℕ)) (num p) (fun i => ⟨⟨PUnit.unit, Step (q2 (q4.run (q7.run i)))⟩, ℕ⟩) (fun i f => (DFunLike.coe (Fintype.equivFin (Step (q2 (q4.run (q7.run i))))) f).val) q13 q25 :); have q27 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) (Steps p) _ i _ (fun i => q5 (q7.run i)) q26 (Rep.reidx q6 q7) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Steps p) (fixed ℕ) (num p) i) _ q27 :); have q29 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) (Steps p) _ j _ q8 q26 q9 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Steps p) (fixed ℕ) (num p) j) _ q29 :); have q31 := (Transfer.tr_eq _ _ (ieval (num p) i) (ieval
        (num p) j) _ _ q28 q30 :); have q32 := (Transfer.tr_arrow _ _ _ _ q31 (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q6 q7) q9) :); have q35 := (fun (q33 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run q33))) (q5 (q7.run q33)) (q8 q33) :);
        (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q32 q35) :) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q38 :); (Transfer.discharge _ _ _ _ _ q39 q37 :) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q41 :); (Transfer.discharge _ _ _ _ _ q42 q40 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q43 :)
      exact Transfer.doneClose _ _ q45); clear p num_inj i j; intro p i j); exact fun h => (Fintype.equivFin _).injective (Fin.ext h)

private theorem num_lt (i : Steps p) : (num p i : ℝˢ) < hcard (Steps p) := by
  (suffices q0 : ∀ {p : Stage} (i : Step p), LT.lt (α := ℝ) (Nat.cast ((fun (f : Step p) => Fin.val (n := Fintype.card (Step p)) (DFunLike.coe (F := Step p ≃ Fin (Fintype.card (Step p))) (β := fun (x : Step p) => Fin (Fintype.card
     (Step p))) (Fintype.equivFin (Step p)) f)) i)) (Nat.cast (Nat.card (Step p))) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q7 := @hnatCast._proof_1 ℝ Real.instNatCast (ieval (num p) i)
      have q20 := fun (q10 : ShelfModel.Stage) => have q18 := (fun (q11 : ShelfModel.Sample → Stage) (q12 : Rep q10 p q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q11
        (@Transfer.Prog.models_empty q10) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Steps p) _ (fun i => Step (q11 i)) (@Transfer.Prog.models_empty q10)
        (@Transfer.Prog.rep_readType q10 _ _ _ _ q13) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q14 (@Transfer.tr_std q10 Type ℕ) :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q17 := (@Transfer.Prog.fits q10 ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2 → ℕ) (fun ρ f => (DFunLike.coe (Fintype.equivFin (Step ρ.2)) f).val)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (Arr (Steps p) (fixed ℕ)) (fun i => ⟨PUnit.unit, q11 i⟩) q13 q16 :); (Transfer.doneBase q10 _ q17 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type Stage) q18 :)
      have q28 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (Steps p))
      have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q36 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i))) (q6 : Rep q4.stage i q5) =>
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Steps p) _ (fun i => Step (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ p q2 q3 q4))) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _
        (fun i => ℕ) q8 (@Transfer.tr_std q4.stage Type ℕ) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q20) _ q21 :); have q23 := (@Transfer.Prog.models_push q4.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Steps p) (fixed ℕ))
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Steps p)) (fixed ℕ)) (num p) (fun i =>
        ⟨⟨PUnit.unit, Step (q2 (q4.run i))⟩, ℕ⟩) (fun i f => (DFunLike.coe (Fintype.equivFin (Step (q2 (q4.run i)))) f).val) q9 q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Steps p) _ i _ q5 q23 q6 :);
        have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Steps p) (fixed ℕ) (num p) i) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval (num p) i) _ (fun i => (DFunLike.coe (Fintype.equivFin
        (Step (q2 (q4.run i)))) (q5 i)).val) (@Transfer.Prog.models_empty q4.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (ieval (num p) i)) _ (fun i => Nat.cast (DFunLike.coe (Fintype.equivFin
        (Step (q2 (q4.run i)))) (q5 i)).val) (@Transfer.Prog.models_empty q4.stage) (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q26) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Steps p)) _ q8 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (Steps p)) _ (fun i => Nat.card (Step (q2 (q4.run i)))) (@Transfer.Prog.models_empty q4.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (hnatCast (hcard (Steps p))) _ (fun i => Nat.cast (Nat.card (Step (q2 (q4.run i))))) q27 (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q30) :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q31 :);
        have q34 := (fun (q33 : ShelfModel.Sample) => @q0 (q2 (q4.run q33)) (q5 q33) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q32 q34) :) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q37 :); (Transfer.discharge _ _ _ _ _ q38 q36 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q39 :)
      exact Transfer.doneClose _ _ q41); clear p num_lt i; intro p i)
  rw [Nat.card_eq_fintype_card, Nat.cast_lt]
  exact Fin.isLt _

/-- Parabolic tint of slices. -/
def rainbow {n : ℕˢ} (r : Stories p) (x y : HFin n) : Stories p :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe (delta% ρ.2)) × ℕ) × Fin (delta% ρ.2)) × Fin (delta% (delta% ρ.1).2)) (fun ρ => Recipe (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (fun ρ =>
    Recipe.tint (delta% (delta% (delta% (delta% ρ.1).1).1).2) fun i => Nat.cast (delta% (delta% ρ.1).2).val * Nat.cast ((fun f => (DFunLike.coe (Fintype.equivFin (Step
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))) f).val) i) + Nat.cast (delta% ρ.2).val * Nat.cast ((fun f => (DFunLike.coe (Fintype.equivFin (Step (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))) f).val) i) ^ 2)
    (Transfer.Prog.push ((ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe (delta% ρ.2)) × ℕ) × Fin (delta% ρ.2)) (fun ρ => Fin (delta% (delta% ρ.1).2)) (HFin n) (Transfer.Prog.push ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe
    (delta% ρ.2)) × ℕ) (fun ρ => Fin (delta% ρ.2)) (HFin n) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe (delta% ρ.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe (delta% ρ.2))
    (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
    (fixed Stage) Transfer.Prog.empty p) r) n) x) y) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q7 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
       have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q30 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Recipe (q2 (q4.run i))) (q6 : Rep q4.stage r q5) =>
         have q28 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q4.stage n q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q8 (@Transfer.Prog.models_empty q4.stage) q9 :);
         have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q27 := (fun (q12 : Reidx q4.stage) (q13 : (i : ShelfModel.Sample) → Fin (q8 (q12.run i))) (q14 : Rep q12.stage x q13) =>
         have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q8 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q9 q12) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :);
         have q26 := (fun (q17 : Reidx q12.stage) (q18 : (i : ShelfModel.Sample) → Fin (q8 (q12.run (q17.run i)))) (q19 : Rep q17.stage y q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2
         (q4.run (q12.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q7 _ r _ (fun i => q5 (q12.run
         (q17.run i))) q20 (Rep.reidx (Rep.reidx q6 q12) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q8 (q12.run (q17.run i))) q21 (Rep.reidx (Rep.reidx q9 q12) q17) :);
         have q23 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ x _ (fun i => q13 (q17.run i)) q22 (Rep.reidx q14 q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2) (HFin n) _ y _ q18 q23 q19 :);
         have q25 := (Transfer.Prog.fits _ (fun ρ => Recipe ρ.1.1.1.1.2) ((fun ρ => Recipe.tint ρ.1.1.1.2 fun i => Nat.cast ρ.1.2.val * Nat.cast (DFunLike.coe (Fintype.equivFin (Step ρ.1.1.1.1.2)) i).val + Nat.cast ρ.2.val * Nat.cast
         (DFunLike.coe (Fintype.equivFin (Step ρ.1.1.1.1.2)) i).val ^ 2 : ((ρ : (ρ : (ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × ℕ) × Fin ρ.2) × Fin ρ.1.2) → Recipe ρ.1.1.1.1.2)) :) _ q7 _ q24
         (@Transfer.Prog.rep_readType _ _ _ _ _ q20) :); (Transfer.doneBase q17.stage _ q25 :) :); (Transfer.discharge _ _ (HFin n) _ _ q16 q26 :) :); (Transfer.discharge _ _ (HFin n) _ _ q11 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q4.stage Type ℕ) q28 :) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Recipe ρ.2) _ _ q31 :); (Transfer.discharge _ _ _ _ _ q32 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q33 :)
       exact Transfer.doneClose _ _ q35))

def tapestry (t : Steps p ⟶ᵢ Verses p) : Stories p := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × (Step (delta% ρ.2) → Stanza (delta% ρ.2))) (fun ρ => Recipe (delta% (delta% ρ.1).2)) (fun ρ => mural (delta% ρ.2)) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Stage) (fun ρ => Step (delta% ρ.2) → Stanza (delta% ρ.2)) (Arr (Steps p) (Verses p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) t) (Transfer.Prog.readType
  ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                                                          (set_option backward.isDefEq.respectTransparency false in
                                                           have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                             (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _
                                                             (fun ρ => Type) (GermKit.U.standard Type) _ (Steps p) _ (fun i => Step (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                             (GermKit.U.standard Type) _ (Verses p) _ (fun i => Stanza (q2 i)) q6 (@Transfer.Prog.rep_readType q1 _ _ _ _ q4) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                             ρ.1.2 → ρ.2) _ _ q7 :); have q16 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Step (q2 (q9.run i)) → Stanza (q2 (q9.run i))) (q11 : Rep q9.stage t q10) =>
                                                             have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                                                             have q13 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2 → Stanza ρ.2) (Arr (Steps p) (Verses p)) _ t _ q10 q12 q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                             Recipe ρ.2) _ _ q12 :); have q15 := (Transfer.Prog.fits _ (fun ρ => Recipe ρ.1.2) (fun ρ => mural ρ.2) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2)
                                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q13 q14 :); (Transfer.doneBase q9.stage _ q15 :) :); (Transfer.discharge _ _ (Arr (Steps p)
                                                             (Verses p)) _ _ q8 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q18 :)
                                                           exact Transfer.doneClose _ _ q20))

/-- Own-slice action before tint agrees with single-step amplification. -/
theorem diagonal (t : Steps p ⟶ᵢ Verses p) (f) :
    a.run (oneSlice (tapestry t) f) f = a.sing f (t f) :=
  a.run_congr f (by (suffices q0 : ∀ {p : Stage} (t : Step p → Stanza p) (f : Step p), Recipe.slice (mural t) f = Step.amp f (t f) from (by
                        set_option backward.isDefEq.respectTransparency false in
                        let q12 := Arr (Steps p) (Verses p)
                        let q23 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
                        have q39 := fun (q17 : ShelfModel.Stage) => have q37 := (fun (q18 : ShelfModel.Sample → Stage) (q19 : Rep q17 p q18) => have q34 := (fun (q20 : Reidx q17) (q21 : (i : ShelfModel.Sample) → Recipe (q18 (q20.run i)))
                          (q22 : Rep q20.stage (tapestry t) q21) => have q31 := (fun (q24 : Reidx q20.stage) (q25 : (i : ShelfModel.Sample) → Step (q18 (q20.run (q24.run i)))) (q26 : Rep q24.stage f q25) =>
                          have q27 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q18 (q20.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q19 q20) q24) :);
                          have q28 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q23 _ (tapestry t) _ (fun i => q21 (q24.run i)) q27 (Rep.reidx q22 q24) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2)
                          (Steps p) _ f _ q25 q28 q26 :); have q30 := (Transfer.Prog.fits _ (fun ρ => Recipe ρ.1.1.2) (fun ρ => Recipe.slice ρ.1.2 ρ.2) _ q23 _ q29 (@Transfer.Prog.rep_readType _ _ _ _ _ q27) :);
                          (Transfer.doneBase q24.stage _ q30 :) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q18 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q19 q20) :);
                          have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q32 :); (Transfer.discharge _ _ _ _ _ q33 q31 :) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q18
                          (@Transfer.Prog.models_empty q17) q19 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q35 :); (Transfer.discharge _ _ _ _ _ q36 q34 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type Stage) q37 :)
                        have q58 := fun (q40 : ShelfModel.Stage) => have q56 := (fun (q41 : ShelfModel.Sample → Stage) (q42 : Rep q40 p q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q41
                          (@Transfer.Prog.models_empty q40) q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Steps p) _
                          (fun i => Step (q41 i)) (@Transfer.Prog.models_empty q40) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Verses p) _ (fun i => Stanza (q41 i)) q45
                          (@Transfer.Prog.rep_readType q40 _ _ _ _ q43) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :); have q55 := (fun (q48 : Reidx q40) (q49 : (i : ShelfModel.Sample) → Step (q41
                          (q48.run i)) → Stanza (q41 (q48.run i))) (q50 : Rep q48.stage t q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q41 (q48.run i))
                          (@Transfer.Prog.models_empty q48.stage) (Rep.reidx q42 q48) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2 → Stanza ρ.2) q12 _ t _ q49 q51 q50 :); have q53 := (Transfer.Prog.rep_readType _
                          (fun ρ => Recipe ρ.2) _ _ q51 :); have q54 := (Transfer.Prog.fits _ (fun ρ => Recipe ρ.1.2) (fun ρ => mural ρ.2) _ q23 _ q52 q53 :); (Transfer.doneBase q48.stage _ q54 :) :);
                          (Transfer.discharge _ _ q12 _ _ q47 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40 Type Stage) q56 :)
                        have q84 := fun (q1 : ShelfModel.Stage) => have q82 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Steps p) _
                          (fun i => Step (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Verses p) _ (fun i => Stanza (q2 i)) q6
                          (@Transfer.Prog.rep_readType q1 _ _ _ _ q4) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q81 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Step (q2
                          (q9.run i)) → Stanza (q2 (q9.run i))) (q11 : Rep q9.stage t q10) => have q78 := (fun (q13 : Reidx q9.stage) (q14 : (i : ShelfModel.Sample) → Step (q2 (q9.run (q13.run i)))) (q15 : Rep q13.stage f q14) =>
                          have q16 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q9.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q9) q13) :);
                          have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _ (@Transfer.Prog.models_push _ _ _ q12 _ t _ _ q16 (@Rep.reidx _ q12 _ t q10 q11 q13)) :);
                          have q60 := (@Transfer.Prog.models_push q13.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q23 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (tapestry t) (fun i =>
                          ⟨PUnit.unit, q2 (q9.run (q13.run i))⟩) (fun i => mural (q10 (q13.run i))) q16 q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2) (Steps p) _ f _ q14 q60 q15 :);
                          have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q39) _ q61 :); have q63 := (@Transfer.Prog.models_push q13.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q23
                          (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (oneSlice (tapestry t) f) (fun i => ⟨PUnit.unit, q2 (q9.run (q13.run i))⟩) (fun i => Recipe.slice (mural (q10 (q13.run i)))
                          (q14 i)) q16 q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Steps p) _ (fun i => Step (q2 (q9.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage)
                          (@Transfer.Prog.rep_readType _ _ _ _ _ q16) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Verses p) _ (fun i => Stanza (q2 (q9.run (q13.run i)))) q64
                          (@Transfer.Prog.rep_readType _ _ _ _ _ q16) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ t _ (fun i => q10 (q13.run i)) q65 (Rep.reidx q11 q13) :);
                          have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Steps p) _ f _ q14 q66 q15 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Steps p) (Verses p) t f) _ q67 :);
                          have q69 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q14 q16 q15 :); have q70 := (@Transfer.Prog.models_push q13.stage ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Stanza ρ.1.2)
                          (Verses p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) (ieval t f) (fun i => ⟨⟨PUnit.unit, q2
                          (q9.run (q13.run i))⟩, q14 i⟩) (fun i => q10 (q13.run i) (q14 i)) q69 q68 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@verseStory._proof_1 p f (ieval t f)) _ q70 :);
                          have q72 := (@Transfer.Prog.models_push q13.stage ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Recipe ρ.1.2) q23 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q23
                          (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (oneSlice (tapestry t) f)) (verseStory f (ieval t f)) (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q13.run i))⟩, Recipe.slice (mural (q10
                          (q13.run i))) (q14 i)⟩) (fun i => Step.amp (q14 i) (q10 (q13.run i) (q14 i))) q63 q71 :); have q73 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 = ρ.2) _ _ q72 :); have q76 := (fun (q74 : ShelfModel.Sample) =>
                          @q0 (q2 (q9.run (q13.run q74))) (q10 (q13.run q74)) (q14 q74) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q73 q76) :) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _
                          (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q79 :); (Transfer.discharge _ _ _ _ _ q80 q78 :) :);
                          (Transfer.discharge _ _ q12 _ _ q8 q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q82 :)
                        exact Transfer.doneClose _ _ q84); clear p a diagonal t f; intro p t f); exact slice_mural ..)

variable [track : Track p G]
open scoped Track SAM.Clock

theorem num_rate (i : Steps p) :
    (num p i : ℝˢ) ≼ₐ[((meter p G).q : ℝˢ)] 1 := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (SAM.Clock.q (meter p G))
   let q3 : (Hy ℝ) := hnatCast (ieval (num p) i)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
   let q10 : (Tropic.Basis q6) := { base := 774019, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.cost q6 q2)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                      q2) fun h => q2 ^ 128) (Tropic.fork q6 5 (fun h => Abar p) fun h => Abar p ^ 3))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Nbar p) (Tropic.fork q6 8 (fun h => Nbar p ^ 500) fun h =>
     Tropic.Op.sub q6 (hnatCast (hcard (Steps p))) q3)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => hnatCast (hcard (Steps p))) fun h => Tropic.Op.sub q6 (hnatCast (hcard (Steps p))) (Abar p ^ 3)) (Tropic.fork q6 12 (fun h =>
     Tropic.Op.sub q6 (Abar p) (Nbar p ^ 500)) fun h => Tropic.Op.sub q6 (Nbar p) (q2 ^ 128)))) }
   have q11 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q10 0 q7 774019 rfl rfl)
   have q12 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q10 2 _ 774019 rfl rfl) (Tropic.Mag.rootMark q6 q2)
   have q13 := Tropic.Mag.ofUnit q6 q10 q2 (Tropic.Pack.spot (Nat.pow 774019 0)) q11
   have q14 := Tropic.Mag.times _ _ _ _ q12 192000
   let q15 := Tropic.Step.two q6
   have q16 := @Iff.mp _ (¬Tropic.Cmp q6 q15 q2 q7) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
   have q17 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q10 3 q2 774019 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 2 _ 774019 rfl rfl) (Tropic.Step.cost_lb q6 q2) (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Mag.twoMark q6 q2)
   have q18 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q6 q10 q2 _ (@Tropic.Mag.ofPow q6 q10 q2 _ (Tropic.spot_intro q6 q10 3 q2 774019 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 4 _ 774019 rfl rfl) 128 rfl
     (Tropic.Step.cmp_z _ _ _ _ q16))) 1500
   have q19 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q17 192000) _ q18
   have q20 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q13 _ q14) _ q19
   have q21 := Tropic.spot_intro q6 q10 5 (Abar p) 774019 rfl rfl
   have q22 := Tropic.spot_intro q6 q10 6 (Abar p ^ 3 :) 774019 rfl rfl
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 9 _ 774019 rfl rfl) q3 _ (Tropic.spot_intro q6 q10 1 q3 774019 rfl rfl) _ _
     (@Tropic.spot_intro q6 q10 10 _ 774019 rfl rfl) (@Tropic.Op.subRow q6 _ q3))) _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 11 _ 774019 rfl rfl) _ _ q22 _ _ (@Tropic.spot_intro q6 q10 10 _ 774019 rfl rfl)
     (@Tropic.Op.subRow q6 _ _))
   have q27 := Tropic.Op.ltNot q6 q3 (hnatCast (hcard (Steps p)))
   have q29 := fun (q26 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 (hnatCast (hcard (Steps p))) q3)) => Iff.mp q27 (@num_lt p i) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q3) (@Tropic.Step.sign_cover q6 _ q26))
   have q30 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (@Tropic.spot_intro q6 q10 9 _ 774019 rfl rfl) (Classical.byContradiction q29)
   have q31 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q25) (Tropic.Pack.spot (Nat.pow 774019 9)) q30
   have q32 := Tropic.spot_intro q6 q10 11 (Tropic.Op.sub q6 (hnatCast (hcard (Steps p))) (Abar p ^ 3) :) 774019 rfl rfl
   have q33 := Tropic.Op.leSub q6 (hnatCast (hcard (Steps p))) (Abar p ^ 3 :)
   have q34 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (hnatCast (hcard (Steps p))) (Abar p ^ 3)) :) q33 (Track.step_rule p)
   have q45 := Tropic.spot_intro q6 q10 7 (Nbar p) 774019 rfl rfl
   have q46 := Tropic.spot_intro q6 q10 8 (Nbar p ^ 500 :) 774019 rfl rfl
   have q49 := Tropic.spot_intro q6 q10 12 (Tropic.Op.sub q6 (Abar p) (Nbar p ^ 500) :) 774019 rfl rfl
   have q50 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ _) (@Track.A_rule p))
   have q64 := Tropic.Lin.ofZero _ _ false (Nbar p) _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 13 _ 774019 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 4 _ 774019 rfl rfl) _ _ q45
     (@Tropic.Op.subRow q6 _ _)))
   have q66 := Tropic.spot_intro q6 q10 13 (Tropic.Op.sub q6 (Nbar p) (q2 ^ 128) :) 774019 rfl rfl
   have q67 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 (Nbar p) (q2 ^ 128)) :) (@Tropic.Op.eqSub q6 _ _) (@Track.link p G track)
   have q74 := Tropic.checked q6 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 774019 0)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 2))) 192000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 2)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 774019 3)))) 192000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 774019 3)) 128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 4)))) 1500))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 774019 5)) 3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 6)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 774019 7)) 500)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 8)))) 3)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 1)))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 5)))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 4)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 774019 7)))) 1500)))))) 774019 rfl rfl
   have q76 := fun (q1 : ¬Grow q2 q3 1) => have q38 := (fun (q36 : Tropic.Good q6 true true q3) => have q37 := (Tropic.Step.sign_zero q6 q3 (trop_hnatCast (ieval (num p) i)) q36 :); (Tropic.Step.cmp_z q6 q2 q3 q7 q1 q37 :) :);
     have q40 := (fun (q24 : (¬Tropic.Promo q6 true q3 (Abar p ^ 3) :)) => have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 6))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q22 q24) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 774019 11))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q32 q34) :); (Tropic.Lin.finish q6 q10 true q3 true (Tropic.Pack.spot (Nat.pow 774019 1)) (Tropic.spot_intro q6 q10 1 q3 774019 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 9)) (Tropic.Pack.spot (Nat.pow 774019 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 10)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 11)) (Tropic.Pack.spot (Nat.pow 774019 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 10))))) (Tropic.Pack.spot (Nat.pow 774019 9))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 11))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q35) 0 (@Tropic.checked q6 q10 _ 774019 rfl rfl) q38 :) :);
     have q41 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q40) :); have q43 := (fun (q23 : Tropic.Good q6 false false (Abar p)) => Tropic.Step.cmp_link _ q15 _ _ q41 (Tropic.Step.cmp_z q6 q2 q3 q7 q1) (@Iff.mpr _ _
     (@Tropic.Step.pow_zero_link q6 _ _ 2 rfl) q23) :); have q44 := (Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.ofPow _ _ _ _ q21 _ _ q22 _ rfl q43) :); have q55 := (fun (q53 : Tropic.Good q6 true true (Abar p)) =>
     Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q40) (@Iff.mpr _ _ (@Tropic.Step.pow_odd q6 _ _ 1 rfl _) q53) :); have q57 := (fun (q48 : (¬Tropic.Cmp q6 q15 (Abar p) (Nbar p ^ 500) :)) => have q51 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 8))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q46 q48) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 12))) (Tropic.Lin.ofGood _ _ _ (Abar p) _ _ _ q49 q50) :);
     have q52 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q10 _ _ _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 12 _ 774019 rfl rfl) _ _ q46 _ _ q21 (@Tropic.Op.subRow q6 _ _))) _ q51 :); (Tropic.Lin.finish q6 q10 true
     (Abar p) true (Tropic.Pack.spot (Nat.pow 774019 5)) q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 12)) (Tropic.Pack.spot (Nat.pow 774019 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 774019 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 12))))) q52 0 (@Tropic.checked q6 q10 _ 774019 rfl rfl) q55 :) :); have q59 := (fun
     (q47 : Tropic.Good q6 false false (Nbar p)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q43 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 _ _ 499 rfl) q47) :); have q60 := (Tropic.Mag.ofUnit _ _ q2 _
     (Tropic.Mag.ofPow _ _ _ _ q45 _ _ q46 _ rfl q59) :); have q61 := (Tropic.Mag.plus _ _ _ _ q44 _ (Tropic.Mag.times _ _ _ _ q60 3) :); have q62 := (Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q10 1 q3 774019 rfl rfl) _ _ q22 q41
     (Tropic.Step.cmp_z q6 q2 q3 q7 q1) (Tropic.Mag.twoMark q6 q2) :); have q70 := (fun (q63 : (¬Tropic.Cmp q6 q15 (Nbar p) (q2 ^ 128) :)) => have q65 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (@Tropic.spot_intro q6 q10 4 _ 774019 rfl rfl) q63 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 774019 4)) q65 (Tropic.Pack.spot (Nat.pow 774019 13)) (Tropic.Lin.ofGood _ _ _ (Nbar p) _ _ _ q66 q67) :);
     (Tropic.Lin.finish q6 q10 false (Nbar p) false (Tropic.Pack.spot (Nat.pow 774019 7)) q45 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 13)) (Tropic.Pack.spot
     (Nat.pow 774019 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 4)) (Tropic.Pack.spot (Nat.pow 774019 13)))) (Tropic.Lin.plus _ _ _ _ _ q64 _ q68) 0
     (@Tropic.checked q6 q10 _ 774019 rfl rfl) q59 :) :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _ q45 _ _ (@Tropic.spot_intro q6 q10 4 _ 774019 rfl rfl) (Classical.byContradiction q70) q59 (Tropic.Mag.twoMark q6 q2) :);
     have q72 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q10 q2 _ (@Tropic.Mag.weak q6 q10 q2 q15 _ _ q21 _ _ q46 (Classical.byContradiction q57) q43 (Tropic.Mag.twoMark q6 q2)) 3) _ (Tropic.Mag.times _ _ _ _ q71 1500) :);
     have q73 := (Tropic.Mag.plus _ _ _ _ q61 _ (Tropic.Mag.plus _ _ _ _ q62 _ q72) :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q10 0 q7 774019 rfl rfl) _ _ (Tropic.spot_intro q6 q10 1 q3 774019 rfl rfl) q1 q9 _
     (Tropic.Mag.plus _ _ _ _ q20 _ q73) q74 :); (Tropic.Mag.finish _ _ q75 :)
   exact Classical.byContradiction q76)

/-- Action of tinted recipe as phase-shifted operator sum. -/
theorem rainbow_run (r : Stories p) (f) (x y : HFin (meter p G).N) :
    a.run (rainbow r x y) f = SAM.echo a.beat (num p)
      (fun j => a.run (oneSlice r j) f) x y := by
  rw [a.split_run,SAM.echo]
  apply Hom.sum_congr
  intro j
  apply a.phase f
  unfold SAM.phaseShift
  (suffices q0 : ∀ {p : Stage} (r : Recipe p) (capture : ℕ) (x y : Fin capture) (j : Step p), Recipe.slice (Recipe.tint r fun i => Nat.cast x.val * Nat.cast ((fun f => (DFunLike.coe (Fintype.equivFin
     (Step p)) f).val) i) + Nat.cast y.val * Nat.cast ((fun f => (DFunLike.coe (Fintype.equivFin (Step p)) f).val) i) ^ 2) j = Recipe.offset (Recipe.slice r j) (Nat.cast x.val * Nat.cast ((fun f => (DFunLike.coe (Fintype.equivFin
     (Step p)) f).val) j) + Nat.cast y.val * Nat.cast ((fun f => (DFunLike.coe (Fintype.equivFin (Step p)) f).val) j) ^ 2) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Stage
      let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p)
      let q11 := SAM.Clock.N (meter p G)
      let q15 := HFin q11
      let q30 := rainbow r x y
      have q46 := fun (q24 : ShelfModel.Stage) => have q44 := (fun (q25 : ShelfModel.Sample → Stage) (q26 : Rep q24 p q25) => have q41 := (fun (q27 : Reidx q24) (q28 : (i : ShelfModel.Sample) → Recipe (q25 (q27.run i)))
        (q29 : Rep q27.stage q30 q28) => have q38 := (fun (q31 : Reidx q27.stage) (q32 : (i : ShelfModel.Sample) → Step (q25 (q27.run (q31.run i)))) (q33 : Rep q31.stage j q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ =>
        Stage) q4 _ p _ (fun i => q25 (q27.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q26 q27) q31) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q8 _ q30 _ (fun i => q28
        (q31.run i)) q34 (Rep.reidx q29 q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2) (Steps p) _ j _ q32 q35 q33 :); have q37 := (Transfer.Prog.fits _ (fun ρ => Recipe ρ.1.1.2) (fun ρ =>
        Recipe.slice ρ.1.2 ρ.2) _ q8 _ q36 (@Transfer.Prog.rep_readType _ _ _ _ _ q34) :); (Transfer.doneBase q31.stage _ q37 :) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q25 (q27.run i))
        (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q26 q27) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q39 :); (Transfer.discharge _ _ _ _ _ q40 q38 :) :); have q42 := (Transfer.Prog.models_push _
        (fun ρ => Stage) q4 _ p _ q25 (@Transfer.Prog.models_empty q24) q26 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q42 :); (Transfer.discharge _ _ _ _ _ q43 q41 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 Type Stage) q44 :)
      have q79 := fun (q47 : ShelfModel.Stage) => have q77 := (fun (q48 : ShelfModel.Sample → Stage) (q49 : Rep q47 p q48) => have q74 := (fun (q50 : Reidx q47) (q51 : (i : ShelfModel.Sample) → Recipe (q48 (q50.run i)))
        (q52 : Rep q50.stage r q51) => have q72 := (fun (q53 : ShelfModel.Sample → ℕ) (q54 : Rep q50.stage q11 q53) => have q70 := (fun (q55 : Reidx q50.stage) (q56 : (i : ShelfModel.Sample) → Fin (q53 (q55.run i)))
        (q57 : Rep q55.stage x q56) => have q68 := (fun (q58 : Reidx q55.stage) (q59 : (i : ShelfModel.Sample) → Fin (q53 (q55.run (q58.run i)))) (q60 : Rep q58.stage y q59) => have q61 := (Rep.reidx (Rep.reidx
        (Rep.reidx q49 q50) q55) q58 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q48 (q50.run (q55.run (q58.run i)))) (@Transfer.Prog.models_empty q58.stage) q61 :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q8 _ r _ (fun i => q51 (q55.run (q58.run i))) q62 (Rep.reidx (Rep.reidx q52 q55) q58) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _
        (fun i => q53 (q55.run (q58.run i))) q63 (Rep.reidx (Rep.reidx q54 q55) q58) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q15 _ x _ (fun i => q56 (q58.run i)) q64 (Rep.reidx q57 q58) :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2) q15 _ y _ q59 q65 q60 :); have q67 := (Transfer.Prog.fits _ (fun ρ => Recipe ρ.1.1.1.1.2) ((fun ρ => Recipe.tint ρ.1.1.1.2 fun i => Nat.cast ρ.1.2.val * Nat.cast
        (DFunLike.coe (Fintype.equivFin (Step ρ.1.1.1.1.2)) i).val + Nat.cast ρ.2.val * Nat.cast (DFunLike.coe (Fintype.equivFin
        (Step ρ.1.1.1.1.2)) i).val ^ 2 : ((ρ : (ρ : (ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × ℕ) × Fin ρ.2) × Fin ρ.1.2) → Recipe ρ.1.1.1.1.2)) :) _ q8 _ q66 (@Transfer.Prog.rep_readType _ _ _ _ _ q62) :);
        (Transfer.doneBase q58.stage _ q67 :) :); (Transfer.discharge _ _ q15 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q11 _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ _ _ q11 q53 q54 q55))) q68 :) :); (Transfer.discharge _ _ q15 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q11 _ q53 (@Transfer.Prog.models_empty _) q54)) q70 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50.stage Type ℕ) q72 :) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q48 (@Transfer.Prog.models_empty q47) q49 :);
        have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q75 :); (Transfer.discharge _ _ _ _ _ q76 q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 Type Stage) q77 :)
      have q113 := fun (q92 : ShelfModel.Stage) => have q111 := (fun (q93 : ShelfModel.Sample → Stage) (q94 : Rep q92 p q93) => have q108 := (fun (q95 : Reidx q92) (q96 : (i : ShelfModel.Sample) → Recipe (q93 (q95.run i)))
        (q97 : Rep q95.stage r q96) => have q105 := (fun (q98 : Reidx q95.stage) (q99 : (i : ShelfModel.Sample) → Step (q93 (q95.run (q98.run i)))) (q100 : Rep q98.stage j q99) => have q101 := (Transfer.Prog.models_push _ (fun ρ =>
        Stage) q4 _ p _ (fun i => q93 (q95.run (q98.run i))) (@Transfer.Prog.models_empty q98.stage) (Rep.reidx (Rep.reidx q94 q95) q98) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q8 _ r _ (fun i => q96
        (q98.run i)) q101 (Rep.reidx q97 q98) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2) (Steps p) _ j _ q99 q102 q100 :); have q104 := (Transfer.Prog.fits _ (fun ρ => Recipe ρ.1.1.2) (fun ρ =>
        Recipe.slice ρ.1.2 ρ.2) _ q8 _ q103 (@Transfer.Prog.rep_readType _ _ _ _ _ q101) :); (Transfer.doneBase q98.stage _ q104 :) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q93 (q95.run i))
        (@Transfer.Prog.models_empty q95.stage) (Rep.reidx q94 q95) :); have q107 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q106 :); (Transfer.discharge _ _ _ _ _ q107 q105 :) :); have q109 := (Transfer.Prog.models_push _
        (fun ρ => Stage) q4 _ p _ q93 (@Transfer.Prog.models_empty q92) q94 :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q109 :); (Transfer.discharge _ _ _ _ _ q110 q108 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 Type Stage) q111 :)
      let q117 : (Hy ℤ) := hnatCast (ieval (num p) j)
      let q118 := hnatCast (hval x) * q117
      let q119 := q117 ^ 2
      let q120 := hnatCast (hval y) * q119
      have q121 := @instMulHy._proof_1 ℤ Int.instMul (hnatCast (hval x)) q117
      have q126 := @hnatCast._proof_1 ℤ instNatCastInt (ieval (num p) j)
      have q137 := fun (q127 : ShelfModel.Stage) => have q135 := (fun (q128 : ShelfModel.Sample → Stage) (q129 : Rep q127 p q128) => have q130 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q128
        (@Transfer.Prog.models_empty q127) q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Steps p) _ (fun i => Step (q128 i)) (@Transfer.Prog.models_empty q127)
        (@Transfer.Prog.rep_readType q127 _ _ _ _ q130) :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q131 (@Transfer.tr_std q127 Type ℕ) :);
        have q133 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q132 :); have q134 := (@Transfer.Prog.fits q127 ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2 → ℕ) (fun ρ f => (DFunLike.coe (Fintype.equivFin (Step ρ.2)) f).val)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) (Arr (Steps p) (fixed ℕ)) (fun i => ⟨PUnit.unit, q128 i⟩) q130 q133 :); (Transfer.doneBase q127 _ q134 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q127 Type Stage) q135 :)
      have q147 := @instMulHy._proof_1 ℤ Int.instMul (hnatCast (hval y)) q119
      have q152 := @instNPowHy._proof_1 ℤ Int.instMonoid.toNPow 2 q117
      have q176 := fun (q1 : ShelfModel.Stage) => have q174 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q171 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Recipe (q2 (q5.run i))) (q7 : Rep q5.stage r q6) =>
        have q169 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q5.stage q11 q9) => have q167 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → Fin (q9 (q12.run i))) (q14 : Rep q12.stage x q13) => have q165 := (fun
        (q16 : Reidx q12.stage) (q17 : (i : ShelfModel.Sample) → Fin (q9 (q12.run (q16.run i)))) (q18 : Rep q16.stage y q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run (q16.run i))))
        (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q16) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q19 :); have q164 := (fun (q21 : Reidx q16.stage)
        (q22 : (i : ShelfModel.Sample) → Step (q2 (q5.run (q12.run (q16.run (q21.run i)))))) (q23 : Rep q21.stage j q22) => have q80 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q16) q21 :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run (q16.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ =>
        Recipe ρ.2) q8 _ r _ (fun i => q6 (q12.run (q16.run (q21.run i)))) q81 (Rep.reidx (Rep.reidx (Rep.reidx q7 q12) q16) q21) :); have q83 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q12) q16) q21 :);
        have q84 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => q9 (q12.run (q16.run (q21.run i)))) q82 q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q15 _ x _ (fun i => q13 (q16.run
        (q21.run i))) q84 (Rep.reidx (Rep.reidx q14 q16) q21) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2) q15 _ y _ (fun i => q17 (q21.run i)) q85 (Rep.reidx q18 q21) :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q79) _ q86 :); have q88 := (@Transfer.Prog.models_push q21.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) q30 (fun i =>
        ⟨PUnit.unit, q2 (q5.run (q12.run (q16.run (q21.run i))))⟩) (fun i => Recipe.tint (q6 (q12.run (q16.run (q21.run i)))) fun i_1 => Nat.cast (q13 (q16.run (q21.run i))).val * Nat.cast (DFunLike.coe (Fintype.equivFin (Step (q2 (q5.run
        (q12.run (q16.run (q21.run i))))))) i_1).val + Nat.cast (q17 (q21.run i)).val * Nat.cast (DFunLike.coe (Fintype.equivFin (Step (q2 (q5.run (q12.run (q16.run (q21.run i))))))) i_1).val ^ 2 :) q81 q87 :);
        have q89 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2) (Steps p) _ j _ q22 q88 q23 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q46) _ q89 :); have q91 := (@Transfer.Prog.models_push q21.stage
        ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) (oneSlice q30 j) (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q16.run (q21.run i))))⟩) (fun i => Recipe.slice
        (Recipe.tint (q6 (q12.run (q16.run (q21.run i)))) fun i_1 => Nat.cast (q13 (q16.run (q21.run i))).val * Nat.cast (DFunLike.coe (Fintype.equivFin (Step (q2 (q5.run (q12.run (q16.run (q21.run i))))))) i_1).val + Nat.cast (q17
        (q21.run i)).val * Nat.cast (DFunLike.coe (Fintype.equivFin (Step (q2 (q5.run (q12.run (q16.run (q21.run i))))))) i_1).val ^ 2) (q22 i) :) q81 q90 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2)
        (Steps p) _ j _ q22 q82 q23 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q113) _ q114 :); have q116 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ =>
        Recipe ρ.1.2) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) (oneSlice q30 j)) (oneSlice r j) ((fun i => ⟨⟨PUnit.unit, q2 (q5.run
        (q12.run (q16.run (q21.run i))))⟩, Recipe.slice (Recipe.tint (q6 (q12.run (q16.run (q21.run i)))) fun i_1 => Nat.cast (q13 (q16.run (q21.run i))).val * Nat.cast (DFunLike.coe (Fintype.equivFin (Step (q2 (q5.run (q12.run (q16.run
        (q21.run i))))))) i_1).val + Nat.cast (q17 (q21.run i)).val * Nat.cast (DFunLike.coe (Fintype.equivFin (Step (q2 (q5.run (q12.run (q16.run (q21.run i))))))) i_1).val ^ 2)
        (q22 i)⟩ : (ShelfModel.Sample → (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2)) :) (fun i => Recipe.slice (q6 (q12.run (q16.run (q21.run i)))) (q22 i)) q91 q115 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hval._proof_1 q11 x) _ (@Transfer.Prog.models_push _ _ _ q15 _ x _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q11 _ _ (@Transfer.Prog.models_empty q21.stage) q83) (Rep.reidx (Rep.reidx q14 q16) q21)) :);
        have q123 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval x) _ (fun i => (q13 (q16.run (q21.run i))).val) (@Transfer.Prog.models_empty q21.stage) q122 :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℤ instNatCastInt (hval x)) _ q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast (hval x)) _ (fun i => Nat.cast (q13 (q16.run (q21.run i))).val)
        (@Transfer.Prog.models_empty q21.stage) q124 :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q137) _ q81 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
        (Steps p) _ (fun i => Step (q2 (q5.run (q12.run (q16.run (q21.run i)))))) (@Transfer.Prog.models_empty q21.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q81) :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q139 (@Transfer.tr_std q21.stage Type ℕ) :); have q141 := (@Transfer.Prog.models_push q21.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Steps p)
        (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Steps p)) (fixed ℕ)) (num p) (fun i =>
        ⟨⟨PUnit.unit, Step (q2 (q5.run (q12.run (q16.run (q21.run i)))))⟩, ℕ⟩) (fun i f => (DFunLike.coe (Fintype.equivFin (Step (q2 (q5.run (q12.run (q16.run (q21.run i))))))) f).val) q140 q138 :); have q142 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) (Steps p) _ j _ q22 q141 q23 :); have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Steps p) (fixed ℕ) (num p) j) _ q142 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval
        (num p) j) _ (fun i => (DFunLike.coe (Fintype.equivFin (Step (q2 (q5.run (q12.run (q16.run (q21.run i))))))) (q22 i)).val) (@Transfer.Prog.models_empty q21.stage) q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
        (fixed ℤ) _ q117 _ (fun i => Nat.cast (DFunLike.coe (Fintype.equivFin (Step (q2 (q5.run (q12.run (q16.run (q21.run i))))))) (q22 i)).val) q125 (Transfer.Prog.rep_read _ _ _ _ _ q126 _ q144) :);
        have q146 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q118 _ (fun i => Nat.cast (q13 (q16.run (q21.run i))).val * Nat.cast (DFunLike.coe (Fintype.equivFin (Step (q2 (q5.run (q12.run (q16.run (q21.run i)))))))
        (q22 i)).val) (@Transfer.Prog.models_empty q21.stage) (Transfer.Prog.rep_read _ _ _ _ _ q121 _ q145) :); have q148 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q11 y) _ (@Transfer.Prog.models_push _ _ _ q15 _ y _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q11 _ _ (@Transfer.Prog.models_empty q21.stage) q83) (Rep.reidx q18 q21)) :); have q149 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval y) _ (fun i => (q17
        (q21.run i)).val) (@Transfer.Prog.models_empty q21.stage) q148 :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (hval y)) _ q149 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
        (fixed ℤ) _ (hnatCast (hval y)) _ (fun i => Nat.cast (q17 (q21.run i)).val) (@Transfer.Prog.models_empty q21.stage) q150 :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _ q152 _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ q117 _ _ (@Transfer.Prog.models_empty q21.stage) (Transfer.Prog.rep_read _ _ _ _ _ q126 _ q144)) :); have q154 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q119 _ ((fun i => Nat.cast (DFunLike.coe
        (Fintype.equivFin (Step (q2 (q5.run (q12.run (q16.run (q21.run i))))))) (q22 i)).val ^ 2 : (ShelfModel.Sample → ℤ)) :) q151 q153 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q120 _ ((fun i => Nat.cast (q17
        (q21.run i)).val * Nat.cast (DFunLike.coe (Fintype.equivFin (Step (q2 (q5.run (q12.run (q16.run (q21.run i))))))) (q22 i)).val ^ 2 : (ShelfModel.Sample → ℤ)) :) q146 (Transfer.Prog.rep_read _ _ _ _ _ q147 _ q154) :);
        have q156 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd q118 q120) _ q155 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (q118 + q120) _ ((fun i => Nat.cast (q13 (q16.run
        (q21.run i))).val * Nat.cast (DFunLike.coe (Fintype.equivFin (Step (q2 (q5.run (q12.run (q16.run (q21.run i))))))) (q22 i)).val + Nat.cast (q17 (q21.run i)).val * Nat.cast (DFunLike.coe (Fintype.equivFin (Step (q2 (q5.run (q12.run
        (q16.run (q21.run i))))))) (q22 i)).val ^ 2 : (ShelfModel.Sample → ℤ)) :) q116 q156 :); have q158 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.1.2 = Recipe.offset ρ.1.2 ρ.2) _ _ q157 :);
        have q162 : (∀ (q159 : ShelfModel.Sample), Recipe.slice (Recipe.tint (q6 (q12.run (q16.run (q21.run q159)))) fun i => Nat.cast (q13 (q16.run (q21.run q159))).val * Nat.cast ((fun f => (DFunLike.coe (Fintype.equivFin (Step (q2
          (q5.run (q12.run (q16.run (q21.run q159))))))) f).val) i) + Nat.cast (q17 (q21.run q159)).val * Nat.cast ((fun f => (DFunLike.coe (Fintype.equivFin (Step (q2 (q5.run (q12.run (q16.run (q21.run q159))))))) f).val) i) ^ 2)
          (q22 q159) = Recipe.offset (Recipe.slice (q6 (q12.run (q16.run (q21.run q159)))) (q22 q159)) (Nat.cast (q13 (q16.run (q21.run q159))).val * Nat.cast ((fun f => (DFunLike.coe (Fintype.equivFin (Step (q2 (q5.run (q12.run (q16.run
          (q21.run q159))))))) f).val) (q22 q159)) + Nat.cast (q17 (q21.run q159)).val * Nat.cast ((fun f => (DFunLike.coe (Fintype.equivFin (Step (q2 (q5.run (q12.run (q16.run (q21.run q159))))))) f).val) (q22 q159)) ^ 2) :) := (fun
        (q159 : ShelfModel.Sample) => let q160 := (q12.run (q16.run (q21.run q159)) :); (@q0 (q2 (q5.run q160)) (q6 q160) (q9 q160) (q13 (q16.run (q21.run q159))) (q17 (q21.run q159)) (q22 q159) :) :); (Transfer.doneBase q21.stage _
        (Transfer.finish _ _ q158 q162) :) :); (Transfer.discharge _ _ _ _ _ q20 q164 :) :); (Transfer.discharge _ _ q15 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q11 _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ q11 q9 q10 q12))) q165 :) :); (Transfer.discharge _ _ q15 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q11 _ q9
        (@Transfer.Prog.models_empty _) q10)) q167 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage Type ℕ) q169 :) :); have q172 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q173 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q172 :); (Transfer.discharge _ _ _ _ _ q173 q171 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q174 :)
      exact Transfer.doneClose _ _ q176); clear p a track rainbow_run r f x y j; intro p r capture x y j)
  exact Recipe.slice_tint ..

end Console
end OAI.NumberTheory.EllipticRank.Geo
